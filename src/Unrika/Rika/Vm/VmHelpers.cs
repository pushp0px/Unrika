using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Unrika.Rika.Vm
{
    internal enum VmHelper
    {
        None,
        Binary,
        Unary,
        Compare,
        IsZero,
        Hash,
        Convert,
        ConvertKind,
        Call,
        Constructor,
        AboutMethod,
        Unbox,
        Unboxed,
        Coerce,
    }

    // Tells what the interpreter's helpers do from their signatures and the instructions they are made of.
    internal class VmHelpers
    {
        private readonly VmRuntime runtime;
        private readonly Dictionary<MethodDefinition, VmHelper> known = new Dictionary<MethodDefinition, VmHelper>();

        public VmHelpers(VmRuntime runtime)
        {
            this.runtime = runtime;
        }

        public VmHelper KindOf(MethodDefinition method)
        {
            if (!known.TryGetValue(method, out VmHelper kind))
                known[method] = kind = Classify(method);
            return kind;
        }

        private VmHelper Classify(MethodDefinition method)
        {
            if (!method.IsStatic || method.CilMethodBody == null) return VmHelper.None;
            var types = method.Signature.ParameterTypes;
            string returns = method.Signature.ReturnType.FullName;

            if (types.Any(t => t.FullName == "System.Reflection.MethodBase"))
            {
                if (types[types.Count - 1].ElementType == ElementType.Boolean) return VmHelper.Call;
                return returns == "System.Reflection.ConstructorInfo" ? VmHelper.Constructor : VmHelper.AboutMethod;
            }
            if (types.Count != 0 && types[0] is ByReferenceTypeSignature && returns == "System.Void")
                return VmHelper.Coerce;
            if (types.Count == 2 && types.All(IsOperand) && returns == "System.Object") return VmHelper.Binary;
            if (types.Count == 1 && types[0].ElementType == ElementType.Object && returns == "System.Object")
                return VmHelper.Unary;
            if (types.Count >= 2 && types.Take(2).All(IsOperand) && returns == "System.Boolean") return VmHelper.Compare;
            if (types.Count == 1 && types[0].ElementType == ElementType.Object && returns == "System.Boolean")
                return VmHelper.IsZero;
            if (types.Count == 1 && types[0].ElementType == ElementType.String && returns == "System.Double")
                return VmHelper.Hash;
            if (types.Count == 1 && types[0].ElementType == ElementType.U1 && returns == "System.Byte")
                return VmHelper.ConvertKind;
            if (types.Count >= 3 && types[1].ElementType == ElementType.U1 && returns == "System.Object")
                return VmHelper.Convert;
            if (types.Count == 2 && types[0].ElementType == ElementType.Object && types[1].FullName == "System.Type" &&
                    returns == "System.Boolean")
                return VmHelper.Unbox;
            if (types.Count == 2 && types[0].GetUnderlyingTypeDefOrRef() == runtime.Value && types[1].FullName == "System.Type" &&
                    VmRuntime.ReturnType(method) == runtime.Value)
                return VmHelper.Unboxed;
            return VmHelper.None;
        }

        private bool IsOperand(TypeSignature type)
        {
            return type.ElementType == ElementType.Object || type.GetUnderlyingTypeDefOrRef() == runtime.Value;
        }

        public CilOpCode? OperatorOf(MethodDefinition method)
        {
            var counts = Codes(method);
            // Addition is a loop over the carries, and the bitwise operators are written in terms of each other.
            if (counts.ContainsKey(CilCode.Shl) && counts.ContainsKey(CilCode.Xor)) return CilOpCodes.Add;
            var operators = new[]
            {
                CilOpCodes.Add_Ovf, CilOpCodes.Add_Ovf_Un, CilOpCodes.Sub, CilOpCodes.Sub_Ovf, CilOpCodes.Sub_Ovf_Un,
                CilOpCodes.Mul, CilOpCodes.Mul_Ovf, CilOpCodes.Mul_Ovf_Un, CilOpCodes.Div, CilOpCodes.Div_Un, CilOpCodes.Rem,
                CilOpCodes.Rem_Un, CilOpCodes.Shl, CilOpCodes.Shr, CilOpCodes.Shr_Un, CilOpCodes.Add,
            };
            var most = operators.Where(o => counts.ContainsKey(o.Code)).OrderByDescending(o => counts[o.Code]).ToList();
            if (most.Count != 0) return most[0];

            bool callsAnother = method.CilMethodBody.Instructions.Select(i => i.Operand).OfType<MethodDefinition>()
                .Any(m => m != method && KindOf(m) == VmHelper.Binary);
            if (callsAnother)
                return counts.ContainsKey(CilCode.And) ? CilOpCodes.Xor : CilOpCodes.And;
            return counts.ContainsKey(CilCode.Or) ? CilOpCodes.Or : (CilOpCode?)null;
        }

        public CilOpCode UnaryOf(MethodDefinition method)
        {
            return Codes(method).ContainsKey(CilCode.Sub) ? CilOpCodes.Neg : CilOpCodes.Not;
        }

        public CilOpCode? ComparisonOf(MethodDefinition method, bool signed)
        {
            var counts = Codes(method);
            if (method.Signature.ParameterTypes.Count == 2) return CilOpCodes.Ceq;
            if (counts.ContainsKey(CilCode.Throw)) return null;
            if (counts.ContainsKey(CilCode.Clt))
                return signed ? CilOpCodes.Clt : CilOpCodes.Clt_Un;
            return signed ? CilOpCodes.Cgt : CilOpCodes.Cgt_Un;
        }

        public static CilOpCode? ConversionTo(string type, bool unsigned, bool checks)
        {
            string to;
            switch (type)
            {
                case "System.SByte":
                    to = "i1";
                    break;
                case "System.Int16":
                    to = "i2";
                    break;
                case "System.Int32":
                    to = "i4";
                    break;
                case "System.Int64":
                    to = "i8";
                    break;
                case "System.IntPtr":
                    to = "i";
                    break;
                case "System.Byte":
                    to = "u1";
                    break;
                case "System.UInt16":
                    to = "u2";
                    break;
                case "System.UInt32":
                    to = "u4";
                    break;
                case "System.UInt64":
                    to = "u8";
                    break;
                case "System.UIntPtr":
                    to = "u";
                    break;
                case "System.Single":
                    return CilOpCodes.Conv_R4;
                case "System.Double":
                    return unsigned ? CilOpCodes.Conv_R_Un : CilOpCodes.Conv_R8;
                default:
                    return null;
            }
            string name = "conv." + (checks ? "ovf." : "") + to + (checks && unsigned ? ".un" : "");
            return CilOpCodes.SingleByteOpCodes.Concat(CilOpCodes.MultiByteOpCodes).First(o => o.Mnemonic == name);
        }

        private static Dictionary<CilCode, int> Codes(MethodDefinition method)
        {
            return method.CilMethodBody.Instructions.GroupBy(i => i.OpCode.Code).ToDictionary(g => g.Key, g => g.Count());
        }
    }
}
