using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Unrika.Il
{
    internal static class StackEffect
    {
        public static void Of(CilInstruction instruction, out int pushes, out int pops)
        {
            var code = instruction.OpCode;
            if (code.Code == CilCode.Call || code.Code == CilCode.Callvirt || code.Code == CilCode.Newobj ||
                    code.Code == CilCode.Calli)
            {
                OfCall(instruction, out pushes, out pops);
                return;
            }
            switch (code.StackBehaviourPush)
            {
                case CilStackBehaviour.Push0:
                case CilStackBehaviour.VarPush:
                    pushes = 0;
                    break;
                case CilStackBehaviour.Push1_Push1:
                    pushes = 2;
                    break;
                default:
                    pushes = 1;
                    break;
            }
            switch (code.StackBehaviourPop)
            {
                case CilStackBehaviour.Pop0:
                case CilStackBehaviour.VarPop:
                    pops = 0;
                    break;
                case CilStackBehaviour.Pop1:
                case CilStackBehaviour.PopI:
                case CilStackBehaviour.PopRef:
                    pops = 1;
                    break;
                case CilStackBehaviour.PopAll:
                    pops = -1;
                    break;
                case CilStackBehaviour.PopI_PopI_PopI:
                case CilStackBehaviour.PopRef_PopI_PopI:
                case CilStackBehaviour.PopRef_PopI_PopI8:
                case CilStackBehaviour.PopRef_PopI_PopR4:
                case CilStackBehaviour.PopRef_PopI_PopR8:
                case CilStackBehaviour.PopRef_PopI_PopRef:
                case CilStackBehaviour.PopRef_PopI_Pop1:
                    pops = 3;
                    break;
                default:
                    pops = 2;
                    break;
            }
            if (code.Code == CilCode.Leave || code.Code == CilCode.Leave_S || code.Code == CilCode.Endfinally ||
                    code.Code == CilCode.Rethrow || code.Code == CilCode.Throw)
                pops = -1;
        }

        private static void OfCall(CilInstruction instruction, out int pushes, out int pops)
        {
            pushes = pops = 0;
            MethodSignature signature = null;
            if (instruction.Operand is IMethodDescriptor)
                signature = ((IMethodDescriptor)instruction.Operand).Signature;
            else if (instruction.Operand is StandAloneSignature)
                signature = ((StandAloneSignature)instruction.Operand).Signature as MethodSignature;
            if (signature == null) return;
            bool creates = instruction.OpCode.Code == CilCode.Newobj;
            pushes = creates || !IsVoid(signature.ReturnType) ? 1 : 0;
            pops = signature.ParameterTypes.Count + signature.SentinelParameterTypes.Count;
            if (signature.HasThis && !signature.ExplicitThis && !creates)
                pops++;
            if (instruction.OpCode.Code == CilCode.Calli)
                pops++;
        }

        public static bool IsVoid(TypeSignature type)
        {
            while (type is CustomModifierTypeSignature)
            {
                var modified = (CustomModifierTypeSignature)type;
                type = modified.BaseType;
            }
            return type == null || type.ElementType == ElementType.Void;
        }
    }
}
