using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Unrika.Il;

namespace Unrika.Rika.Vm
{
    // Writes a lifted method as IL. The interpreter looks types up at run time, so the ones it left out are worked out here.
    internal class VmWriter
    {
        private const int MaxPasses = 10;

        private readonly ModuleDefinition module;
        private readonly CorLibTypeFactory corLib;

        private MethodDefinition method;
        private VmMethod source;
        private List<List<VmOperation>> code;
        private CilLocalVariable[] variables;
        private List<TypeSignature>[] stacks;
        private CilInstruction[] starts;
        private string missing;

        public StringHash Hashes { get; }

        public VmWriter(ModuleDefinition module)
        {
            this.module = module;
            corLib = module.CorLibTypeFactory;
            Hashes = new StringHash(module);
        }

        public CilMethodBody Write(VmMethod source, List<List<VmOperation>> code)
        {
            this.source = source;
            this.code = code;
            method = source.Method;
            var types = source.Locals.Select(l => l.Type).ToArray();
            variables = types.Select(t => new CilLocalVariable(t ?? corLib.Object)).ToArray();

            CilMethodBody body = null;
            for (int pass = 0; pass < MaxPasses; pass++)
            {
                var stored = new TypeSignature[types.Length];
                body = Pass(types, stored);
                bool changed = false;
                for (int i = 0; i < types.Length; i++)
                {
                    if (types[i] != null || stored[i] == null || stored[i].FullName == variables[i].VariableType.FullName) continue;
                    variables[i].VariableType = stored[i];
                    changed = true;
                }
                if (changed) continue;
                if (missing != null)
                    throw new VmUnsupportedException(missing);
                break;
            }

            var used = body.Instructions.Select(i => i.Operand).OfType<CilLocalVariable>().ToHashSet();
            foreach (CilLocalVariable variable in variables.Where(used.Contains).Concat(used.Except(variables)))
            {
                body.LocalVariables.Add(variable);
            }
            body.InitializeLocals = true;
            return body;
        }

        private CilMethodBody Pass(TypeSignature[] types, TypeSignature[] stored)
        {
            var body = new CilMethodBody();
            missing = null;
            stacks = new List<TypeSignature>[code.Count];
            starts = new CilInstruction[code.Count];
            var written = new List<CilInstruction>[code.Count];

            var pending = new Stack<int>();
            Reach(0, new List<TypeSignature>(), pending);
            foreach (VmClause clause in source.Clauses)
            {
                var thrown = new List<TypeSignature>();
                if (clause.Kind == 0)
                    thrown.Add(clause.CatchType?.ToTypeSignature(module.RuntimeContext) ?? corLib.Object);
                else if (clause.Kind == 1)
                    thrown.Add(corLib.Object);
                Reach(clause.HandlerStart, thrown, pending);
                if (clause.Kind == 1)
                    Reach(clause.FilterStart, new List<TypeSignature>(thrown), pending);
            }
            while (pending.TryPop(out int index))
            {
                written[index] = new List<CilInstruction>();
                var stack = new List<TypeSignature>(stacks[index]);
                bool ends = false;
                foreach (VmOperation operation in code[index])
                {
                    ends = Write(index, operation, written[index], stack, stored);
                    if (operation.OpCode.OperandType == CilOperandType.InlineBrTarget)
                        Reach((int)operation.Operand, new List<TypeSignature>(stack), pending);
                    if (ends) break;
                }
                if (!ends)
                    Reach(index + 1, stack, pending);
            }

            for (int i = 0; i < code.Count; i++)
            {
                if (written[i] == null) continue;
                body.Instructions.Add(starts[i]);
                body.Instructions.AddRange(written[i]);
            }
            foreach (VmClause clause in source.Clauses)
            {
                body.ExceptionHandlers.Add(Handler(clause, body, written));
            }
            return body;
        }

        private void Reach(int index, List<TypeSignature> stack, Stack<int> pending)
        {
            if (index < 0 || index >= code.Count)
                throw new VmUnsupportedException("a jump out of the method");
            if (stacks[index] != null)
            {
                if (stacks[index].Count != stack.Count)
                    throw new VmUnsupportedException("a stack that does not balance at " + index);
                return;
            }
            stacks[index] = stack;
            Follow(index);
            pending.Push(index);
        }

        private CilExceptionHandler Handler(VmClause clause, CilMethodBody body, List<CilInstruction>[] written)
        {
            int last = LastOf(clause);
            var after = Enumerable.Range(last + 1, code.Count - last - 1).FirstOrDefault(i => written[i] != null, -1);
            var tryEnd = Enumerable.Range(clause.TryEnd, code.Count - clause.TryEnd).First(i => written[i] != null);
            return new CilExceptionHandler
            {
                HandlerType = (CilExceptionHandlerType)clause.Kind,
                TryStart = starts[clause.TryStart].CreateLabel(),
                TryEnd = starts[tryEnd].CreateLabel(),
                HandlerStart = starts[clause.HandlerStart].CreateLabel(),
                HandlerEnd = after < 0 ? body.Instructions.EndLabel : starts[after].CreateLabel(),
                FilterStart = clause.Kind == 1 ? starts[clause.FilterStart].CreateLabel() : null,
                ExceptionType = clause.Kind == 0 ? clause.CatchType ?? corLib.Object.Type : null,
            };
        }

        // Only the start of a handler is recorded: it goes as far as can be reached without leaving it.
        private int LastOf(VmClause clause)
        {
            int last = clause.HandlerStart;
            var seen = new HashSet<int>();
            var pending = new Stack<int>();
            pending.Push(clause.HandlerStart);
            while (pending.TryPop(out int index))
            {
                if (!seen.Add(index)) continue;
                last = Math.Max(last, index);
                bool ends = false;
                foreach (VmOperation operation in code[index])
                {
                    bool leaves = operation.OpCode.Code == CilCode.Leave;
                    var inner = leaves ? source.Clauses.FirstOrDefault(c => c != clause && c.TryStart > clause.HandlerStart &&
                        c.TryStart <= index && index < c.TryEnd) : null;
                    if (operation.OpCode.OperandType == CilOperandType.InlineBrTarget && (!leaves || inner != null))
                        pending.Push((int)operation.Operand);
                    if (inner != null)
                        pending.Push(inner.HandlerStart);
                    ends = Ends(operation.OpCode);
                }
                if (!ends)
                    pending.Push(index + 1);
            }
            return last;
        }

        private static bool Ends(CilOpCode code)
        {
            return code.FlowControl == CilFlowControl.Branch || code.FlowControl == CilFlowControl.Return ||
                code.FlowControl == CilFlowControl.Throw;
        }

        // Returns true if nothing after it runs.
        private bool Write(int index, VmOperation operation, List<CilInstruction> to, List<TypeSignature> stack,
                TypeSignature[] stored)
        {
            var op = operation.OpCode;
            var top = Peek(stack, 0);
            if (operation.Hash != null)
            {
                WriteHashed(operation, to, stack);
                return false;
            }

            CilInstruction instruction;
            TypeSignature pushed = null;
            switch (op.Code)
            {
                case CilCode.Ldloc:
                case CilCode.Ldloca:
                case CilCode.Stloc:
                {
                    int slot = (int)operation.Operand;
                    if (slot >= variables.Length)
                        throw new VmUnsupportedException("a local that does not exist");
                    var type = variables[slot].VariableType;
                    if (op.Code == CilCode.Stloc)
                        stored[slot] = Merge(stored[slot], top);
                    else
                        pushed = op.Code == CilCode.Ldloc ? type : new ByReferenceTypeSignature(type);
                    instruction = new CilInstruction(op, variables[slot]);
                    break;
                }
                case CilCode.Ldarg:
                case CilCode.Ldarga:
                case CilCode.Starg:
                {
                    int slot = (int)operation.Operand - (method.Signature.HasThis ? 1 : 0);
                    var parameter = slot < 0 ? method.Parameters.ThisParameter : method.Parameters[slot];
                    pushed = parameter.ParameterType;
                    if (op.Code == CilCode.Ldarga)
                        pushed = new ByReferenceTypeSignature(pushed);
                    instruction = new CilInstruction(op, parameter);
                    break;
                }
                case CilCode.Ldfld:
                case CilCode.Ldsfld:
                case CilCode.Ldflda:
                case CilCode.Ldsflda:
                {
                    var field = (IFieldDescriptor)operation.Operand;
                    pushed = Instantiate(field.Signature.FieldType, field.DeclaringType, null);
                    if (op.Code == CilCode.Ldflda || op.Code == CilCode.Ldsflda)
                        pushed = new ByReferenceTypeSignature(pushed);
                    instruction = new CilInstruction(op, field);
                    break;
                }
                case CilCode.Call:
                case CilCode.Callvirt:
                {
                    var called = (IMethodDescriptor)operation.Operand;
                    var receiver = Peek(stack, called.Signature.ParameterTypes.Count) as ByReferenceTypeSignature;
                    if (op.Code == CilCode.Callvirt && receiver != null)
                        to.Add(new CilInstruction(CilOpCodes.Constrained, receiver.BaseType.ToTypeDefOrRef()));
                    pushed = Instantiate(called.Signature.ReturnType, called.DeclaringType, called as MethodSpecification);
                    instruction = new CilInstruction(op, called);
                    break;
                }
                case CilCode.Newobj:
                    pushed = ((IMethodDescriptor)operation.Operand).DeclaringType.ToTypeSignature(module.RuntimeContext);
                    instruction = new CilInstruction(op, operation.Operand);
                    break;
                case CilCode.Newarr:
                    pushed = SignatureOf(operation).MakeSzArrayType();
                    instruction = new CilInstruction(op, operation.Operand);
                    break;
                case CilCode.Ldelem:
                    pushed = ElementOf(Peek(stack, 1));
                    instruction = Element(pushed, false);
                    break;
                case CilCode.Stelem:
                    instruction = Element(ElementOf(Peek(stack, 2)), true);
                    break;
                case CilCode.Ldelema:
                {
                    var element = ElementOf(Peek(stack, 1));
                    pushed = new ByReferenceTypeSignature(element);
                    instruction = new CilInstruction(op, element.ToTypeDefOrRef());
                    break;
                }
                case CilCode.Ldobj:
                    pushed = PointedAt(top);
                    instruction = new CilInstruction(op, pushed.ToTypeDefOrRef());
                    break;
                case CilCode.Stobj:
                    instruction = new CilInstruction(op, PointedAt(Peek(stack, 1)).ToTypeDefOrRef());
                    break;
                case CilCode.Castclass:
                case CilCode.Isinst:
                case CilCode.Unbox_Any:
                    pushed = SignatureOf(operation);
                    instruction = new CilInstruction(op, operation.Operand);
                    break;
                case CilCode.Ldstr:
                    pushed = corLib.String;
                    instruction = new CilInstruction(op, operation.Operand);
                    break;
                case CilCode.Ldc_I4:
                    pushed = corLib.Int32;
                    instruction = CilInstruction.CreateLdcI4((int)operation.Operand);
                    break;
                case CilCode.Br:
                case CilCode.Brtrue:
                case CilCode.Brfalse:
                case CilCode.Leave:
                    Follow((int)operation.Operand);
                    instruction = new CilInstruction(op, starts[(int)operation.Operand].CreateLabel());
                    break;
                case CilCode.Endfinally:
                    instruction = new CilInstruction(source.Clauses.Any(c => c.Kind == 1 && c.FilterStart <= index &&
                        index < c.HandlerStart) ? CilOpCodes.Endfilter : op);
                    break;
                default:
                    pushed = ResultOf(op, stack);
                    instruction = new CilInstruction(op, operation.Operand);
                    break;
            }
            to.Add(instruction);
            Apply(instruction, stack, pushed);
            return Ends(op);
        }

        private void Follow(int target)
        {
            if (target < 0 || target >= starts.Length)
                throw new VmUnsupportedException("a jump out of the method");
            if (starts[target] == null)
                starts[target] = new CilInstruction(CilOpCodes.Nop);
        }

        private void Apply(CilInstruction instruction, List<TypeSignature> stack, TypeSignature pushed)
        {
            StackEffect.Of(instruction, out int pushes, out int pops);
            if (instruction.OpCode.Code == CilCode.Ret)
                pops = StackEffect.IsVoid(method.Signature.ReturnType) ? 0 : 1;
            if (pops < 0)
                pops = stack.Count;
            if (pops > stack.Count)
                throw new VmUnsupportedException("an operation without its operands: " + instruction);
            stack.RemoveRange(stack.Count - pops, pops);
            for (int i = 0; i < pushes; i++)
            {
                stack.Add(pushed);
            }
        }

        private void WriteHashed(VmOperation operation, List<CilInstruction> to, List<TypeSignature> stack)
        {
            bool first = IsText(Peek(stack, 1)), second = IsText(Peek(stack, 0));
            if (operation.Length != null)
            {
                to.Add(CilInstruction.CreateLdcI4(operation.Length.Value));
                to.Add(new CilInstruction(CilOpCodes.Call, Hashes.Contains(operation.Hash)));
            }
            else if (first && second)
            {
                var signature = MethodSignature.CreateStatic(corLib.Boolean, new TypeSignature[] { corLib.String, corLib.String });
                to.Add(new CilInstruction(CilOpCodes.Call, new MemberReference(corLib.String.Type, "op_Equality", signature)));
            }
            else
            {
                var hash = new CilInstruction(CilOpCodes.Call, Hashes.Compute(operation.Hash));
                if (second)
                    to.Add(hash);
                if (first)
                {
                    var other = new CilLocalVariable(corLib.Double);
                    to.Add(new CilInstruction(CilOpCodes.Stloc, other));
                    to.Add(hash);
                    to.Add(new CilInstruction(CilOpCodes.Ldloc, other));
                }
                to.Add(new CilInstruction(CilOpCodes.Ceq));
            }
            if (operation.Negated)
            {
                to.Add(CilInstruction.CreateLdcI4(0));
                to.Add(new CilInstruction(CilOpCodes.Ceq));
            }
            stack.RemoveRange(stack.Count - 2, 2);
            stack.Add(corLib.Boolean);
        }

        private static bool IsText(TypeSignature type)
        {
            return type?.ElementType == ElementType.String;
        }

        private static TypeSignature Peek(List<TypeSignature> stack, int depth)
        {
            return depth < stack.Count ? stack[stack.Count - 1 - depth] : null;
        }

        private TypeSignature Merge(TypeSignature known, TypeSignature stored)
        {
            if (known == null || stored == null) return known ?? stored;
            return known.FullName == stored.FullName ? known : corLib.Object;
        }

        private static TypeSignature Instantiate(TypeSignature type, ITypeDescriptor owner, MethodSpecification called)
        {
            var arguments = (owner as TypeSpecification)?.Signature as GenericInstanceTypeSignature;
            if (arguments == null && called == null) return type;
            return type.InstantiateGenericTypes(new GenericContext(arguments, called?.Signature));
        }

        private TypeSignature SignatureOf(VmOperation operation)
        {
            return ((ITypeDefOrRef)operation.Operand).ToTypeSignature(module.RuntimeContext);
        }

        private TypeSignature ElementOf(TypeSignature array)
        {
            var type = (array as SzArrayTypeSignature)?.BaseType;
            if (type == null)
                missing = "an array of an unknown type";
            return type ?? corLib.Object;
        }

        private TypeSignature PointedAt(TypeSignature pointer)
        {
            var type = (pointer as ByReferenceTypeSignature)?.BaseType ?? (pointer as PointerTypeSignature)?.BaseType;
            if (type == null)
                missing = "a pointer to an unknown type";
            return type ?? corLib.Object;
        }

        private static CilInstruction Element(TypeSignature type, bool store)
        {
            switch (type.ElementType)
            {
                case ElementType.I1:
                    return new CilInstruction(store ? CilOpCodes.Stelem_I1 : CilOpCodes.Ldelem_I1);
                case ElementType.U1:
                case ElementType.Boolean:
                    return new CilInstruction(store ? CilOpCodes.Stelem_I1 : CilOpCodes.Ldelem_U1);
                case ElementType.I2:
                    return new CilInstruction(store ? CilOpCodes.Stelem_I2 : CilOpCodes.Ldelem_I2);
                case ElementType.U2:
                case ElementType.Char:
                    return new CilInstruction(store ? CilOpCodes.Stelem_I2 : CilOpCodes.Ldelem_U2);
                case ElementType.I4:
                    return new CilInstruction(store ? CilOpCodes.Stelem_I4 : CilOpCodes.Ldelem_I4);
                case ElementType.U4:
                    return new CilInstruction(store ? CilOpCodes.Stelem_I4 : CilOpCodes.Ldelem_U4);
                case ElementType.I8:
                case ElementType.U8:
                    return new CilInstruction(store ? CilOpCodes.Stelem_I8 : CilOpCodes.Ldelem_I8);
                case ElementType.R4:
                    return new CilInstruction(store ? CilOpCodes.Stelem_R4 : CilOpCodes.Ldelem_R4);
                case ElementType.R8:
                    return new CilInstruction(store ? CilOpCodes.Stelem_R8 : CilOpCodes.Ldelem_R8);
                case ElementType.Class:
                case ElementType.Object:
                case ElementType.String:
                case ElementType.SzArray:
                    return new CilInstruction(store ? CilOpCodes.Stelem_Ref : CilOpCodes.Ldelem_Ref);
                default:
                    return new CilInstruction(store ? CilOpCodes.Stelem : CilOpCodes.Ldelem, type.ToTypeDefOrRef());
            }
        }

        private TypeSignature ResultOf(CilOpCode op, List<TypeSignature> stack)
        {
            string name = op.Mnemonic;
            if (name.StartsWith("conv."))
                return Converted(name.Split('.').Last(p => p != "un"));
            switch (op.Code)
            {
                case CilCode.Dup:
                case CilCode.Neg:
                case CilCode.Not:
                case CilCode.Ckfinite:
                    return Peek(stack, 0);
                case CilCode.Ceq:
                case CilCode.Cgt:
                case CilCode.Cgt_Un:
                case CilCode.Clt:
                case CilCode.Clt_Un:
                    return corLib.Boolean;
                case CilCode.Ldc_I8:
                    return corLib.Int64;
                case CilCode.Ldc_R4:
                    return corLib.Single;
                case CilCode.Ldc_R8:
                    return corLib.Double;
                case CilCode.Ldlen:
                    return corLib.UIntPtr;
                case CilCode.Box:
                    return corLib.Object;
                case CilCode.Ldftn:
                    return corLib.IntPtr;
                case CilCode.Ldnull:
                case CilCode.Ldtoken:
                case CilCode.Localloc:
                    return null;
                default:
                    return Peek(stack, 1);
            }
        }

        private TypeSignature Converted(string to)
        {
            switch (to)
            {
                case "i1":
                    return corLib.SByte;
                case "u1":
                    return corLib.Byte;
                case "i2":
                    return corLib.Int16;
                case "u2":
                    return corLib.UInt16;
                case "i4":
                    return corLib.Int32;
                case "u4":
                    return corLib.UInt32;
                case "i8":
                    return corLib.Int64;
                case "u8":
                    return corLib.UInt64;
                case "i":
                    return corLib.IntPtr;
                case "u":
                    return corLib.UIntPtr;
                case "r4":
                    return corLib.Single;
                default:
                    return corLib.Double;
            }
        }
    }
}
