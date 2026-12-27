using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Collections;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Unrika.Emulation;
using Unrika.Il;

namespace Unrika.Rika.Vm
{
    internal class VmOperation
    {
        public CilOpCode OpCode;
        public object Operand;

        // Set on a comparison with a hash that took the place of a comparison with a string.
        public MethodDefinition Hash;
        public bool Negated;
        public int? Length;

        public override string ToString()
        {
            return OpCode.Mnemonic + (Operand == null ? "" : " " + Operand) + (Hash == null ? "" : " hashed");
        }
    }

    internal class VmUnsupportedException : Exception
    {
        public VmUnsupportedException(string message) : base(message)
        {
        }
    }

    // Follows an opcode's own code with its operands known and the virtual stack unknown, and notes what it does.
    // A fused opcode is many ordinary ones in a row, so it needs nothing special.
    internal class VmLifter
    {
        private enum Known
        {
            Unknown,
            Locals,
            Arguments,
            Local,
            Argument,
            Stack,
            Popped,
            Coerced,
            Peeked,
            Member,
            Handle,
            Function,
            VirtualFunction,
            Constant,
            Default,
            Boxed,
            Hash,
            HashEquals,
            Type,
            Exception,
        }

        private class Symbol
        {
            public readonly Known Kind;
            public readonly object Data;
            public int At;

            public Symbol(Known kind, object data = null)
            {
                Kind = kind;
                Data = data;
            }
        }

        private class Cells
        {
            public object[] Items;
        }

        private class DoneException : Exception
        {
        }

        private const int MaxSteps = 200000;
        private const int Untouched = -559038737;

        private readonly ModuleDefinition module;
        private readonly VmRuntime runtime;
        private readonly VmReader reader;
        private readonly VmHelpers helpers;
        private readonly FieldDefinition locals;

        private List<VmOperation> operations;
        private int steps, depth;
        private bool invokes;
        private EmulatedInstance current;
        private bool zero, asked;

        public VmLifter(VmRuntime runtime, VmReader reader)
        {
            module = runtime.Handler.DeclaringModule;
            this.runtime = runtime;
            this.reader = reader;
            helpers = new VmHelpers(runtime);
            var setter = runtime.Context.Methods.First(m => m.Signature.ParameterTypes.Count == 2 &&
                m.Signature.ParameterTypes[0].ElementType == ElementType.I4 &&
                m.Signature.ParameterTypes[1].GetUnderlyingTypeDefOrRef() == runtime.Value);
            var getter = setter.CilMethodBody.Instructions.Select(i => i.Operand).OfType<MethodDefinition>().First();
            locals = getter.CilMethodBody.Instructions.Select(i => i.Operand).OfType<FieldDefinition>().First();
        }

        public List<VmOperation> Lift(EmulatedInstance handler)
        {
            var execute = VmReader.Override(handler.Type, runtime.Execute);
            if (CallsTo(execute, "Substring"))
                return new List<VmOperation> { Contains(handler, execute) };
            zero = true;
            int? whenZero = Run(handler, execute);
            if (!asked)
            {
                if (whenZero == int.MaxValue)
                    Emit(CilOpCodes.Ret);
                else if (whenZero != null)
                    Emit(CilOpCodes.Br, whenZero.Value);
                else if (operations.Count == 0 && execute.CilMethodBody.Instructions.Any(i =>
                        i.OpCode.Code != CilCode.Nop && i.OpCode.Code != CilCode.Ret))
                    throw new VmUnsupportedException("an opcode that was not recognised");
                return Balanced();
            }
            zero = false;
            int? otherwise = Run(handler, execute);
            if (whenZero != null && otherwise == null)
                Emit(CilOpCodes.Brfalse, whenZero.Value);
            else if (whenZero == null && otherwise != null)
                Emit(CilOpCodes.Brtrue, otherwise.Value);
            else
                throw new VmUnsupportedException("a branch that goes both ways");
            return Balanced();
        }

        // An operation that was missed would leave the stack different from the interpreter's.
        private List<VmOperation> Balanced()
        {
            bool leaves = invokes || operations.Any(o => o.OpCode.FlowControl == CilFlowControl.Return ||
                o.OpCode.FlowControl == CilFlowControl.Throw || o.OpCode.Code == CilCode.Leave);
            if (!leaves && operations.Sum(EffectOf) != depth)
                throw new VmUnsupportedException("an opcode that was only partly recognised: " + string.Join("; ", operations));
            return operations;
        }

        private static int EffectOf(VmOperation operation)
        {
            StackEffect.Of(new CilInstruction(operation.OpCode, operation.Operand), out int pushes, out int pops);
            return pushes - pops;
        }

        private VmOperation Contains(EmulatedInstance handler, MethodDefinition execute)
        {
            return new VmOperation
            {
                OpCode = CilOpCodes.Ceq,
                Hash = execute.CilMethodBody.Instructions.Select(i => i.Operand).OfType<MethodDefinition>()
                    .First(m => helpers.KindOf(m) == VmHelper.Hash),
                Length = (int)LoadElement(0, handler.Fields.Values.OfType<Array>().First(), false),
            };
        }

        private static bool CallsTo(MethodDefinition method, string name)
        {
            return method.CilMethodBody.Instructions.Any(i => (i.Operand as IMethodDescriptor)?.Name == name);
        }

        // Returns where it continues, if that is not the next opcode.
        private int? Run(EmulatedInstance handler, MethodDefinition execute)
        {
            operations = new List<VmOperation>();
            steps = 0;
            depth = 0;
            invokes = false;
            asked = false;
            current = handler;
            var context = new EmulatedInstance(runtime.Context);
            foreach (FieldDefinition field in runtime.Context.Fields.Where(f => !f.IsStatic))
            {
                var type = field.Signature.FieldType;
                if (type.GetUnderlyingTypeDefOrRef() == runtime.Stack)
                    context.Fields[field] = new Symbol(Known.Stack);
                else if ((type as SzArrayTypeSignature)?.BaseType.GetUnderlyingTypeDefOrRef() == runtime.Value)
                    context.Fields[field] = new Symbol(field == locals ? Known.Locals : Known.Arguments);
                else if (type.ElementType == ElementType.I4)
                    context.Fields[field] = Untouched;
                else
                    context.Fields[field] = new Symbol(type.FullName == "System.Exception" ? Known.Exception : Known.Unknown);
            }
            try
            {
                Walk(execute, new object[] { handler, context });
            }
            catch (DoneException)
            {
                return null;
            }
            var moved = context.Fields.Where(f => f.Key.Signature.FieldType.ElementType == ElementType.I4 &&
                !Untouched.Equals(f.Value)).ToList();
            if (moved.Count == 0) return null;
            if (!(moved[0].Value is int))
                throw new VmUnsupportedException("a jump to an unknown place");
            return (int)moved[0].Value;
        }

        private void Emit(CilOpCode code, object operand = null)
        {
            operations.Add(new VmOperation { OpCode = code, Operand = operand });
        }

        private static readonly Symbol Unknown = new Symbol(Known.Unknown);

        private static bool Is(object value, Known kind)
        {
            return (value as Symbol)?.Kind == kind;
        }

        private static object MemberOf(object value)
        {
            return Is(value, Known.Member) ? ((Symbol)value).Data : null;
        }

        private object Pop()
        {
            depth--;
            return new Symbol(Known.Popped) { At = operations.Count };
        }

        private void Push(object value)
        {
            depth++;
            var instance = value as EmulatedInstance;
            if (instance != null)
            {
                PushAddress(instance);
                return;
            }
            var symbol = value as Symbol;
            if (symbol == null) return;
            switch (symbol.Kind)
            {
                case Known.Constant:
                    PushConstant(symbol.Data);
                    break;
                case Known.Local:
                    Emit(CilOpCodes.Ldloc, symbol.Data);
                    break;
                case Known.Argument:
                    Emit(CilOpCodes.Ldarg, symbol.Data);
                    break;
                case Known.Handle:
                    Emit(CilOpCodes.Ldtoken, symbol.Data);
                    break;
                case Known.Function:
                    Emit(CilOpCodes.Ldftn, symbol.Data);
                    break;
                case Known.VirtualFunction:
                    // The interpreter forgets to take the object off its stack.
                    depth--;
                    Emit(CilOpCodes.Ldvirtftn, symbol.Data);
                    break;
                case Known.Peeked:
                    Emit(CilOpCodes.Dup);
                    break;
                case Known.Popped:
                    // Unless something was done with it, this is a read through a pointer.
                    if (symbol.At == operations.Count)
                        Emit(CilOpCodes.Ldobj);
                    break;
                case Known.HashEquals:
                    operations.Add((VmOperation)symbol.Data);
                    break;
            }
        }

        private void PushConstant(object value)
        {
            if (value == null)
                Emit(CilOpCodes.Ldnull);
            else if (value is string)
                Emit(CilOpCodes.Ldstr, value);
            else if (value is int)
                Emit(CilOpCodes.Ldc_I4, value);
            else if (value is long)
                Emit(CilOpCodes.Ldc_I8, value);
            else if (value is float)
                Emit(CilOpCodes.Ldc_R4, value);
            else if (value is double)
                Emit(CilOpCodes.Ldc_R8, value);
            else
                throw new VmUnsupportedException("a constant of type " + value.GetType().Name);
        }

        private void PushAddress(EmulatedInstance address)
        {
            var array = address.Fields.Values.OfType<Symbol>()
                .FirstOrDefault(s => s.Kind == Known.Locals || s.Kind == Known.Arguments);
            var field = address.Fields.Values.Select(MemberOf).FirstOrDefault(m => m != null) as IFieldDescriptor;
            if (array != null)
            {
                var index = address.Fields.Values.OfType<int>().First();
                Emit(array.Kind == Known.Locals ? CilOpCodes.Ldloca : CilOpCodes.Ldarga, index);
            }
            else if (field != null)
                Emit(field.ResolveFieldDef()?.IsStatic == true ? CilOpCodes.Ldsflda : CilOpCodes.Ldflda, field);
            else if (address.Fields.Values.All(v => Is(v, Known.Popped)))
                Emit(CilOpCodes.Ldelema);
            else
                throw new VmUnsupportedException("the address of something unexpected");
        }

        private object Walk(MethodDefinition method, object[] args)
        {
            var body = method.CilMethodBody;
            if (body == null)
                throw new VmUnsupportedException("a call to a method without a body");
            var code = body.Instructions;
            code.CalculateOffsets();
            var variables = body.LocalVariables.Select(v => DefaultOf(v.VariableType)).ToArray();
            var stack = new Stack<object>();
            int at = 0;
            while (true)
            {
                if (++steps > MaxSteps)
                    throw new VmUnsupportedException("an opcode that does not end");
                var instruction = code[at++];
                var op = instruction.OpCode.Code;
                if (instruction.IsLdcI4())
                {
                    stack.Push(instruction.GetLdcI4Constant());
                    continue;
                }
                if (instruction.IsLdloc())
                {
                    stack.Push(variables[instruction.GetLocalVariable(body.LocalVariables).Index]);
                    continue;
                }
                if (instruction.IsStloc())
                {
                    variables[instruction.GetLocalVariable(body.LocalVariables).Index] = stack.Pop();
                    continue;
                }
                if (instruction.IsLdarg())
                {
                    stack.Push(args[ArgumentIndex(instruction, method)]);
                    continue;
                }
                switch (op)
                {
                    case CilCode.Ldloca:
                    case CilCode.Ldloca_S:
                    {
                        int index = instruction.GetLocalVariable(body.LocalVariables).Index;
                        stack.Push(new EmulatedRef { Get = () => variables[index], Set = v => variables[index] = v });
                        break;
                    }
                    case CilCode.Ldarga:
                    case CilCode.Ldarga_S:
                    {
                        int index = ArgumentIndex(instruction, method);
                        stack.Push(new EmulatedRef { Get = () => args[index], Set = v => args[index] = v });
                        break;
                    }
                    case CilCode.Starg:
                    case CilCode.Starg_S:
                        args[ArgumentIndex(instruction, method)] = stack.Pop();
                        break;
                    case CilCode.Ldnull:
                        stack.Push(null);
                        break;
                    case CilCode.Ldstr:
                    case CilCode.Ldc_I8:
                    case CilCode.Ldc_R4:
                    case CilCode.Ldc_R8:
                    case CilCode.Ldftn:
                        stack.Push(Unknown);
                        break;
                    case CilCode.Ldtoken:
                        stack.Push(new Symbol(Known.Type, instruction.Operand));
                        break;
                    case CilCode.Nop:
                    case CilCode.Castclass:
                    case CilCode.Unbox_Any:
                    case CilCode.Constrained:
                    case CilCode.Endfinally:
                        break;
                    case CilCode.Dup:
                        stack.Push(stack.Peek());
                        break;
                    case CilCode.Pop:
                        if (Is(stack.Pop(), Known.Popped))
                            Emit(CilOpCodes.Pop);
                        break;
                    case CilCode.Box:
                        if (Is(stack.Peek(), Known.Unknown))
                        {
                            stack.Pop();
                            stack.Push(new Symbol(Known.Boxed, instruction.Operand));
                        }
                        break;
                    case CilCode.Isinst:
                        stack.Push(Cast(stack.Pop(), (ITypeDefOrRef)instruction.Operand));
                        break;
                    case CilCode.Initobj:
                        ((EmulatedRef)stack.Pop()).Set(DefaultOf(
                            ((ITypeDefOrRef)instruction.Operand).ToTypeSignature(module.RuntimeContext)));
                        break;
                    case CilCode.Newarr:
                    {
                        var length = stack.Pop();
                        stack.Push(length is int
                            ? new Cells { Items = NewItems((int)length, (ITypeDefOrRef)instruction.Operand) } : (object)Unknown);
                        break;
                    }
                    case CilCode.Ldlen:
                    {
                        var array = stack.Pop();
                        stack.Push(array is Cells ? ((Cells)array).Items.Length : (object)Unknown);
                        break;
                    }
                    case CilCode.Ldfld:
                        stack.Push(LoadField(Target(stack.Pop()), (instruction.Operand as IFieldDescriptor).ResolveFieldDef()));
                        break;
                    case CilCode.Ldflda:
                    {
                        var target = Target(stack.Pop());
                        var field = (instruction.Operand as IFieldDescriptor).ResolveFieldDef();
                        stack.Push(new EmulatedRef
                        {
                            Get = () => LoadField(target, field),
                            Set = v => StoreField(target, field, v),
                        });
                        break;
                    }
                    case CilCode.Stfld:
                    {
                        var value = stack.Pop();
                        StoreField(Target(stack.Pop()), (instruction.Operand as IFieldDescriptor).ResolveFieldDef(), value);
                        break;
                    }
                    case CilCode.Ldsfld:
                    {
                        var field = (instruction.Operand as IFieldDescriptor).ResolveFieldDef();
                        var value = field?.DeclaringModule == module ? reader.Emulator.LoadStatic(field) : null;
                        stack.Push(value is int ? value : Unknown);
                        break;
                    }
                    case CilCode.Stsfld:
                        stack.Pop();
                        break;
                    case CilCode.Ldind_Ref:
                    case CilCode.Ldobj:
                    case CilCode.Ldind_I4:
                    case CilCode.Ldind_U4:
                    case CilCode.Ldind_U1:
                        stack.Push(Target(stack.Pop()));
                        break;
                    case CilCode.Stind_Ref:
                    case CilCode.Stobj:
                    case CilCode.Stind_I4:
                    case CilCode.Stind_I1:
                    {
                        var value = stack.Pop();
                        (stack.Pop() as EmulatedRef)?.Set(value);
                        break;
                    }
                    case CilCode.Call:
                    case CilCode.Callvirt:
                    case CilCode.Newobj:
                        Call(method, instruction, stack);
                        break;
                    case CilCode.Ret:
                        return stack.Count == 0 ? null : stack.Pop();
                    case CilCode.Throw:
                    {
                        var thrown = stack.Pop();
                        if (!Is(thrown, Known.Popped) && !Is(thrown, Known.Peeked) && !Is(thrown, Known.Exception))
                            throw new VmUnsupportedException("an opcode the interpreter itself rejects");
                        if (operations.Count != 0 && operations[operations.Count - 1].OpCode.Code == CilCode.Pop)
                            operations.RemoveAt(operations.Count - 1);
                        Emit(Is(thrown, Known.Exception) ? CilOpCodes.Rethrow : CilOpCodes.Throw);
                        throw new DoneException();
                    }
                    case CilCode.Br:
                    case CilCode.Br_S:
                    case CilCode.Leave:
                    case CilCode.Leave_S:
                        at = IndexOf(code, (ICilLabel)instruction.Operand);
                        break;
                    case CilCode.Switch:
                    {
                        var index = stack.Pop();
                        var labels = (IList<ICilLabel>)instruction.Operand;
                        if (index is int && (uint)(int)index < labels.Count)
                            at = IndexOf(code, labels[(int)index]);
                        break;
                    }
                    default:
                        if (instruction.IsConditionalBranch())
                        {
                            if (Taken(code, at, instruction, stack))
                                at = IndexOf(code, (ICilLabel)instruction.Operand);
                        }
                        else if (instruction.OpCode.Mnemonic.StartsWith("ldelem"))
                            stack.Push(LoadElement(stack.Pop(), stack.Pop(), op == CilCode.Ldelem_Ref));
                        else if (instruction.OpCode.Mnemonic.StartsWith("stelem"))
                            StoreElement(stack.Pop(), stack.Pop(), stack.Pop());
                        else
                            Compute(op, instruction, stack);
                        break;
                }
            }
        }

        private static object[] NewItems(int length, ITypeDefOrRef type)
        {
            var items = new object[length];
            if (type.FullName == "System.Int32")
                Array.Fill(items, 0);
            return items;
        }

        private object DefaultOf(TypeSignature type)
        {
            switch (type.ElementType)
            {
                case ElementType.Boolean:
                case ElementType.Char:
                case ElementType.I1:
                case ElementType.U1:
                case ElementType.I2:
                case ElementType.U2:
                case ElementType.I4:
                case ElementType.U4:
                    return 0;
            }
            var definition = type.GetUnderlyingTypeDefOrRef() as TypeDefinition;
            if (definition == null || !definition.IsValueType) return null;
            return definition.IsEnum ? 0 : (object)new EmulatedInstance(definition);
        }

        private static int ArgumentIndex(CilInstruction instruction, MethodDefinition method)
        {
            var parameter = instruction.GetParameter(method.Parameters);
            return parameter == method.Parameters.ThisParameter ? 0 : parameter.MethodSignatureIndex;
        }

        private static int IndexOf(CilInstructionCollection code, ICilLabel label)
        {
            return code.GetIndexByOffset(label.Offset);
        }

        private static object Target(object value)
        {
            return value is EmulatedRef ? ((EmulatedRef)value).Get() : value;
        }

        // What is on the virtual stack is taken to be a plain value, never one of the interpreter's own references.
        private static object Cast(object value, ITypeDefOrRef to)
        {
            if (!Is(value, Known.Popped) && !Is(value, Known.Peeked) && !Is(value, Known.Coerced)) return value;
            var definition = to as TypeDefinition;
            if (definition != null)
                return definition.IsInterface || definition.IsAbstract ? null : value;
            switch (to.FullName)
            {
                case "System.String":
                case "System.Exception":
                case "System.Single":
                    return value;
                default:
                    return null;
            }
        }

        private object LoadField(object target, FieldDefinition field)
        {
            var instance = target as EmulatedInstance;
            if (instance == null) return Unknown;
            if (!instance.Fields.TryGetValue(field, out object value))
                instance.Fields[field] = value = DefaultOf(field.Signature.FieldType);
            return value;
        }

        private static void StoreField(object target, FieldDefinition field, object value)
        {
            var instance = target as EmulatedInstance;
            if (instance != null)
                instance.Fields[field] = value;
        }

        private object LoadElement(object index, object array, bool boxed)
        {
            if (Is(array, Known.Locals)) return new Symbol(Known.Local, index);
            if (Is(array, Known.Arguments)) return new Symbol(Known.Argument, index);
            if (array is Cells && index is int)
                return ((Cells)array).Items[(int)index];
            var operands = array as Array;
            if (operands == null || !(index is int)) return Unknown;

            var value = operands.GetValue((int)index);
            if (boxed) return new Symbol(Known.Constant, value);
            if (value == null) return 0;
            if (value is uint) return unchecked((int)(uint)value);
            return value is long || value is ulong ? value : Convert.ToInt32(value);
        }

        private void StoreElement(object value, object index, object array)
        {
            if (Is(array, Known.Locals))
                Emit(CilOpCodes.Stloc, index);
            else if (Is(array, Known.Arguments))
                Emit(CilOpCodes.Starg, index);
            else if (array is Cells && index is int)
                ((Cells)array).Items[(int)index] = value;
        }

        private static void Compute(CilCode op, CilInstruction instruction, Stack<object> stack)
        {
            StackEffect.Of(instruction, out int pushes, out int pops);
            var right = pops > 0 ? stack.Pop() : null;
            var left = pops > 1 ? stack.Pop() : null;
            if (pops > 2 || pushes != 1)
                throw new VmUnsupportedException("the instruction " + op);
            if (pops == 1)
            {
                if (right is long && op == CilCode.Conv_I4)
                    stack.Push(unchecked((int)(long)right));
                else
                    stack.Push(right is int ? Arithmetic.Unary(op, (int)right) ?? (object)Unknown : Unknown);
                return;
            }
            if (left is int && right is int)
            {
                stack.Push(Arithmetic.Binary(op, (int)left, (int)right) ?? (object)Unknown);
                return;
            }
            stack.Push(Relate(op, left, right));
        }

        private static object Relate(CilCode op, object left, object right)
        {
            if (Is(left, Known.Hash) && Is(right, Known.Hash) && op == CilCode.Ceq)
            {
                return new Symbol(Known.HashEquals, new VmOperation
                {
                    OpCode = CilOpCodes.Ceq,
                    Hash = (MethodDefinition)((Symbol)left).Data,
                });
            }
            if (Is(left, Known.HashEquals) && op == CilCode.Ceq && right is int && (int)right == 0)
            {
                var equals = (VmOperation)((Symbol)left).Data;
                return new Symbol(Known.HashEquals, new VmOperation
                {
                    OpCode = equals.OpCode,
                    Hash = equals.Hash,
                    Negated = !equals.Negated,
                });
            }
            if (Is(left, Known.Type) || Is(right, Known.Type))
                return op == CilCode.Ceq ? 0 : (object)Unknown;
            if (left == null || right == null)
            {
                bool same = left == null && right == null;
                if (!same && Is(left ?? right, Known.Unknown)) return Unknown;
                if (op == CilCode.Ceq) return same ? 1 : 0;
                if (op == CilCode.Cgt_Un) return same ? 0 : 1;
            }
            return Unknown;
        }

        private static bool Taken(CilInstructionCollection code, int next, CilInstruction branch, Stack<object> stack)
        {
            var op = ShortToLong(branch.OpCode.Code);
            var right = stack.Pop();
            var left = op == CilCode.Brtrue || op == CilCode.Brfalse ? right : stack.Pop();
            if (left is int && right is int)
                return Arithmetic.Taken(op, (int)left, (int)right).Value;
            if (op == CilCode.Brtrue || op == CilCode.Brfalse)
            {
                if (!Is(right, Known.Unknown) && !Is(right, Known.HashEquals) && !Is(right, Known.Boxed))
                    return right != null == (op == CilCode.Brtrue);
            }
            else if (op == CilCode.Beq || op == CilCode.Bne_Un)
            {
                var same = Relate(CilCode.Ceq, left, right);
                if (same is int)
                    return (int)same == 1 == (op == CilCode.Beq);
            }
            return Fails(code, next);
        }

        private static CilCode ShortToLong(CilCode code)
        {
            return code >= CilCode.Br_S && code <= CilCode.Blt_Un_S ? code + (CilCode.Br - CilCode.Br_S) : code;
        }

        private static bool Fails(CilInstructionCollection code, int at)
        {
            while (at < code.Count && (code[at].OpCode.FlowControl == CilFlowControl.Next ||
                    code[at].OpCode.FlowControl == CilFlowControl.Call))
            {
                at++;
            }
            return at < code.Count && code[at].OpCode.Code == CilCode.Throw;
        }

        private void Call(MethodDefinition from, CilInstruction instruction, Stack<object> stack)
        {
            var called = (IMethodDescriptor)instruction.Operand;
            bool creates = instruction.OpCode.Code == CilCode.Newobj;
            int count = called.Signature.ParameterTypes.Count + (called.Signature.HasThis && !creates ? 1 : 0);
            var args = new object[count];
            for (int i = count - 1; i >= 0; i--)
            {
                args[i] = stack.Pop();
            }
            bool returns = creates || !StackEffect.IsVoid(called.Signature.ReturnType);
            var own = OwnMethod(called);
            var result = own != null ? CallOwn(own, args, creates) : CallFramework(from, called, args, creates);
            if (returns)
                stack.Push(result);
        }

        private MethodDefinition OwnMethod(IMethodDescriptor method)
        {
            var definition = method.ResolveMethodDef();
            return definition?.DeclaringModule == module ? definition : null;
        }

        private object CallOwn(MethodDefinition method, object[] args, bool creates)
        {
            var type = method.DeclaringType;
            if (type == runtime.Stack) return CallStack(method, args);
            if (type == runtime.Value) return CallValue(method, args, creates);
            if (type == runtime.Resolver && args.Length == 2 && args[1] is int)
                return new Symbol(Known.Member, reader.Lookup((int)args[1]));
            if (type.BaseType?.FullName == "System.Exception") return Unknown;
            if (creates)
            {
                var instance = new EmulatedInstance(type);
                Walk(method, new object[] { instance }.Concat(args).ToArray());
                return instance;
            }

            var helper = helpers.KindOf(method);
            if (helper != VmHelper.None) return CallHelper(method, helper, args);

            if (method.IsStatic) return Walk(method, args);
            var target = Target(args[0]) as EmulatedInstance;
            if (target != null)
            {
                var actual = method;
                if (method.IsVirtual)
                    actual = Overriding(target.Type, method);
                return Walk(actual, args);
            }
            // One of the interpreter's references, from the virtual stack.
            if (Is(args[0], Known.Popped))
            {
                if (args.Length == 1) return args[0];
                StoreThrough(args[1]);
                return null;
            }
            return Unknown;
        }

        private static MethodDefinition Overriding(TypeDefinition type, MethodDefinition declared)
        {
            for (; type != null; type = type.BaseType as TypeDefinition)
            {
                var found = type.Methods.FirstOrDefault(m => !m.IsAbstract && m.IsVirtual && m.Name == declared.Name &&
                    m.Signature.ParameterTypes.Count == declared.Signature.ParameterTypes.Count);
                if (found != null) return found;
            }
            return declared;
        }

        private void StoreThrough(object value)
        {
            if (Is(value, Known.Default))
                Emit(CilOpCodes.Initobj, ((Symbol)value).Data);
            else
                Emit(CilOpCodes.Stobj);
        }

        private object CallStack(MethodDefinition method, object[] args)
        {
            if (method.IsStatic)
                return helpers.KindOf(method) == VmHelper.Coerce ? CallHelper(method, VmHelper.Coerce, args) : Unknown;
            var types = method.Signature.ParameterTypes;
            bool returnsValue = VmRuntime.ReturnType(method) == runtime.Value;
            var body = method.CilMethodBody.Instructions;
            if (returnsValue && types.Count == 0 && body.Any(i => i.OpCode.Code == CilCode.Stfld)) return Pop();
            if (returnsValue) return new Symbol(Known.Peeked);
            if (types.Count != 0)
            {
                Push(args[1]);
                return null;
            }
            if (body.Any(i => (i.Operand as IMethodDescriptor)?.Name == "Clear"))
            {
                Emit(CilOpCodes.Leave, (int)LoadElement(0, current.Fields.Values.OfType<Array>().First(), false));
                throw new DoneException();
            }
            return Unknown;
        }

        private object CallValue(MethodDefinition method, object[] args, bool creates)
        {
            if (creates) return args[0];
            if (method.IsStatic)
                return VmRuntime.ReturnType(method) == runtime.Value ? new Symbol(Known.Default, MemberOf(args[0])) : Unknown;
            if (StackEffect.IsVoid(method.Signature.ReturnType))
            {
                StoreThrough(args[1]);
                return null;
            }
            switch (method.Signature.ReturnType.ElementType)
            {
                case ElementType.Class:
                    return VmRuntime.ReturnType(method) == runtime.Value ? args[0] : Unknown;
                case ElementType.ValueType:
                    return Unknown;
                default:
                    return args[0];
            }
        }

        private object CallHelper(MethodDefinition method, VmHelper helper, object[] args)
        {
            switch (helper)
            {
                case VmHelper.Binary:
                    EmitKnown(helpers.OperatorOf(method));
                    break;
                case VmHelper.Unary:
                    if (args[0] is Symbol && MemberOf(args[0]) != null)
                        return Walk(method, args);
                    Emit(helpers.UnaryOf(method));
                    break;
                case VmHelper.Compare:
                    EmitKnown(helpers.ComparisonOf(method, args.Length > 2 && args[2] is int && (int)args[2] != 0));
                    break;
                case VmHelper.IsZero:
                    asked = true;
                    return zero ? 1 : 0;
                case VmHelper.Hash:
                    return new Symbol(Known.Hash, method);
                case VmHelper.Convert:
                    EmitConversion(method, args);
                    break;
                case VmHelper.Coerce:
                    foreach (EmulatedRef reference in args.OfType<EmulatedRef>().Where(r => Is(r.Get(), Known.Popped)))
                    {
                        reference.Set(new Symbol(Known.Coerced));
                    }
                    break;
                case VmHelper.ConvertKind:
                case VmHelper.Constructor:
                    return args[0];
                case VmHelper.Call:
                {
                    var target = args.Select(MemberOf).FirstOrDefault(m => m != null);
                    if (target == null)
                        throw new VmUnsupportedException("a call to an unknown method");
                    bool isVirtual = args[args.Length - 1] is int && (int)args[args.Length - 1] != 0;
                    Emit(isVirtual ? CilOpCodes.Callvirt : CilOpCodes.Call, target);
                    // Some pop the arguments themselves and push the result only if there is one, which is not followed here.
                    if (StackEffect.IsVoid(method.Signature.ReturnType))
                        depth += EffectOf(operations[operations.Count - 1]);
                    else
                        invokes = true;
                    break;
                }
                case VmHelper.AboutMethod:
                    return method.Signature.ReturnType.ElementType == ElementType.Boolean ? 0 : (object)Unknown;
                case VmHelper.Unbox:
                    Emit(CilOpCodes.Unbox_Any, MemberOf(args[1]));
                    return 1;
            }
            return Unknown;
        }

        private void EmitKnown(CilOpCode? code)
        {
            if (code == null)
                throw new VmUnsupportedException("an operator that was not recognised");
            Emit(code.Value);
        }

        private void EmitConversion(MethodDefinition method, object[] args)
        {
            bool checks = args[args.Length - 1] is int && (int)args[args.Length - 1] != 0;
            bool unsigned = args.Length > 3 && args[2] is int && (int)args[2] != 0;
            object made;
            try
            {
                made = Walk(method, new object[] { Unknown }.Concat(args.Skip(1)).ToArray());
            }
            catch (VmUnsupportedException)
            {
                // Native integers are left to a second method.
                var native = method.DeclaringType.Methods.First(m => m.IsStatic && m.Signature.ParameterTypes.Count == 2 &&
                    m.Signature.ParameterTypes[0].ElementType == ElementType.Object &&
                    m.Signature.ParameterTypes[1].ElementType == ElementType.U1);
                made = Walk(native, new object[] { Unknown, args[1] });
            }
            var type = Is(made, Known.Boxed) ? (ITypeDefOrRef)((Symbol)made).Data : null;
            EmitKnown(VmHelpers.ConversionTo(type?.FullName, unsigned, checks));
        }

        private object CallFramework(MethodDefinition from, IMethodDescriptor called, object[] args, bool creates)
        {
            string type = called.DeclaringType.FullName;
            int arity = type.IndexOf('`');
            if (arity >= 0)
                type = type.Substring(0, arity);
            var target = args.Length == 0 ? null : Target(args[0]);
            var member = MemberOf(target);

            switch (type + "::" + called.Name)
            {
                case "System.Reflection.FieldInfo::GetValue":
                {
                    var field = (IFieldDescriptor)member;
                    Emit(IsStatic(field) ? CilOpCodes.Ldsfld : CilOpCodes.Ldfld, field);
                    return Unknown;
                }
                case "System.Reflection.FieldInfo::SetValue":
                {
                    var field = (IFieldDescriptor)member;
                    Emit(IsStatic(field) ? CilOpCodes.Stsfld : CilOpCodes.Stfld, field);
                    return null;
                }
                case "System.Reflection.FieldInfo::get_IsStatic":
                    return IsStatic((IFieldDescriptor)member) ? 1 : 0;
                case "System.Reflection.MethodBase::get_IsStatic":
                    return member is IMethodDescriptor ? (((IMethodDescriptor)member).Signature.HasThis ? 0 : 1) : (object)Unknown;
                case "System.Reflection.ConstructorInfo::Invoke":
                    Emit(CilOpCodes.Newobj, member);
                    depth += EffectOf(operations[operations.Count - 1]) - 1;
                    return Unknown;

                case "System.Type::get_TypeHandle":
                case "System.Reflection.FieldInfo::get_FieldHandle":
                case "System.Reflection.MethodBase::get_MethodHandle":
                    return new Symbol(Known.Handle, member);
                case "System.RuntimeMethodHandle::GetFunctionPointer":
                    return new Symbol(CallsTo(from, "GetBaseDefinition") ? Known.VirtualFunction : Known.Function,
                        (target as Symbol)?.Data);
                case "System.Type::GetTypeFromHandle":
                    return target;

                case "System.Array::CreateInstance":
                    Emit(CilOpCodes.Newarr, member);
                    return Unknown;
                case "System.Array::GetValue":
                    Emit(CilOpCodes.Ldelem);
                    return Unknown;
                case "System.Array::SetValue":
                    Emit(CilOpCodes.Stelem);
                    return null;
                case "System.Array::get_Length":
                case "System.Array::get_LongLength":
                    Emit(CilOpCodes.Ldlen);
                    return Unknown;

                case "System.Nullable::GetUnderlyingType":
                    Emit(CilOpCodes.Box, member);
                    return null;
                case "System.Type::IsAssignableFrom":
                    Emit(from.CilMethodBody.Instructions.Any(i =>
                        (i.Operand as IMethodDescriptor)?.DeclaringType?.FullName == "System.InvalidCastException")
                        ? CilOpCodes.Castclass : CilOpCodes.Isinst, member);
                    return 1;
                case "System.Type::get_IsValueType":
                    return 1;
                case "System.Single::IsNaN":
                    Emit(CilOpCodes.Ckfinite);
                    return 0;
                case "System.Runtime.InteropServices.Marshal::AllocHGlobal":
                    Emit(CilOpCodes.Localloc);
                    return Unknown;
                case "System.Collections.Generic.Stack::Pop":
                    Emit(CilOpCodes.Endfinally);
                    throw new DoneException();

                case "System.Runtime.InteropServices.Marshal::SizeOf":
                    return 8;
                case "System.Convert::ToInt32":
                    return args[0];
                case "System.Nullable::.ctor":
                    if (creates) return args[0];
                    ((EmulatedRef)args[0]).Set(args[1]);
                    return null;
                case "System.Nullable::get_HasValue":
                    return target == null ? 0 : 1;
                case "System.Nullable::get_Value":
                case "System.Nullable::GetValueOrDefault":
                    return target;
                case "System.IntPtr::.ctor":
                case "System.UIntPtr::.ctor":
                    return creates ? Unknown : null;
            }
            return Unknown;
        }

        private static bool IsStatic(IFieldDescriptor field)
        {
            var definition = field.ResolveFieldDef();
            if (definition == null)
                throw new VmUnsupportedException("a field that cannot be resolved: " + field.FullName);
            return definition.IsStatic;
        }
    }
}
