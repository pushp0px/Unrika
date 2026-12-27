using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Unrika.Rika;

namespace Unrika.Il
{
    // Folds constants, settles branches and drops dead code until nothing changes.
    internal class Cleaner
    {
        public void Clean(MethodDefinition method)
        {
            var body = method.CilMethodBody;
            if (body == null || body.Instructions.Count == 0) return;
            UseLocalsDirectly(body);
            for (int round = 0; round < 8; round++)
            {
                var graph = BlockGraph.Read(body);
                if (graph == null) break;
                Unflattener.Unflatten(body, graph);
                if (!Simplify(method, graph)) break;
                graph.Write();
                if (!body.Instructions.Any(i => i.OpCode.Code == CilCode.Switch))
                    break;
            }
            DropUnusedLocals(body);
            body.Instructions.OptimizeMacros();
        }

        private static void UseLocalsDirectly(CilMethodBody body)
        {
            var code = body.Instructions;
            code.ExpandMacros();

            for (int i = 1; i < code.Count; i++)
            {
                if ((code[i].OpCode.Code == CilCode.Ldind_I4 || code[i].OpCode.Code == CilCode.Ldind_U4) &&
                        code[i - 1].OpCode.Code == CilCode.Ldloca && Is32(code[i - 1].Operand))
                {
                    code[i - 1].OpCode = CilOpCodes.Ldloc;
                    code[i].ReplaceWithNop();
                }
                if (code[i].OpCode.Code != CilCode.Stind_I4) continue;
                int above = 1;
                for (int j = i - 1; j >= 0; j--)
                {
                    if (code[j].OpCode.FlowControl != CilFlowControl.Next && code[j].OpCode.FlowControl != CilFlowControl.Call)
                        break;
                    StackEffect.Of(code[j], out int pushes, out int pops);
                    if (above == 0)
                    {
                        if (code[j].OpCode.Code == CilCode.Ldloca && Is32(code[j].Operand))
                        {
                            code[i].ReplaceWith(CilOpCodes.Stloc, code[j].Operand);
                            code[j].ReplaceWithNop();
                        }
                        break;
                    }
                    above += pops - pushes;
                    if (above < 0 || code[j].OpCode.Code == CilCode.Dup)
                        break;
                }
            }
            code.CalculateOffsets();
        }

        private static bool Is32(object operand)
        {
            var local = operand as CilLocalVariable;
            if (local == null || local.VariableType == null) return false;
            return local.VariableType.ElementType == ElementType.I4 || local.VariableType.ElementType == ElementType.U4;
        }

        private bool Simplify(MethodDefinition method, BlockGraph graph)
        {
            for (int round = 0; round < 64; round++)
            {
                if (!graph.RemoveUnreachable(out bool changed)) return false;
                changed |= Join(graph);
                changed |= new Constants(method.CilMethodBody, graph).Substitute();
                foreach (Block block in graph.Blocks)
                {
                    changed |= Peephole(block);
                    changed |= SettleBranch(block);
                }
                changed |= Liveness.RemoveDeadStores(method.CilMethodBody, graph);
                if (!changed) break;
            }
            return true;
        }

        private static bool Join(BlockGraph graph)
        {
            bool changed = false;
            var entries = new Dictionary<Block, int> { [graph.Root.Entry] = 1 };
            foreach (Block block in graph.Blocks)
            {
                for (int i = 0; i < block.Targets.Length; i++)
                {
                    var to = Skip(block.Targets[i]);
                    changed |= to != block.Targets[i];
                    block.Targets[i] = to;
                }
                if (block.Next != null)
                {
                    var to = Skip(block.Next);
                    changed |= to != block.Next;
                    block.Next = to;
                }
                foreach (Block to in block.Successors)
                {
                    entries[to] = entries.GetValueOrDefault(to) + 1;
                }
            }
            foreach (Block block in graph.Blocks)
            {
                while (block.Targets.Length == 0 && block.Next != null && block.Next != block &&
                        block.Next.Region == block.Region && !block.Next.IsRegionEntry &&
                        entries.GetValueOrDefault(block.Next) == 1)
                {
                    var next = block.Next;
                    block.Code.AddRange(next.Code);
                    block.Targets = next.Targets;
                    block.Next = next.Next;
                    next.Code.Clear();
                    next.Targets = new Block[0];
                    next.Next = null;
                    entries[next] = 0;
                    changed = true;
                }
            }
            return changed;
        }

        private static Block Skip(Block block)
        {
            var from = block;
            for (int steps = 0; steps < 1000; steps++)
            {
                if (block.Code.Count != 0 || block.Next == null || block.Next.Region != block.Region)
                    return block;
                block = block.Next;
            }
            return from;
        }

        private static bool IsPure(CilInstruction instruction)
        {
            if (instruction.IsLdcI4()) return true;
            switch (instruction.OpCode.Code)
            {
                case CilCode.Ldloc:
                case CilCode.Ldloca:
                case CilCode.Ldarg:
                case CilCode.Ldarga:
                case CilCode.Ldarg_0:
                case CilCode.Ldarg_1:
                case CilCode.Ldarg_2:
                case CilCode.Ldarg_3:
                case CilCode.Ldarg_S:
                case CilCode.Ldarga_S:
                case CilCode.Ldnull:
                case CilCode.Ldstr:
                case CilCode.Ldc_I8:
                case CilCode.Ldc_R4:
                case CilCode.Ldc_R8:
                case CilCode.Dup:
                case CilCode.Ldtoken:
                case CilCode.Sizeof:
                case CilCode.Ldftn:
                    return true;
                default:
                    return false;
            }
        }

        private static bool IsPureUnary(CilCode code)
        {
            switch (code)
            {
                case CilCode.Neg:
                case CilCode.Not:
                case CilCode.Conv_I1:
                case CilCode.Conv_I2:
                case CilCode.Conv_I4:
                case CilCode.Conv_I8:
                case CilCode.Conv_U1:
                case CilCode.Conv_U2:
                case CilCode.Conv_U4:
                case CilCode.Conv_U8:
                case CilCode.Conv_I:
                case CilCode.Conv_U:
                case CilCode.Conv_R4:
                case CilCode.Conv_R8:
                case CilCode.Conv_R_Un:
                    return true;
                default:
                    return false;
            }
        }

        private static bool IsPureBinary(CilCode code)
        {
            switch (code)
            {
                case CilCode.Add:
                case CilCode.Sub:
                case CilCode.Mul:
                case CilCode.And:
                case CilCode.Or:
                case CilCode.Xor:
                case CilCode.Shl:
                case CilCode.Shr:
                case CilCode.Shr_Un:
                case CilCode.Ceq:
                case CilCode.Cgt:
                case CilCode.Cgt_Un:
                case CilCode.Clt:
                case CilCode.Clt_Un:
                    return true;
                default:
                    return false;
            }
        }

        private bool Peephole(Block block)
        {
            var done = new List<CilInstruction>(block.Code.Count);
            bool changed = false;

            Action<int, CilInstruction> replace = (count, with) =>
            {
                done.RemoveRange(done.Count - count, count);
                if (with != null)
                    done.Add(with);
                changed = true;
            };

            foreach (CilInstruction instruction in block.Code)
            {
                var code = instruction.OpCode.Code;
                if (code == CilCode.Nop)
                {
                    changed = true;
                    continue;
                }
                done.Add(instruction);
                if (code == CilCode.Sizeof && SizeOf(instruction.Operand as ITypeDefOrRef) != 0)
                    replace(1, CilInstruction.CreateLdcI4(SizeOf((ITypeDefOrRef)instruction.Operand)));
                var before = Back(done, 2);
                if (before == null) continue;
                bool constant = before.IsLdcI4();
                var called = instruction.Operand as IMethodDescriptor;
                int? one = constant ? Arithmetic.Unary(code, before.GetLdcI4Constant()) : null;
                int? two = constant && Back(done, 3)?.IsLdcI4() == true
                    ? Arithmetic.Binary(code, Back(done, 3).GetLdcI4Constant(), before.GetLdcI4Constant()) : null;
                if (code == CilCode.Pop)
                {
                    while (Back(done, 1)?.OpCode.Code == CilCode.Pop)
                    {
                        var made = Back(done, 2);
                        if (made == null) break;
                        if (IsPure(made))
                            replace(2, null);
                        else if (IsPureUnary(made.OpCode.Code))
                            replace(2, new CilInstruction(CilOpCodes.Pop));
                        else if (IsPureBinary(made.OpCode.Code))
                        {
                            replace(2, new CilInstruction(CilOpCodes.Pop));
                            done.Add(new CilInstruction(CilOpCodes.Pop));
                            var right = Back(done, 3);
                            if (right == null) break;
                            if (!IsPure(right)) break;
                            done.RemoveRange(done.Count - 3, 2);
                        }
                        else
                        {
                            break;
                        }
                    }
                }
                else if (code == CilCode.Conv_I4 &&
                        (before.OpCode.Code == CilCode.Conv_I8 || before.OpCode.Code == CilCode.Conv_I4) ||
                        code == CilCode.Conv_I8 && before.OpCode.Code == CilCode.Conv_I8)
                    replace(2, instruction);
                else if (code == CilCode.Dup && (constant || before.OpCode.Code == CilCode.Ldstr))
                    replace(1, new CilInstruction(before.OpCode, before.Operand));
                else if (one != null)
                    replace(2, CilInstruction.CreateLdcI4(one.Value));
                else if (two != null)
                    replace(3, CilInstruction.CreateLdcI4(two.Value));
                else if (before.OpCode.Code == CilCode.Ldstr && (code == CilCode.Call || code == CilCode.Callvirt) &&
                        called != null && called.Name?.Value == "get_Length" &&
                        called.DeclaringType?.FullName == "System.String" && before.Operand is string)
                    replace(2, CilInstruction.CreateLdcI4(((string)before.Operand).Length));
            }
            if (changed)
            {
                block.Code.Clear();
                block.Code.AddRange(done);
            }
            return changed;
        }

        private static int SizeOf(ITypeDefOrRef type)
        {
            switch (type?.FullName)
            {
                case "System.Boolean":
                case "System.SByte":
                case "System.Byte":
                    return 1;
                case "System.Char":
                case "System.Int16":
                case "System.UInt16":
                    return 2;
                case "System.Int32":
                case "System.UInt32":
                case "System.Single":
                    return 4;
                case "System.Int64":
                case "System.UInt64":
                case "System.Double":
                    return 8;
                default:
                    return 0;
            }
        }

        private static CilInstruction Back(List<CilInstruction> done, int n)
        {
            return done.Count >= n ? done[done.Count - n] : null;
        }

        private static bool SettleBranch(Block block)
        {
            if (block.Targets.Length == 0 || block.Next == null)
                return false;
            var code = block.Code;
            var branch = block.Last;
            int operands = branch.OpCode.Code == CilCode.Brtrue || branch.OpCode.Code == CilCode.Brfalse ||
                branch.OpCode.Code == CilCode.Switch ? 1 : 2;

            Block to = null;
            if (code.Count > operands && Enumerable.Range(2, operands).All(n => code[code.Count - n].IsLdcI4()))
            {
                int right = code[code.Count - 2].GetLdcI4Constant();
                if (branch.OpCode.Code == CilCode.Switch)
                    to = (uint)right < block.Targets.Length ? block.Targets[right] : block.Next;
                else
                {
                    bool? taken = Arithmetic.Taken(branch.OpCode.Code,
                        operands == 2 ? code[code.Count - 3].GetLdcI4Constant() : right, right);
                    if (taken != null)
                        to = taken.Value ? block.Targets[0] : block.Next;
                }
            }
            else if (operands == 1 && branch.OpCode.Code != CilCode.Switch && code.Count > 1 &&
                    code[code.Count - 2].OpCode.Code == CilCode.Ldnull)
                to = branch.OpCode.Code == CilCode.Brfalse ? block.Targets[0] : block.Next;
            if (to == null && block.Targets.All(t => t == block.Next))
                to = block.Next;
            if (to == null) return false;

            code.RemoveAt(code.Count - 1);
            for (int i = 0; i < operands; i++)
            {
                code.Add(new CilInstruction(CilOpCodes.Pop));
            }
            block.Targets = new Block[0];
            block.Next = to;
            return true;
        }

        private static void DropUnusedLocals(CilMethodBody body)
        {
            var used = body.Instructions.Select(i => i.Operand).OfType<CilLocalVariable>().ToHashSet();

            if (body.LocalVariables.All(used.Contains)) return;
            body.Instructions.ExpandMacros();
            used = body.Instructions.Select(i => i.Operand).OfType<CilLocalVariable>().ToHashSet();
            for (int i = body.LocalVariables.Count - 1; i >= 0; i--)
            {
                if (!used.Contains(body.LocalVariables[i]))
                    body.LocalVariables.RemoveAt(i);
            }
        }
    }
}
