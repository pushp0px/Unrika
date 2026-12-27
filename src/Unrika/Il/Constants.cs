using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Unrika.Il
{
    internal class Constants
    {
        private readonly BlockGraph graph;
        private readonly HashSet<CilLocalVariable> tracked;
        private readonly HashSet<CilLocalVariable> writtenOnTheWayOut = new HashSet<CilLocalVariable>();
        private readonly Dictionary<Block, Dictionary<CilLocalVariable, int>> onEntry = new Dictionary<Block,
            Dictionary<CilLocalVariable, int>>();
        private readonly bool startsZeroed;

        public Constants(CilMethodBody body, BlockGraph graph)
        {
            this.graph = graph;
            startsZeroed = body.InitializeLocals;
            tracked = body.LocalVariables.Where(v => v.VariableType.ElementType == ElementType.I4 ||
                v.VariableType.ElementType == ElementType.U4 ||
                v.VariableType.ElementType == ElementType.Boolean).ToHashSet();
            foreach (Block block in graph.Blocks)
            {
                foreach (CilInstruction instruction in block.Code)
                {
                    if (instruction.OpCode.Code == CilCode.Ldloca)
                        tracked.Remove((CilLocalVariable)instruction.Operand);
                }
            }

            foreach (Clause clause in graph.Clauses)
            {
                if (clause.Handler.HandlerType == CilExceptionHandlerType.Finally ||
                        clause.Handler.HandlerType == CilExceptionHandlerType.Fault)
                {
                    foreach (Block block in graph.Blocks)
                    {
                        if (clause.Body.Contains(block.Region))
                        {
                            foreach (CilInstruction instruction in block.Code)
                            {
                                if (instruction.OpCode.Code == CilCode.Stloc)
                                    writtenOnTheWayOut.Add((CilLocalVariable)instruction.Operand);
                            }
                        }
                    }
                }
            }
        }

        public bool Substitute()
        {
            if (tracked.Count == 0) return false;
            Solve();
            bool changed = false;
            foreach (Block block in graph.Blocks)
            {
                if (onEntry.TryGetValue(block, out Dictionary<CilLocalVariable, int> known))
                    Walk(block, new Dictionary<CilLocalVariable, int>(known), ref changed, true);
            }
            return changed;
        }

        private void Solve()
        {
            var pending = new Queue<Block>();
            onEntry[graph.Root.Entry] = startsZeroed && graph.Root.Entry.Region == graph.Root
                ? tracked.ToDictionary(v => v, v => 0) : new Dictionary<CilLocalVariable, int>();
            pending.Enqueue(graph.Root.Entry);
            foreach (Clause clause in graph.Clauses)
            {
                foreach (Block entry in new[] { clause.Body.Entry, clause.Filter?.Entry })
                {
                    if (entry != null && onEntry.TryAdd(entry, new Dictionary<CilLocalVariable, int>()))
                        pending.Enqueue(entry);
                }
            }

            bool ignored = false;
            while (pending.TryDequeue(out Block block))
            {
                var after = new Dictionary<CilLocalVariable, int>(onEntry[block]);
                Walk(block, after, ref ignored, false);
                if (block.Last?.OpCode.Code == CilCode.Leave)
                {
                    foreach (CilLocalVariable written in writtenOnTheWayOut)
                    {
                        after.Remove(written);
                    }
                }
                foreach (Block next in block.Successors)
                {
                    if (!onEntry.TryGetValue(next, out Dictionary<CilLocalVariable, int> known))
                    {
                        onEntry[next] = new Dictionary<CilLocalVariable, int>(after);
                        pending.Enqueue(next);
                        continue;
                    }

                    var disputed = known.Where(k => !after.TryGetValue(k.Key, out int v) || v != k.Value)
                        .Select(k => k.Key).ToList();
                    foreach (CilLocalVariable local in disputed)
                    {
                        known.Remove(local);
                    }
                    if (disputed.Count != 0)
                        pending.Enqueue(next);
                }
            }
        }

        private void Walk(Block block, Dictionary<CilLocalVariable, int> known, ref bool changed, bool replace)
        {
            int? made = null;
            foreach (CilInstruction instruction in block.Code)
            {
                int? result = null;
                if (instruction.IsLdcI4())
                    result = instruction.GetLdcI4Constant();
                else if (instruction.Operand is CilLocalVariable)
                {
                    var local = (CilLocalVariable)instruction.Operand;
                    if (instruction.OpCode.Code == CilCode.Stloc && tracked.Contains(local))
                    {
                        if (made != null)
                            known[local] = local.VariableType.ElementType == ElementType.Boolean ? (byte)made.Value : made.Value;
                        else
                            known.Remove(local);
                    }
                    else if (instruction.OpCode.Code == CilCode.Ldloc && known.TryGetValue(local, out int held))
                    {
                        result = held;
                        if (replace)
                        {
                            instruction.ReplaceWith(CilOpCodes.Ldc_I4, held);
                            changed = true;
                        }
                    }
                }
                else if (instruction.OpCode.Code == CilCode.Dup && made != null)
                    result = made;
                made = result;
            }
        }
    }
}
