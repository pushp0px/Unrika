using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Unrika.Il
{
    internal static class Liveness
    {
        public static bool RemoveDeadStores(CilMethodBody body, BlockGraph graph)
        {
            var addressed = new HashSet<CilLocalVariable>();
            foreach (Block block in graph.Blocks)
            {
                foreach (CilInstruction instruction in block.Code)
                {
                    if (instruction.OpCode.Code == CilCode.Ldloca)
                        addressed.Add((CilLocalVariable)instruction.Operand);
                }
            }
            var all = body.LocalVariables.Where(v => !addressed.Contains(v)).ToHashSet();
            if (all.Count == 0) return false;

            var onEntry = graph.Blocks.ToDictionary(b => b, b => new HashSet<CilLocalVariable>());
            var handlers = graph.Blocks.ToDictionary(b => b, b => BlockGraph.HandlersOf(b).ToArray());

            bool changed = false;

            Func<Block, bool, HashSet<CilLocalVariable>> walk = (block, replace) =>
            {
                var always = new HashSet<CilLocalVariable>();
                foreach (Block handler in handlers[block])
                {
                    always.UnionWith(onEntry[handler]);
                }
                var live = new HashSet<CilLocalVariable>(always);
                foreach (Block next in block.Successors)
                {
                    live.UnionWith(onEntry[next]);
                }

                if (block.Last?.OpCode.Code == CilCode.Endfinally || block.Last?.OpCode.Code == CilCode.Endfilter)
                    live.UnionWith(all);
                for (int i = block.Code.Count - 1; i >= 0; i--)
                {
                    var local = block.Code[i].Operand as CilLocalVariable;
                    if (local == null) continue;
                    if (addressed.Contains(local)) continue;
                    if (block.Code[i].OpCode.Code == CilCode.Ldloc)
                        live.Add(local);
                    else if (block.Code[i].OpCode.Code == CilCode.Stloc)
                    {
                        if (replace && !live.Contains(local))
                        {
                            block.Code[i].ReplaceWith(CilOpCodes.Pop);
                            changed = true;
                        }
                        else if (!always.Contains(local))
                            live.Remove(local);
                    }
                }
                return live;
            };

            bool growing = true;
            while (growing)
            {
                growing = false;
                for (int i = graph.Blocks.Count - 1; i >= 0; i--)
                {
                    var live = walk(graph.Blocks[i], false);
                    if (live.Count != onEntry[graph.Blocks[i]].Count)
                    {
                        onEntry[graph.Blocks[i]] = live;
                        growing = true;
                    }
                }
            }
            foreach (Block block in graph.Blocks)
            {
                walk(block, true);
            }
            return changed;
        }
    }
}
