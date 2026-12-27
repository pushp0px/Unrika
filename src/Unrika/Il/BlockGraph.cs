using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Unrika.Il
{
    internal class Block
    {
        public readonly List<CilInstruction> Code = new List<CilInstruction>();
        public Block[] Targets = new Block[0];
        public Block Next;
        public Region Region;

        public CilInstruction Last
        {
            get { return Code.Count == 0 ? null : Code[Code.Count - 1]; }
        }
        public bool IsRegionEntry
        {
            get { return Region.Entry == this; }
        }

        public IEnumerable<Block> Successors
        {
            get { return Next == null ? Targets : Targets.Append(Next); }
        }
    }

    internal class Region
    {
        public Region Parent;
        public Block Entry;
        public int Start, End;
        public readonly List<Clause> Protects = new List<Clause>();

        public bool Contains(Region other)
        {
            for (; other != null; other = other.Parent)
            {
                if (other == this) return true;
            }
            return false;
        }
    }

    internal class Clause
    {
        public CilExceptionHandler Handler;
        public Region Try, Body, Filter;
    }

    internal class BlockGraph
    {
        private readonly CilMethodBody body;

        public Region Root { get; private set; }
        public List<Block> Blocks { get; } = new List<Block>();
        public List<Clause> Clauses { get; } = new List<Clause>();

        private BlockGraph(CilMethodBody body)
        {
            this.body = body;
        }

        public static BlockGraph Read(CilMethodBody body)
        {
            var graph = new BlockGraph(body);
            body.Instructions.ExpandMacros();
            body.Instructions.CalculateOffsets();
            return body.Instructions.Count != 0 && graph.ReadRegions(out List<Region> regions) && graph.ReadBlocks(regions)
                ? graph : null;
        }

        private int IndexOf(ICilLabel label)
        {
            var target = (label as CilInstructionLabel)?.Instruction;
            if (target != null)
            {
                int at = body.Instructions.GetIndexByOffset(target.Offset);
                return at >= 0 && ReferenceEquals(body.Instructions[at], target) ? at : -1;
            }
            var last = body.Instructions[body.Instructions.Count - 1];
            return label.Offset >= last.Offset + last.Size
                ? body.Instructions.Count : body.Instructions.GetIndexByOffset(label.Offset);
        }

        private bool ReadRegions(out List<Region> regions)
        {
            Root = new Region { Start = 0, End = body.Instructions.Count };
            var byRange = new Dictionary<Tuple<int, int, bool>, Region>();
            regions = new List<Region> { Root };

            foreach (CilExceptionHandler handler in body.ExceptionHandlers)
            {
                var clause = new Clause
                {
                    Handler = handler,
                    Try = At(byRange, handler.TryStart, handler.TryEnd, true),
                    Body = At(byRange, handler.HandlerStart, handler.HandlerEnd, false),
                };
                if (handler.HandlerType == CilExceptionHandlerType.Filter)
                    clause.Filter = At(byRange, handler.FilterStart, handler.HandlerStart, false);
                if (clause.Try == null || clause.Body == null ||
                        handler.HandlerType == CilExceptionHandlerType.Filter && clause.Filter == null)
                    return false;
                clause.Try.Protects.Add(clause);
                Clauses.Add(clause);
            }

            var ordered = byRange.OrderBy(r => r.Key.Item1).ThenByDescending(r => r.Key.Item2)
                .ThenBy(r => r.Key.Item3).Select(r => r.Value);
            var open = new Stack<Region>(new[] { Root });
            foreach (Region region in ordered)
            {
                while (open.Peek().End <= region.Start)
                {
                    open.Pop();
                }
                if (region.End > open.Peek().End) return false;
                region.Parent = open.Peek();
                open.Push(region);
                regions.Add(region);
            }
            return true;
        }

        private Region At(Dictionary<Tuple<int, int, bool>, Region> byRange, ICilLabel from, ICilLabel to, bool isTry)
        {
            int start = IndexOf(from), end = IndexOf(to);
            if (start < 0 || end <= start) return null;
            if (!byRange.TryGetValue(Tuple.Create(start, end, isTry), out Region region))
                byRange[Tuple.Create(start, end, isTry)] = region = new Region { Start = start, End = end };
            return region;
        }

        private bool ReadBlocks(List<Region> regions)
        {
            var code = body.Instructions;
            var starts = new SortedSet<int> { 0 };
            var targets = new Dictionary<int, int[]>();
            foreach (Region region in regions)
            {
                starts.Add(region.Start);
                starts.Add(region.End);
            }
            for (int i = 0; i < code.Count; i++)
            {
                int[] to = null;
                if (code[i].Operand is ICilLabel)
                    to = new int[] { IndexOf((ICilLabel)code[i].Operand) };
                else if (code[i].Operand is IList<ICilLabel>)
                    to = ((IList<ICilLabel>)code[i].Operand).Select(IndexOf).ToArray();
                if (to != null)
                {
                    if (to.Any(t => t < 0 || t >= code.Count)) return false;
                    targets[i] = to;
                    starts.UnionWith(to);
                }
                if (to != null || EndsMethod(code[i]))
                    starts.Add(i + 1);
            }
            starts.Remove(code.Count);

            var at = new Dictionary<int, Block>();
            foreach (int start in starts)
            {
                var block = new Block();
                Blocks.Add(block);
                at[start] = block;
            }
            var order = starts.ToArray();
            int inner = 0;
            for (int b = 0; b < order.Length; b++)
            {
                int start = order[b], end = b + 1 < order.Length ? order[b + 1] : code.Count;
                var block = Blocks[b];

                while (inner + 1 < regions.Count && regions[inner + 1].Start <= start)
                {
                    inner++;
                }
                var region = regions[inner];
                while (region.End <= start)
                {
                    region = region.Parent;
                }
                block.Region = region;
                for (var r = region; r != null && r.Start == start; r = r.Parent)
                {
                    if (r.Entry == null)
                        r.Entry = block;
                }

                for (int i = start; i < end; i++)
                {
                    block.Code.Add(code[i]);
                }
                var last = code[end - 1];
                if (targets.TryGetValue(end - 1, out int[] to))
                {
                    if (last.OpCode.Code == CilCode.Br)
                    {
                        block.Code.RemoveAt(block.Code.Count - 1);
                        block.Next = at[to[0]];
                        continue;
                    }
                    block.Targets = to.Select(t => at[t]).ToArray();
                    if (last.OpCode.Code == CilCode.Leave) continue;
                }
                else if (EndsMethod(last))
                    continue;
                if (end == code.Count) return false;
                block.Next = at[end];
            }
            return true;
        }

        private static bool EndsMethod(CilInstruction instruction)
        {
            switch (instruction.OpCode.Code)
            {
                case CilCode.Ret:
                case CilCode.Throw:
                case CilCode.Rethrow:
                case CilCode.Endfinally:
                case CilCode.Endfilter:
                case CilCode.Jmp:
                    return true;
                default:
                    return false;
            }
        }

        public static IEnumerable<Block> HandlersOf(Block block)
        {
            for (var region = block.Region; region != null; region = region.Parent)
            {
                foreach (Clause clause in region.Protects)
                {
                    yield return clause.Body.Entry;
                    if (clause.Filter != null)
                        yield return clause.Filter.Entry;
                }
            }
        }

        public bool RemoveUnreachable(out bool changed)
        {
            var live = new HashSet<Block>();
            var pending = new Stack<Block>(new[] { Root.Entry });
            while (pending.TryPop(out Block block))
            {
                if (!live.Add(block)) continue;
                foreach (Block next in block.Successors)
                {
                    pending.Push(next);
                }
                foreach (Block handler in HandlersOf(block))
                {
                    pending.Push(handler);
                }
            }
            changed = Blocks.RemoveAll(b => !live.Contains(b)) != 0;
            if (!changed) return true;
            foreach (Clause dead in Clauses.Where(c => !Blocks.Any(b => c.Try.Contains(b.Region))).ToList())
            {
                Clauses.Remove(dead);
                dead.Try.Protects.Remove(dead);
            }
            return Clauses.All(c => live.Contains(c.Try.Entry));
        }

        public void Write()
        {
            var order = new List<Block>();
            var ends = new Dictionary<Region, Block>();
            LayOut(Root, order, ends);

            foreach (Block block in order)
            {
                if (block.Code.Count == 0)
                    block.Code.Add(new CilInstruction(CilOpCodes.Nop));
            }

            var code = new List<CilInstruction>();
            var following = new Dictionary<Block, Block>();
            for (int i = 0; i < order.Count; i++)
            {
                var block = order[i];
                var after = i + 1 < order.Count ? order[i + 1] : null;
                following[block] = after;
                if (block.Targets.Length != 0)
                {
                    block.Last.Operand = block.Last.OpCode.Code == CilCode.Switch
                            ? block.Targets.Select(t => t.Code[0].CreateLabel()).ToList()
                            : block.Targets[0].Code[0].CreateLabel();
                }
                code.AddRange(block.Code);
                if (block.Next != null && block.Next != after)
                    code.Add(new CilInstruction(CilOpCodes.Br, block.Next.Code[0].CreateLabel()));
            }

            body.Instructions.Clear();
            body.Instructions.AddRange(code);
            body.Instructions.CalculateOffsets();

            body.ExceptionHandlers.Clear();
            foreach (Clause clause in Clauses)
            {
                var handler = clause.Handler;
                handler.TryStart = Start(clause.Try);
                handler.TryEnd = End(ends, following, clause.Try);
                handler.HandlerStart = Start(clause.Body);
                handler.HandlerEnd = End(ends, following, clause.Body);
                if (clause.Filter != null)
                    handler.FilterStart = Start(clause.Filter);
                body.ExceptionHandlers.Add(handler);
            }
        }

        private ICilLabel End(Dictionary<Region, Block> ends, Dictionary<Block, Block> following, Region region)
        {
            var after = following[ends[region]];
            return after != null
                    ? after.Code[0].CreateLabel() : body.Instructions.EndLabel;
        }

        private static ICilLabel Start(Region region)
        {
            return region.Entry.Code[0].CreateLabel();
        }

        private void LayOut(Region region, List<Block> order, Dictionary<Region, Block> ends)
        {
            var placed = new HashSet<object>();
            var pending = new Stack<Block>();
            var mine = Blocks.Where(b => region.Contains(b.Region)).ToList();

            Action<Block> place = block =>
            {
                while (block != null && region.Contains(block.Region))
                {
                    var child = ChildHolding(region, block);
                    if (child == null)
                    {
                        if (!placed.Add(block)) return;
                        order.Add(block);
                        for (int i = block.Targets.Length - 1; i >= 0; i--)
                        {
                            pending.Push(block.Targets[i]);
                        }
                        block = block.Next;
                        continue;
                    }
                    if (!placed.Add(child)) return;
                    LayOut(child, order, ends);
                    foreach (Clause clause in child.Protects)
                    {
                        if (clause.Filter != null && placed.Add(clause.Filter))
                            LayOut(clause.Filter, order, ends);
                        if (placed.Add(clause.Body))
                            LayOut(clause.Body, order, ends);
                    }
                    foreach (Block inside in mine)
                    {
                        if (child.Contains(inside.Region))
                        {
                            foreach (Block next in inside.Successors)
                            {
                                if (!child.Contains(next.Region))
                                    pending.Push(next);
                            }
                        }
                    }
                    return;
                }
            };

            place(region.Entry);
            while (pending.TryPop(out Block next))
            {
                place(next);
            }
            foreach (Block block in mine)
            {
                place(block);
            }
            ends[region] = order[order.Count - 1];
        }

        private static Region ChildHolding(Region region, Block block)
        {
            Region child = null;
            for (var r = block.Region; r != region; r = r.Parent)
            {
                child = r;
            }
            return child;
        }
    }
}
