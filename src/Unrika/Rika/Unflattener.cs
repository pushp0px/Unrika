using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Unrika.Il;

namespace Unrika.Rika
{
    // Follows the state value from block to block and sends each one straight to the case it selects.
    internal class Unflattener
    {
        private class State
        {
            public readonly Dictionary<CilLocalVariable, int> Locals = new Dictionary<CilLocalVariable, int>();
            public readonly List<int?> Stack = new List<int?>();

            public State Copy()
            {
                var copy = new State();
                foreach (KeyValuePair<CilLocalVariable, int> local in Locals)
                {
                    copy.Locals.Add(local.Key, local.Value);
                }
                copy.Stack.AddRange(Stack);
                return copy;
            }

            public bool Merge(State other)
            {
                var disputed = Locals.Where(l => !other.Locals.TryGetValue(l.Key, out int v) || v != l.Value)
                    .Select(l => l.Key).ToList();
                foreach (CilLocalVariable local in disputed)
                {
                    Locals.Remove(local);
                }
                bool changed = disputed.Count != 0;
                for (int i = 1; i <= Stack.Count; i++)
                {
                    int at = Stack.Count - i;
                    if (Stack[at] == null) continue;
                    if (i <= other.Stack.Count && other.Stack[other.Stack.Count - i] == Stack[at])
                        continue;
                    Stack[at] = null;
                    changed = true;
                }
                return changed;
            }

            public int? Pop()
            {
                if (Stack.Count == 0) return null;
                var top = Stack[Stack.Count - 1];
                Stack.RemoveAt(Stack.Count - 1);
                return top;
            }
        }

        private class Route
        {
            public readonly List<Block> Through = new List<Block>();
            public Block To;
            public State State;
        }

        private const int MaxHops = 16;

        private readonly BlockGraph graph;
        private readonly HashSet<CilLocalVariable> tracked;
        private readonly HashSet<CilLocalVariable> writtenInHandlers;
        private readonly Dictionary<Block, State> onEntry = new Dictionary<Block, State>();
        private readonly Queue<Block> pending = new Queue<Block>();

        private Unflattener(CilMethodBody body, BlockGraph graph)
        {
            this.graph = graph;
            tracked = body.LocalVariables.Where(v => v.VariableType.ElementType == ElementType.I4 ||
                v.VariableType.ElementType == ElementType.U4).ToHashSet();
            tracked.ExceptWith(graph.Blocks.SelectMany(b => b.Code).Where(i => i.OpCode.Code == CilCode.Ldloca)
                .Select(i => (CilLocalVariable)i.Operand));
            writtenInHandlers = graph.Blocks.Where(b => graph.Clauses.Any(c => c.Body.Contains(b.Region)))
                .SelectMany(b => b.Code).Where(i => i.OpCode.Code == CilCode.Stloc)
                .Select(i => (CilLocalVariable)i.Operand).ToHashSet();
        }

        public static bool Unflatten(CilMethodBody body, BlockGraph graph)
        {
            if (!graph.Blocks.Any(b => b.Last?.OpCode.Code == CilCode.Switch)) return false;
            var unflattener = new Unflattener(body, graph);
            unflattener.Solve();
            return unflattener.Apply();
        }

        private void Solve()
        {
            Enter(graph.Root.Entry, new State());
            while (pending.TryDequeue(out Block block))
            {
                foreach (Block handler in BlockGraph.HandlersOf(block))
                {
                    Enter(handler, new State());
                }
                var after = onEntry[block].Copy();
                int? taken = Walk(block, after);
                for (int i = 0; i <= block.Targets.Length; i++)
                {
                    if (taken != null && taken != i) continue;
                    var to = Edge(block, i);
                    if (to == null) continue;
                    var route = Follow(block, to, after);
                    if (route == null)
                        Enter(to, after);
                    else
                        Enter(route.To, route.State);
                }
            }
        }

        private void Enter(Block block, State state)
        {
            if (!onEntry.TryGetValue(block, out State known))
                onEntry[block] = state.Copy();
            else if (!known.Merge(state))
                return;
            pending.Enqueue(block);
        }

        private bool Apply()
        {
            bool changed = false;
            foreach (Block block in onEntry.Keys.ToList())
            {
                var after = onEntry[block].Copy();
                Walk(block, after);
                for (int i = 0; i <= block.Targets.Length; i++)
                {
                    var to = Edge(block, i);
                    var route = to == null ? null : Follow(block, to, after);
                    if (route == null) continue;

                    var copy = new Block { Region = to.Region, Next = route.To };
                    foreach (Block passed in route.Through)
                    {
                        copy.Code.AddRange(passed.Code.Where(c => c.OpCode.Code != CilCode.Switch)
                            .Select(c => new CilInstruction(c.OpCode, c.Operand)));
                    }
                    copy.Code.Add(new CilInstruction(CilOpCodes.Pop));
                    graph.Blocks.Add(copy);
                    if (i == block.Targets.Length)
                        block.Next = copy;
                    else
                        block.Targets[i] = copy;
                    changed = true;
                }
            }
            return changed;
        }

        private static Block Edge(Block block, int i)
        {
            return i == block.Targets.Length ? block.Next : block.Targets[i];
        }

        // The way from an edge through the dispatcher, or null if the case it leads to is not known.
        private Route Follow(Block from, Block to, State state)
        {
            var route = new Route { State = state.Copy() };
            var region = to.Region;
            if (to.IsRegionEntry && region != graph.Root && !region.Contains(from.Region)) return null;
            for (int hop = 0; hop < MaxHops && to != null && to.Region == region && OnlyComputes(to); hop++)
            {
                route.Through.Add(to);
                int? taken = Walk(to, route.State);
                if (to.Last?.OpCode.Code == CilCode.Switch)
                {
                    if (taken == null) return null;
                    route.To = Edge(to, taken.Value);
                    return route;
                }
                to = to.Next;
            }
            return null;
        }

        private static bool OnlyComputes(Block block)
        {
            foreach (CilInstruction instruction in block.Code)
            {
                switch (instruction.OpCode.Code)
                {
                    case CilCode.Nop:
                    case CilCode.Dup:
                    case CilCode.Pop:
                    case CilCode.Ldloc:
                    case CilCode.Stloc:
                    case CilCode.Switch:
                        continue;
                }
                if (!instruction.IsLdcI4() && !IsUnary(instruction.OpCode.Code) && !IsBinary(instruction.OpCode.Code))
                    return false;
            }
            return block.Targets.Length == 0 || block.Last.OpCode.Code == CilCode.Switch;
        }

        private static bool IsUnary(CilCode code)
        {
            return Arithmetic.Unary(code, 1) != null;
        }

        private static bool IsBinary(CilCode code)
        {
            return Arithmetic.Binary(code, 1, 1) != null;
        }

        private int? Walk(Block block, State state)
        {
            foreach (CilInstruction instruction in block.Code)
            {
                var code = instruction.OpCode.Code;
                var local = instruction.Operand as CilLocalVariable;
                if (instruction == block.Last && block.Targets.Length != 0)
                    return Leave(block, state);
                if (instruction.IsLdcI4())
                    state.Stack.Add(instruction.GetLdcI4Constant());
                else if (code == CilCode.Ldloc)
                    state.Stack.Add(state.Locals.TryGetValue(local, out int held) ? held : (int?)null);
                else if (code == CilCode.Stloc)
                {
                    var value = state.Pop();
                    if (value != null && tracked.Contains(local))
                        state.Locals[local] = value.Value;
                    else
                        state.Locals.Remove(local);
                }
                else if (code == CilCode.Dup)
                {
                    var value = state.Pop();
                    state.Stack.Add(value);
                    state.Stack.Add(value);
                }
                else if (IsUnary(code))
                {
                    var value = state.Pop();
                    state.Stack.Add(value == null ? null : Arithmetic.Unary(code, value.Value));
                }
                else if (IsBinary(code))
                {
                    var right = state.Pop();
                    var left = state.Pop();
                    state.Stack.Add(left == null || right == null ? null
                        : Arithmetic.Binary(code, left.Value, right.Value));
                }
                else
                    PassOver(instruction, state);
            }
            return null;
        }

        private int? Leave(Block block, State state)
        {
            var code = block.Last.OpCode.Code;
            if (code == CilCode.Leave)
            {
                state.Stack.Clear();
                foreach (CilLocalVariable local in writtenInHandlers)
                {
                    state.Locals.Remove(local);
                }
                return null;
            }
            var right = state.Pop();
            if (code == CilCode.Switch)
                return right == null ? null : (int?)System.Math.Min((uint)right.Value, (uint)block.Targets.Length);
            var left = code == CilCode.Brtrue || code == CilCode.Brfalse ? right : state.Pop();
            var taken = left == null || right == null ? null : Arithmetic.Taken(code, left.Value, right.Value);
            return taken == null ? null : (int?)(taken.Value ? 0 : 1);
        }

        private static void PassOver(CilInstruction instruction, State state)
        {
            StackEffect.Of(instruction, out int pushes, out int pops);
            if (pops < 0)
                state.Stack.Clear();
            for (int i = 0; i < pops; i++)
            {
                state.Pop();
            }
            for (int i = 0; i < pushes; i++)
            {
                state.Stack.Add(null);
            }
        }
    }
}
