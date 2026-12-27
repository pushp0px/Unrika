using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using Unrika.Il;

namespace Unrika.Rika
{
    // Removes the parts of the runtime that nothing refers to any more.
    internal static class Leftovers
    {
        public static void Remove(ModuleDefinition module, ISet<TypeDefinition> suspects)
        {
            var types = module.GetAllTypes().ToList();
            var uses = types.ToDictionary(t => t, TypeUses.Of);
            var others = types.Where(t => !suspects.Contains(t)).ToHashSet();
            TypeUses.AddAttributes(others, module);
            if (module.Assembly != null)
                TypeUses.AddAttributes(others, module.Assembly);
            var entry = module.ManagedEntryPointMethod?.DeclaringType;
            if (entry != null)
                others.Add(entry);
            var needed = Reach(uses, others, null);
            var removed = suspects.Where(t => !needed.Contains(t)).ToHashSet();
            foreach (TypeDefinition type in suspects.Where(needed.Contains))
            {
                Log.Verbose("{0} is still in use, so it stays; by {1}", type.FullName, string.Join(", ",
                        others.Where(o => uses.TryGetValue(o, out HashSet<TypeDefinition> u) &&
                        u.Contains(type)).Take(4).Select(o => o.FullName)));
            }

            int resources = RemoveResources(module, types, removed);
            foreach (TypeDefinition type in removed)
            {
                Log.Verbose("Removed {0} {1}", type.MetadataToken, type.FullName);
                if (type.DeclaringType != null)
                    type.DeclaringType.NestedTypes.Remove(type);
                else
                    module.TopLevelTypes.Remove(type);
            }
            if (removed.Count != 0)
                Log.Info("Removed {0} type(s) and {1} resource(s) the protection had added", removed.Count, resources);
        }

        public static HashSet<TypeDefinition> Suspects(ModuleDefinition module, ISet<TypeDefinition> protection,
                ISet<TypeDefinition> interpreter, ISet<TypeDefinition> program, ISet<TypeDefinition> usedByProgram)
        {
            var uses = module.GetAllTypes().ToDictionary(t => t, TypeUses.Of);

            var suspects = Reach(uses, protection.Concat(uses.Keys.Where(t => uses[t].Overlaps(interpreter))), program);

            var shapes = interpreter.Count == 0
                ? new Dictionary<TypeDefinition, HashSet<TypeDefinition>>()
                : uses.Keys.ToDictionary(t => t, TypeUses.OfShape);
            while (true)
            {
                var internals = suspects.Where(t => !usedByProgram.Contains(t)).ToHashSet();
                var more = shapes.Where(s => !suspects.Contains(s.Key) && !program.Contains(s.Key) &&
                    !usedByProgram.Contains(s.Key) && s.Value.Overlaps(internals)).Select(s => s.Key).ToList();
                if (more.Count == 0) break;
                suspects.UnionWith(Reach(uses, more, program));
            }
            suspects.RemoveWhere(t => t.IsModuleType);
            return suspects;
        }

        private static HashSet<TypeDefinition> Reach(Dictionary<TypeDefinition, HashSet<TypeDefinition>> uses,
                IEnumerable<TypeDefinition> from, ISet<TypeDefinition> stopAt)
        {
            var reached = new HashSet<TypeDefinition>();
            var pending = new Stack<TypeDefinition>(from);
            while (pending.TryPop(out TypeDefinition type))
            {
                if (type == null || stopAt?.Contains(type) == true || !uses.ContainsKey(type) || !reached.Add(type))
                    continue;
                foreach (TypeDefinition used in uses[type])
                {
                    pending.Push(used);
                }
                foreach (TypeDefinition nested in type.NestedTypes)
                {
                    pending.Push(nested);
                }
            }
            return reached;
        }

        private static int RemoveResources(ModuleDefinition module, List<TypeDefinition> types, HashSet<TypeDefinition> removed)
        {
            var used = Names(types.Where(t => !removed.Contains(t))).ToHashSet();
            var dropped = Names(removed).Where(n => !used.Contains(n)).ToHashSet();
            var gone = module.Resources.Where(r => (object)r.Name != null && dropped.Contains(r.Name)).ToList();
            foreach (ManifestResource resource in gone)
            {
                module.Resources.Remove(resource);
            }
            return gone.Count;
        }

        private static IEnumerable<string> Names(IEnumerable<TypeDefinition> from)
        {
            return from
            .SelectMany(t => t.Methods).Where(m => m.CilMethodBody != null)
            .SelectMany(m => m.CilMethodBody.Instructions).Select(i => i.Operand).OfType<string>();
        }
    }
}
