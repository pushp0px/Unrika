using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Unrika.Il;

namespace Unrika.Rika
{
    // The original names are gone, so this only makes the obfuscated ones readable.
    internal class Renamer
    {
        private readonly ModuleDefinition module;
        private readonly Dictionary<string, int> counters = new Dictionary<string, int>();
        private readonly Dictionary<string, string> virtuals = new Dictionary<string, string>();
        private readonly Dictionary<string, string> typeNames = new Dictionary<string, string>();
        private int renamed;

        private Renamer(ModuleDefinition module)
        {
            this.module = module;
        }

        public static void Rename(ModuleDefinition module)
        {
            new Renamer(module).Run();
        }

        private void Run()
        {
            var references = References().Select(r => new { Reference = r, Definition = DefinitionOf(r) })
                .Where(r => r.Definition != null).ToList();

            var types = module.GetAllTypes().Where(t => !t.IsModuleType).ToList();

            bool namesTypesElsewhere = module.Resources.Any(r => r.Name?.Value.EndsWith(".g.resources") == true);
            if (namesTypesElsewhere)
            {
                Log.Info("The file has compiled XAML, which names types, so types keep their names");
            }
            else
            {
                foreach (TypeDefinition type in types)
                {
                    RenameType(type);
                }
            }
            foreach (TypeDefinition type in types)
            {
                RenameMembers(type);
            }
            foreach (var pair in references)
            {
                pair.Reference.Name = pair.Definition.Name;
            }
            foreach (ManifestResource resource in module.Resources)
            {
                RenameResource(resource);
            }
            RenameInStrings();
            if (renamed != 0)
                Log.Info("Renamed {0} type(s) and member(s)", renamed);
        }

        private IEnumerable<MemberReference> References()
        {
            return module.EnumerateTableMembers<MemberReference>(TableIndex.MemberRef)
            .Concat(module.GetAllTypes().SelectMany(t => t.MethodImplementations)
                .SelectMany(o => new object[] { o.Declaration, o.Body }).OfType<MemberReference>())
            .Concat(Code().Select(i => i.Operand is MethodSpecification ? ((MethodSpecification)i.Operand).Method : i.Operand)
                .OfType<MemberReference>()).Distinct();
        }

        private IEnumerable<AsmResolver.PE.DotNet.Cil.CilInstruction> Code()
        {
            return module.GetAllTypes().SelectMany(t => t.Methods)
            .Where(m => m.CilMethodBody != null).SelectMany(m => m.CilMethodBody.Instructions);
        }

        private IMemberDefinition DefinitionOf(MemberReference reference)
        {
            if (!(reference.DeclaringType?.ToTypeSignature(module.RuntimeContext).GetUnderlyingTypeDefOrRef() is TypeDefinition))
                return null;
            return reference.IsMethod ? ((IMethodDescriptor)reference).ResolveMethodDef()
                : ((IFieldDescriptor)reference).ResolveFieldDef();
        }

        private string Next(string kind)
        {
            int n = counters.GetValueOrDefault(kind);
            counters[kind] = n + 1;
            renamed++;
            return kind + n;
        }

        private void RenameType(TypeDefinition type)
        {
            string before = type.FullName;
            string name = type.Name;
            int arity = name.IndexOf('`');
            string suffix = arity < 0 ? "" : name.Substring(arity);
            bool obfuscated = IsObfuscated(arity < 0 ? name : name.Substring(0, arity));

            if (type.Namespace?.Value.Split('.').Any(IsObfuscated) == true)
                type.Namespace = null;
            if (obfuscated)
                type.Name = Next(KindOf(type)) + suffix;
            if (type.FullName != before)
                typeNames[before] = type.FullName;
            RenameGenericParameters(type.GenericParameters);
        }

        private static string KindOf(TypeDefinition type)
        {
            if (type.IsInterface)
                return "Interface";
            if (type.IsEnum) return "Enum";
            if (type.IsDelegate)
                return "Delegate";
            if (type.IsValueType)
                return "Struct";
            string name = type.BaseType?.Name?.Value;
            if (name == null)
                return "Class";
            if (name.EndsWith("Attribute"))
                return "Attribute";
            if (name.EndsWith("Exception"))
                return "Exception";
            return name == "Form" || name == "UserControl" ? name : "Class";
        }

        private void RenameMembers(TypeDefinition type)
        {
            foreach (FieldDefinition field in type.Fields)
            {
                if (IsObfuscated(field.Name))
                    field.Name = Next(field.IsLiteral ? "const_" : "field_");
            }

            var accessors = new HashSet<MethodDefinition>();
            foreach (PropertyDefinition property in type.Properties)
            {
                if (IsObfuscated(property.Name))
                    property.Name = NameOf(property.Semantics.Select(s => s.Method), property.Name, "Property_");
                foreach (MethodSemantics semantic in property.Semantics)
                {
                    RenameAccessor(semantic, property.Name, accessors);
                }
            }
            foreach (EventDefinition ev in type.Events)
            {
                if (IsObfuscated(ev.Name))
                    ev.Name = NameOf(ev.Semantics.Select(s => s.Method), ev.Name, "Event_");
                foreach (MethodSemantics semantic in ev.Semantics)
                {
                    RenameAccessor(semantic, ev.Name, accessors);
                }
            }

            foreach (MethodDefinition method in type.Methods)
            {
                RenameGenericParameters(method.GenericParameters);
                foreach (ParameterDefinition parameter in method.ParameterDefinitions)
                {
                    if (parameter.Sequence > 0 && (string.IsNullOrWhiteSpace(parameter.Name) || IsObfuscated(parameter.Name)))
                        parameter.Name = "a" + parameter.Sequence;
                }
                if (accessors.Contains(method) || method.IsConstructor || method.IsRuntimeSpecialName ||
                        !IsObfuscated(method.Name))
                    continue;

                var import = method.ImplementationMap;
                if (import != null && string.IsNullOrEmpty(import.Name))
                    import.Name = method.Name;
                method.Name = method == module.ManagedEntryPointMethod ? "Main"
                    : method.IsVirtual ? Virtual(method.Name, "vmethod_")
                    : Next(method.ImplementationMap != null ? "pinvoke_" : method.IsStatic ? "smethod_" : "method_");
            }
        }

        private string Virtual(string name, string kind)
        {
            if (!virtuals.TryGetValue(name, out string to))
                virtuals[name] = to = Next(kind);
            return to;
        }

        private string NameOf(IEnumerable<MethodDefinition> methods, string name, string kind)
        {
            return methods.Any(m => m.IsVirtual) ? Virtual(name, kind) : Next(kind);
        }

        private static void RenameAccessor(MethodSemantics semantic, string owner, HashSet<MethodDefinition> accessors)
        {
            string prefix;
            switch (semantic.Attributes)
            {
                case MethodSemanticsAttributes.Getter:
                    prefix = "get_";
                    break;
                case MethodSemanticsAttributes.Setter:
                    prefix = "set_";
                    break;
                case MethodSemanticsAttributes.AddOn:
                    prefix = "add_";
                    break;
                case MethodSemanticsAttributes.RemoveOn:
                    prefix = "remove_";
                    break;
                default:
                    prefix = null;
                    break;
            }
            var method = semantic.Method;
            if (prefix == null || !IsObfuscated(method.Name) &&
                    !IsObfuscated(method.Name.Value.Substring(method.Name.Value.IndexOf('_') + 1)))
                return;

            method.Name = prefix + owner;
            accessors.Add(method);
        }

        private static void RenameGenericParameters(IList<GenericParameter> parameters)
        {
            for (int i = 0; i < parameters.Count; i++)
            {
                if (string.IsNullOrWhiteSpace(parameters[i].Name) || IsObfuscated(parameters[i].Name))
                    parameters[i].Name = parameters.Count == 1 ? "T" : "T" + i;
            }
        }

        private void RenameResource(ManifestResource resource)
        {
            const string extension = ".resources";
            var name = resource.Name?.Value;
            if (name != null && name.EndsWith(extension) &&
                    typeNames.TryGetValue(name.Substring(0, name.Length - extension.Length), out string to))
                resource.Name = to + extension;
        }

        private void RenameInStrings()
        {
            foreach (var instruction in Code())
            {
                var text = instruction.Operand as string;
                if (text != null && typeNames.TryGetValue(text, out string to) && IsObfuscated(text))
                    instruction.Operand = to;
            }
        }

        // Rika names things with symbols only, or with three letters of base64 and its padding.
        private static bool IsObfuscated(string name)
        {
            if (string.IsNullOrWhiteSpace(name)) return true;
            return name.EndsWith("=") || IsSymbols(name);
        }

        public static bool IsSymbols(string name)
        {
            return !name.Any(char.IsLetterOrDigit) && name.Any(c => c != '_');
        }
    }
}
