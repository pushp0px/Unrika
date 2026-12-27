using System;
using AsmResolver.DotNet;

namespace Unrika.Il
{
    internal static class Resolving
    {
        public static TypeDefinition ResolveTypeDef(this ITypeDescriptor type)
        {
            var definition = type as TypeDefinition;
            if (definition != null)
                return definition;
            var named = type?.ToTypeSignature(ContextOf(type))?.GetUnderlyingTypeDefOrRef();
            var here = named as TypeDefinition;
            if (here != null) return here;
            return Attempt(named, (t, c) => t.TryResolve(c, out TypeDefinition found) ? found : null);
        }

        public static MethodDefinition ResolveMethodDef(this IMethodDescriptor method)
        {
            if (method == null) return null;
            if (method is MethodDefinition)
                return (MethodDefinition)method;
            if (method is MethodSpecification)
                return ((MethodSpecification)method).Method.ResolveMethodDef();
            return Attempt(method, (m, c) => m.TryResolve(c, out MethodDefinition found) ? found : null);
        }

        public static FieldDefinition ResolveFieldDef(this IFieldDescriptor field)
        {
            if (field == null) return null;
            if (field is FieldDefinition)
                return (FieldDefinition)field;
            return Attempt(field, (f, c) => f.TryResolve(c, out FieldDefinition found) ? found : null);
        }

        private static RuntimeContext ContextOf(IModuleProvider member)
        {
            return member?.ContextModule?.RuntimeContext;
        }

        private static TFound Attempt<TMember, TFound>(TMember member, Func<TMember, RuntimeContext, TFound> resolve)
                where TMember : class, IModuleProvider where TFound : class
        {
            var context = ContextOf(member);
            if (context == null) return null;
            try
            {
                return resolve(member, context);
            }
            catch (Exception ex) when (!(ex is OutOfMemoryException))
            {
                return null;
            }
        }
    }
}
