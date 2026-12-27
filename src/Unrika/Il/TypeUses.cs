using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;

namespace Unrika.Il
{
    internal static class TypeUses
    {
        public static HashSet<TypeDefinition> Of(TypeDefinition type)
        {
            var uses = new HashSet<TypeDefinition>();
            Add(uses, type.DeclaringType);
            Add(uses, type.BaseType);
            AddAttributes(uses, type);
            AddConstraints(uses, type.GenericParameters);
            foreach (InterfaceImplementation implementation in type.Interfaces)
            {
                Add(uses, implementation.Interface);
            }
            foreach (MethodImplementation overriding in type.MethodImplementations)
            {
                Add(uses, overriding.Declaration);
                Add(uses, overriding.Body);
            }
            foreach (FieldDefinition field in type.Fields)
            {
                Add(uses, field.Signature?.FieldType);
                AddAttributes(uses, field);
            }
            foreach (PropertyDefinition property in type.Properties)
            {
                AddAttributes(uses, property);
            }
            foreach (EventDefinition ev in type.Events)
            {
                AddAttributes(uses, ev);
            }
            foreach (MethodDefinition method in type.Methods)
            {
                AddMethod(uses, method);
            }
            return uses;
        }

        public static HashSet<TypeDefinition> OfShape(TypeDefinition type)
        {
            var uses = new HashSet<TypeDefinition>();
            foreach (FieldDefinition field in type.Fields)
            {
                Add(uses, field.Signature?.FieldType);
            }
            foreach (MethodDefinition method in type.Methods)
            {
                AddSignature(uses, method.Signature);
            }
            uses.Remove(type);
            return uses;
        }

        public static void AddAttributes(HashSet<TypeDefinition> uses, IHasCustomAttribute owner)
        {
            foreach (CustomAttribute attribute in owner.CustomAttributes)
            {
                Add(uses, attribute.Constructor);
                var signature = attribute.Signature;
                if (signature != null)
                {
                    foreach (CustomAttributeArgument argument in signature.FixedArguments.Concat(
                            signature.NamedArguments.Select(n => n.Argument)))
                    {
                        Add(uses, argument.ArgumentType);
                        foreach (object element in argument.Elements)
                        {
                            var named = element as TypeSignature;
                            if (named != null)
                                Add(uses, named);
                        }
                    }
                }
            }
        }

        private static void AddConstraints(HashSet<TypeDefinition> uses, IEnumerable<GenericParameter> parameters)
        {
            foreach (GenericParameter parameter in parameters)
            {
                foreach (GenericParameterConstraint constraint in parameter.Constraints)
                {
                    Add(uses, constraint.Constraint);
                }
            }
        }

        private static void AddMethod(HashSet<TypeDefinition> uses, MethodDefinition method)
        {
            AddSignature(uses, method.Signature);
            AddAttributes(uses, method);
            AddConstraints(uses, method.GenericParameters);
            foreach (ParameterDefinition parameter in method.ParameterDefinitions)
            {
                AddAttributes(uses, parameter);
            }
            var body = method.CilMethodBody;
            if (body == null) return;
            foreach (var local in body.LocalVariables)
            {
                Add(uses, local.VariableType);
            }
            foreach (var handler in body.ExceptionHandlers)
            {
                Add(uses, handler.ExceptionType);
            }
            foreach (var instruction in body.Instructions)
            {
                Add(uses, instruction.Operand);
            }
        }

        private static void Add(HashSet<TypeDefinition> uses, object used)
        {
            if (used is TypeDefinition)
                uses.Add((TypeDefinition)used);
            else if (used is TypeSpecification)
                Add(uses, ((TypeSpecification)used).Signature);
            else if (used is TypeDefOrRefSignature)
                Add(uses, ((TypeDefOrRefSignature)used).Type);
            else if (used is GenericInstanceTypeSignature)
            {
                var instance = (GenericInstanceTypeSignature)used;
                Add(uses, instance.GenericType);
                foreach (TypeSignature argument in instance.TypeArguments)
                {
                    Add(uses, argument);
                }
            }
            else if (used is CustomModifierTypeSignature)
            {
                var modified = (CustomModifierTypeSignature)used;
                Add(uses, modified.ModifierType);
                Add(uses, modified.BaseType);
            }
            else if (used is TypeSpecificationSignature)
                Add(uses, ((TypeSpecificationSignature)used).BaseType);
            else if (used is FunctionPointerTypeSignature)
                AddSignature(uses, ((FunctionPointerTypeSignature)used).Signature);
            else if (used is MethodSpecification)
            {
                var instance = (MethodSpecification)used;
                Add(uses, instance.Method);
                if (instance.Signature != null)
                {
                    foreach (TypeSignature argument in instance.Signature.TypeArguments)
                    {
                        Add(uses, argument);
                    }
                }
            }
            else if (used is StandAloneSignature)
                AddSignature(uses, ((StandAloneSignature)used).Signature as MethodSignature);
            else if (used is MethodDefinition)
                Add(uses, ((MethodDefinition)used).DeclaringType);
            else if (used is FieldDefinition)
                Add(uses, ((FieldDefinition)used).DeclaringType);
            else if (used is MemberReference)
            {
                var reference = (MemberReference)used;
                Add(uses, reference.DeclaringType);
                var called = reference.Signature as MethodSignature;
                if (called != null)
                    AddSignature(uses, called);
                else if (reference.Signature is FieldSignature)
                    Add(uses, ((FieldSignature)reference.Signature).FieldType);
            }
        }

        private static void AddSignature(HashSet<TypeDefinition> uses, MethodSignature signature)
        {
            if (signature == null) return;
            Add(uses, signature.ReturnType);
            foreach (TypeSignature parameter in signature.ParameterTypes.Concat(signature.SentinelParameterTypes))
            {
                Add(uses, parameter);
            }
        }
    }
}
