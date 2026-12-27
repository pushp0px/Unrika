using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using AsmResolver.PE.File;

namespace Unrika.Rika.Vm
{
    // Finds the parts of the virtual machine by their shape: every name is random.
    internal class VmRuntime
    {
        private const int FewestHandlers = 50;

        public TypeDefinition Handler { get; private set; }
        public MethodDefinition Read { get; private set; }
        public MethodDefinition Execute { get; private set; }

        public TypeDefinition Reader { get; private set; }
        public MethodDefinition ReadInt { get; private set; }
        public MethodDefinition ReadBytes { get; private set; }
        public FieldDefinition ReaderKey { get; private set; }

        public TypeDefinition Host { get; private set; }
        public TypeDefinition Context { get; private set; }
        public TypeDefinition Resolver { get; private set; }
        public TypeDefinition Stack { get; private set; }
        public TypeDefinition Value { get; private set; }
        public MethodDefinition ReadLocal { get; private set; }
        public MethodDefinition ResolveType { get; private set; }
        public MethodDefinition TypeOfCode { get; private set; }

        public MethodDefinition Entry { get; private set; }
        public Dictionary<int, TypeDefinition> Opcodes { get; } = new Dictionary<int, TypeDefinition>();
        public byte[] Code { get; private set; }

        public static VmRuntime Find(ModuleDefinition module, PEFile file)
        {
            var bases = module.GetAllTypes().Where(t => t.BaseType is TypeDefinition).GroupBy(t => (TypeDefinition)t.BaseType)
                .Where(g => g.Key.IsAbstract && g.Count() >= FewestHandlers).OrderByDescending(g => g.Count()).FirstOrDefault();
            if (bases == null) return null;
            var runtime = new VmRuntime { Handler = bases.Key };
            return runtime.FindReader() && runtime.FindHost(module) && runtime.FindOpcodes(module) && runtime.Decrypt(file)
                ? runtime : null;
        }

        private bool FindReader()
        {
            foreach (MethodDefinition method in Handler.Methods.Where(m => m.IsAbstract && m.Signature.ParameterTypes.Count == 1))
            {
                var type = ParameterType(method, 0);
                if (type == null) continue;
                if (type.Fields.Any(f => f.Signature.FieldType.FullName == "System.Byte[]"))
                {
                    Read = method;
                    Reader = type;
                }
                else
                {
                    Execute = method;
                    Context = type;
                }
            }
            if (Reader == null || Context == null) return false;

            ReadInt = Reader.Methods.FirstOrDefault(m => Returns(m, "System.Int32", 0) && Has(m, CilCode.Xor));
            ReadBytes = Reader.Methods.FirstOrDefault(m => Returns(m, "System.Byte[]", 0));
            ReaderKey = Reader.Fields.FirstOrDefault(f => f.Signature.FieldType.ElementType == ElementType.String);
            return ReadInt != null && ReadBytes != null && ReaderKey != null;
        }

        private bool FindHost(ModuleDefinition module)
        {
            Host = module.GetAllTypes().FirstOrDefault(t => t.Methods.Any(m =>
                m.Signature.ReturnType is GenericInstanceTypeSignature && Takes(m, Reader) &&
                ((GenericInstanceTypeSignature)m.Signature.ReturnType).TypeArguments[0].GetUnderlyingTypeDefOrRef() == Handler));
            Resolver = module.GetAllTypes().FirstOrDefault(t => Calls(t, "System.Reflection.Module", "ResolveField") &&
                Calls(t, "System.Reflection.Module", "ResolveMethod"));
            if (Host == null || Resolver == null) return false;
            ResolveType = Resolver.Methods.FirstOrDefault(m => Returns(m, "System.Type", 1));

            Stack = Context.Methods.Where(m => m.Signature.ParameterTypes.Count == 0).Select(ReturnType)
                .FirstOrDefault(t => t != null && t.Methods.Any(m => m.Name == "get_Count"));
            if (Stack == null) return false;
            Value = Stack.Methods.Where(m => m.Signature.ParameterTypes.Count == 0).Select(ReturnType)
                .FirstOrDefault(t => t != null && t != Stack);
            TypeOfCode = Stack.Methods.FirstOrDefault(m => m.IsStatic && Returns(m, "System.Type", 1) &&
                m.Signature.ParameterTypes[0].ElementType == ElementType.I4);
            if (Value == null || TypeOfCode == null || ResolveType == null) return false;
            ReadLocal = Host.Methods.FirstOrDefault(m => Takes(m, Reader) && ReturnType(m) == Value);

            Entry = module.GetAllTypes().SelectMany(t => t.Methods).FirstOrDefault(m => m.IsStatic &&
                m.Signature.ParameterTypes.Count == 2 && Returns(m, "System.Object", 2) &&
                m.Signature.ParameterTypes[0].FullName == "System.String" &&
                m.Signature.ParameterTypes[1].FullName == "System.Object[]" && m.CilMethodBody != null &&
                m.CilMethodBody.Instructions.Any(i => (i.Operand as MethodDefinition)?.DeclaringType == Host));
            return ReadLocal != null && Entry != null;
        }

        private bool FindOpcodes(ModuleDefinition module)
        {
            foreach (MethodDefinition method in module.GetAllTypes().SelectMany(t => t.Methods))
            {
                if (method.Name != ".cctor" || method.CilMethodBody == null) continue;
                var code = method.CilMethodBody.Instructions;
                for (int i = 1; i < code.Count; i++)
                {
                    var type = code[i].OpCode.Code == CilCode.Ldtoken ? code[i].Operand as TypeDefinition : null;
                    if (type != null && type.BaseType == Handler && code[i - 1].IsLdcI4())
                        Opcodes[code[i - 1].GetLdcI4Constant()] = type;
                }
            }
            return Opcodes.Count != 0;
        }

        private bool Decrypt(PEFile file)
        {
            foreach (MethodDefinition method in Host.Methods.Where(m => m.CilMethodBody != null))
            {
                var texts = method.CilMethodBody.Instructions.Select(i => i.Operand).OfType<string>().ToList();
                var section = file.Sections.FirstOrDefault(s => texts.Contains(s.Name));
                string key = texts.FirstOrDefault(t => Guid.TryParse(t, out Guid ignored));
                if (section == null || key == null) continue;
                Code = VmCipher.Decrypt(section.WriteIntoArray(), key);
                KeepOwnKeys(method);
                return true;
            }
            return false;
        }

        public List<string> OwnMethods { get; } = new List<string>();

        // The runtime virtualizes a few of its own constructors and looks their keys up by index.
        private void KeepOwnKeys(MethodDefinition method)
        {
            var code = method.CilMethodBody.Instructions;
            for (int i = 2; i < code.Count; i++)
            {
                if (code[i].OpCode.Code != CilCode.Stelem_Ref || !(code[i - 1].Operand is string) || !code[i - 2].IsLdcI4())
                    continue;
                int index = code[i - 2].GetLdcI4Constant();
                while (OwnMethods.Count <= index)
                {
                    OwnMethods.Add(null);
                }
                OwnMethods[index] = (string)code[i - 1].Operand;
            }
        }

        public static TypeDefinition ParameterType(MethodDefinition method, int index)
        {
            return method.Signature.ParameterTypes[index].GetUnderlyingTypeDefOrRef() as TypeDefinition;
        }

        public static TypeDefinition ReturnType(MethodDefinition method)
        {
            var type = method.Signature.ReturnType as TypeDefOrRefSignature;
            return type?.Type as TypeDefinition;
        }

        private static bool Takes(MethodDefinition method, TypeDefinition type)
        {
            return method.Signature.ParameterTypes.Count == 1 && ParameterType(method, 0) == type;
        }

        private static bool Returns(MethodDefinition method, string type, int parameters)
        {
            return method.Signature.ReturnType.FullName == type && method.Signature.ParameterTypes.Count == parameters;
        }

        private static bool Has(MethodDefinition method, CilCode code)
        {
            return method.CilMethodBody != null && method.CilMethodBody.Instructions.Any(i => i.OpCode.Code == code);
        }

        private static bool Calls(TypeDefinition type, string owner, string name)
        {
            return type.Methods.Where(m => m.CilMethodBody != null).SelectMany(m => m.CilMethodBody.Instructions)
                .Select(i => i.Operand).OfType<IMethodDescriptor>()
                .Any(m => m.Name == name && m.DeclaringType?.FullName == owner);
        }
    }
}
