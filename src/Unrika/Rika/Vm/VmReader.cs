using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Unrika.Emulation;

namespace Unrika.Rika.Vm
{
    internal class VmClause
    {
        public int Kind;
        public int TryStart, TryEnd;
        public int HandlerStart, FilterStart;
        public ITypeDefOrRef CatchType;
    }

    internal class VmLocal
    {
        public int Code;
        public TypeSignature Type;
    }

    internal class VmMethod
    {
        public string Key;
        public MethodDefinition Method;
        public readonly List<EmulatedInstance> Handlers = new List<EmulatedInstance>();
        public readonly List<VmLocal> Locals = new List<VmLocal>();
        public readonly List<VmClause> Clauses = new List<VmClause>();
    }

    // Reads one method; each opcode reads its own operands, so that part is left to its own code, interpreted.
    internal class VmReader
    {
        private readonly ModuleDefinition module;
        private readonly VmRuntime runtime;
        private readonly CilEmulator emulator;
        private readonly Dictionary<int, TypeSignature> typeCodes = new Dictionary<int, TypeSignature>();

        public CilEmulator Emulator
        {
            get { return emulator; }
        }

        public VmReader(ModuleDefinition module, VmRuntime runtime)
        {
            this.module = module;
            this.runtime = runtime;
            emulator = new CilEmulator(module);
            emulator.Stubs[runtime.ResolveType] = null;
            emulator.Watch = runtime.ResolveType;
            emulator.Skip.UnionWith(runtime.Value.Methods);
        }

        public VmMethod Read(string key)
        {
            int position = BitConverter.ToInt32(Convert.FromBase64String(key), 0);
            var header = Open(runtime.Code.Skip(position).ToArray());
            var method = new VmMethod { Key = key, Method = Lookup(Int(header)) as MethodDefinition };
            var code = Open(Bytes(header));
            var locals = Open(Bytes(header));
            var clauses = Open(Bytes(header));

            if (Length(locals) != 0)
            {
                int count = Int(locals);
                for (int i = 0; i < count; i++)
                {
                    method.Locals.Add(ReadLocal(locals));
                }
            }
            if (Length(clauses) != 0)
            {
                int count = Int(clauses);
                for (int i = 0; i < count; i++)
                {
                    method.Clauses.Add(ReadClause(clauses, method.Locals));
                }
            }

            int handlers = Int(code);
            for (int i = 0; i < handlers; i++)
            {
                int id = Int(code);
                code.Fields[runtime.ReaderKey] = VmCipher.Hash(Convert.ToBase64String(BitConverter.GetBytes(id)));
                if (!runtime.Opcodes.TryGetValue(id, out TypeDefinition type))
                    throw new BadImageFormatException("unknown opcode " + id);
                var handler = Create(type);
                emulator.Invoke(Override(type, runtime.Read), new object[] { handler, code });
                method.Handlers.Add(handler);
            }
            return method;
        }

        public static MethodDefinition Override(TypeDefinition type, MethodDefinition declared)
        {
            return type.Methods.First(m => m.Name == declared.Name && m.IsVirtual);
        }

        private VmLocal ReadLocal(EmulatedInstance reader)
        {
            var before = Position(reader);
            int code = Int(reader);
            var local = new VmLocal { Code = code, Type = TypeOf(code) };
            if (local.Type != null) return local;

            // Only the original code knows whether more follows this code.
            SetPosition(reader, before);
            emulator.Watched.Clear();
            try
            {
                emulator.Invoke(runtime.ReadLocal, new object[] { Create(runtime.Host, false), reader });
            }
            catch (EmulatorException ex)
            {
                Log.Verbose("The initial value of a virtual local was skipped: {0}", ex.Message);
            }
            if (emulator.Watched.Count != 0)
                local.Type = (Lookup((int)emulator.Watched[0][1]) as ITypeDefOrRef)?.ToTypeSignature(module.RuntimeContext);
            return local;
        }

        private TypeSignature TypeOf(int code)
        {
            if (typeCodes.TryGetValue(code, out TypeSignature known)) return known;
            try
            {
                var type = (emulator.Invoke(runtime.TypeOfCode, new object[] { code }) as EmulatedOpaque)?.Payload;
                known = (type as ITypeDescriptor)?.ToTypeSignature(module.RuntimeContext) ?? BuiltIn(type as string);
            }
            catch (EmulatorException)
            {
            }
            typeCodes[code] = known;
            return known;
        }

        private TypeSignature BuiltIn(string name)
        {
            const string prefix = "System.";
            return name != null && name.StartsWith(prefix)
                ? module.CorLibTypeFactory.FromName("System", name.Substring(prefix.Length)) : null;
        }

        private VmClause ReadClause(EmulatedInstance reader, List<VmLocal> locals)
        {
            var clause = new VmClause { Kind = Int(reader), TryStart = Int(reader) };
            int type = Int(reader);
            clause.HandlerStart = Int(reader);
            clause.FilterStart = Int(reader);
            clause.TryEnd = Int(reader);
            if (clause.Kind == 0 && type >= 0 && type < locals.Count)
                clause.CatchType = locals[type].Type?.GetUnderlyingTypeDefOrRef();
            return clause;
        }

        private EmulatedInstance Open(byte[] data)
        {
            var reader = new EmulatedInstance(runtime.Reader);
            emulator.Invoke(Constructor(runtime.Reader), new object[] { reader, data });
            return reader;
        }

        public EmulatedInstance Create(TypeDefinition type, bool construct = true)
        {
            var instance = new EmulatedInstance(type);
            if (construct)
                emulator.Invoke(Constructor(type), new object[] { instance });
            return instance;
        }

        private static MethodDefinition Constructor(TypeDefinition type)
        {
            return type.Methods.First(m => m.IsConstructor && !m.IsStatic);
        }

        private int Int(EmulatedInstance reader)
        {
            return (int)emulator.Invoke(runtime.ReadInt, new object[] { reader });
        }

        private byte[] Bytes(EmulatedInstance reader)
        {
            return (byte[])emulator.Invoke(runtime.ReadBytes, new object[] { reader });
        }

        private FieldDefinition PositionField
        {
            get { return runtime.Reader.Fields.First(f => f.Signature.FieldType.ElementType == ElementType.I4); }
        }

        private object Position(EmulatedInstance reader)
        {
            return reader.Fields[PositionField];
        }

        private void SetPosition(EmulatedInstance reader, object position)
        {
            reader.Fields[PositionField] = position;
        }

        private static int Length(EmulatedInstance reader)
        {
            return reader.Fields.Values.OfType<byte[]>().First().Length;
        }

        public IMetadataMember Lookup(int token)
        {
            return module.TryLookupMember(new MetadataToken((uint)token), out IMetadataMember member) ? member : null;
        }
    }
}
