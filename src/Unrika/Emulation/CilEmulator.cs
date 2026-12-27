using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Unrika.Il;

namespace Unrika.Emulation
{
    internal class EmulatorStopException : Exception
    {
        public EmulatorStopException() : base("stopped at the requested method") { }
    }

    internal class EmulatorException : Exception
    {
        public EmulatorException(string message) : base(message) { }
    }

    internal class EmulatedInstance
    {
        public readonly TypeDefinition Type;
        public TypeSignature Instantiation;
        public readonly Dictionary<FieldDefinition, object> Fields = new Dictionary<FieldDefinition, object>();
        public EmulatedInstance(TypeDefinition type)
        {
            Type = type;
        }

        public override string ToString()
        {
            return "instance of " + Type?.Name;
        }
    }

    internal class EmulatedPointer
    {
        public readonly byte[] Data;
        public readonly int Offset;

        public EmulatedPointer(byte[] data, int offset)
        {
            Data = data;
            Offset = offset;
        }

        public EmulatedPointer Moved(long by)
        {
            return new EmulatedPointer(Data, checked((int)(Offset + by)));
        }

        public long Read(int width)
        {
            if (Data == null || Offset < 0 || Offset + width > Data.Length)
                throw new EmulatorException("a pointer read falls outside its block");
            long value = 0;
            for (int i = width - 1; i >= 0; i--)
            {
                value = (value << 8) | Data[Offset + i];
            }
            return value;
        }

        public void Write(int width, long value)
        {
            if (Data == null || Offset < 0 || Offset + width > Data.Length)
                throw new EmulatorException("a pointer write falls outside its block");
            for (int i = 0; i < width; i++)
            {
                Data[Offset + i] = (byte)(value >> (8 * i));
            }
        }

        public override string ToString()
        {
            return "pointer:+" + Offset;
        }
    }

    internal class EmulatedRef
    {
        public Func<object> Get;
        public Action<object> Set;

        public byte[] Block;
        public int Index;
    }

    internal class EmulatedBox
    {
        public object Value;
        public readonly ITypeDefOrRef Type;
        public EmulatedBox(object value, ITypeDefOrRef type)
        {
            Value = value;
            Type = type;
        }
    }
    internal class EmulatedTypedReference
    {
        public readonly object Address;
        public readonly ITypeDefOrRef Type;
        public EmulatedTypedReference(object address, ITypeDefOrRef type)
        {
            Address = address;
            Type = type;
        }
    }

    internal class EmulatedOpaque
    {
        public readonly string Kind;
        public object Payload;
        public EmulatedOpaque(string kind, object payload = null)
        {
            Kind = kind;
            Payload = payload;
        }
        public override string ToString()
        {
            return "opaque:" + Kind;
        }
    }

    internal class EmulatedFtn
    {
        public readonly IMethodDescriptor Method;
        public EmulatedFtn(IMethodDescriptor method)
        {
            Method = method;
        }

        public override string ToString()
        {
            return "ftn:" + Method?.Name;
        }
    }

    internal class EmulatedDelegate
    {
        public readonly object Target;
        public readonly IMethodDescriptor Method;
        public EmulatedDelegate(object target, IMethodDescriptor method)
        {
            Target = target;
            Method = method;
        }
        public override string ToString()
        {
            return "delegate:" + Method?.Name;
        }
    }

    internal class CilEmulator
    {
        private readonly ModuleDefinition module;
        private readonly Dictionary<FieldDefinition, object> staticFields = new Dictionary<FieldDefinition, object>();

        private readonly EmulatedOpaque thisAssembly = new EmulatedOpaque("Assembly");

        private readonly Dictionary<string, byte[]> resources = new Dictionary<string, byte[]>();

        public MethodDefinition PretendCaller { get; set; }

        public MethodDefinition StopAt { get; set; }

        public object[] StopArgs { get; private set; }

        public MethodDefinition Watch;

        public readonly List<object[]> Watched = new List<object[]>();

        public readonly HashSet<MethodDefinition> Skip = new HashSet<MethodDefinition>();

        public readonly Dictionary<MethodDefinition, object> Stubs =
            new Dictionary<MethodDefinition, object>();

        public byte[] Image { get; set; }

        public int AllocCursor;

        private readonly Dictionary<object, int> pinned = new Dictionary<object, int>();

        private object PtrIfNumber(object v)
        {
            return Image != null && (v is int || v is uint || v is long || v is ulong)
                ? new EmulatedPointer(Image, unchecked((int)ToLong(v))) : v;
        }

        private int steps;
        private int depth;
        private const int MaxSteps = 200000000;
        private const int MaxDepth = 64;

        public CilEmulator(ModuleDefinition module)
        {
            this.module = module;
            foreach (ManifestResource resource in module.Resources)
            {
                if (resource.IsEmbedded)
                    resources[resource.Name ?? ""] = resource.GetData();
            }
        }

        public object LoadStatic(FieldDefinition field)
        {
            EnsureInitialized(field.DeclaringType);
            return StaticField(field);
        }

        public object StaticField(FieldDefinition field)
        {
            return field != null && staticFields.TryGetValue(field, out object value) ? value : null;
        }

        public static long StreamPosition(object value)
        {
            return ((value as EmulatedOpaque)?.Payload as StreamState)?.Position ?? -1;
        }

        public static long StreamLength(object value)
        {
            return ((value as EmulatedOpaque)?.Payload as StreamState)?.Data?.Length ?? -1;
        }

        public static List<object> InstanceFields(object value)
        {
            var instance = value as EmulatedInstance;
            if (instance == null) return null;
            var values = new List<object>();
            foreach (FieldDefinition field in instance.Type.Fields)
            {
                if (field.IsStatic) continue;
                values.Add(instance.Fields.TryGetValue(field, out object held) ? held : null);
            }
            return values;
        }

        public static object NewStream(byte[] data)
        {
            return new EmulatedOpaque("Stream", new StreamState(data ?? new byte[0]));
        }

        public object Invoke(MethodDefinition method, object[] args)
        {
            steps = 0;
            return Call(method, Widen(args));
        }

        private static readonly DateTime BuildTime = new DateTime(2000, 1, 1);

        private static object[] Widen(object[] args)
        {
            if (args == null) return null;
            var widened = new object[args.Length];
            for (int i = 0; i < args.Length; i++)
            {
                if (args[i] is ulong)
                    widened[i] = unchecked((long)(ulong)args[i]);
                else if (args[i] is uint)
                    widened[i] = unchecked((int)(uint)args[i]);
                else if (args[i] is ushort)
                    widened[i] = (int)(ushort)args[i];
                else if (args[i] is byte)
                    widened[i] = (int)(byte)args[i];
                else if (args[i] is sbyte)
                    widened[i] = (int)(sbyte)args[i];
                else if (args[i] is short)
                    widened[i] = (int)(short)args[i];
                else
                {
                    widened[i] = args[i];
                }
            }
            return widened;
        }

        private readonly HashSet<TypeDefinition> initializedTypes = new HashSet<TypeDefinition>();

        private void EnsureInitialized(TypeDefinition type)
        {
            if (type == null || !initializedTypes.Add(type)) return;
            var cctor = type.Methods.FirstOrDefault(
                m => m.IsStatic && m.Name == ".cctor" && m.CilMethodBody != null);
            if (cctor != null)
                Call(cctor, new object[0]);
        }

        private static object DefaultOf(TypeSignature type)
        {
            if (type == null) return null;
            switch (type.ElementType)
            {
                case ElementType.I1:
                case ElementType.U1:
                case ElementType.I2:
                case ElementType.U2:
                case ElementType.I4:
                case ElementType.U4:
                case ElementType.Boolean:
                case ElementType.Char:
                    return 0;
                case ElementType.I8:
                case ElementType.U8:
                    return 0L;
                case ElementType.R4:
                    return 0f;
                case ElementType.R8:
                    return 0d;
                default:
                    return null;
            }
        }

        private object Call(MethodDefinition method, object[] args)
        {
            if (Watch != null && method == Watch)
                Watched.Add(args);
            if (Stubs.Count > 0 && Stubs.TryGetValue(method, out object answer))
                return answer;
            if (Skip.Count > 0 && Skip.Contains(method))
            {
                var skipped = method.Signature?.ReturnType;

                if (skipped is AsmResolver.DotNet.Signatures.SzArrayTypeSignature)
                    return new object[0];
                return DefaultOf(skipped);
            }
            if (StopAt != null && method == StopAt)
            {
                StopArgs = args;
                throw new EmulatorStopException();
            }
            if (++depth > MaxDepth)
            {
                depth--;
                throw new EmulatorException("call depth exceeded");
            }
            try
            {
                return Execute(method, args);
            }
            finally
            {
                depth--;
            }
        }

        private static int Width(string key)
        {
            return key.EndsWith("Byte", StringComparison.Ordinal) ? 1
            : key.EndsWith("Int16", StringComparison.Ordinal) ? 2
            : key.EndsWith("Int32", StringComparison.Ordinal) ? 4 : 8;
        }

        private static string TypeName(object v)
        {
            var o = v as EmulatedOpaque;
            if (o == null) return null;
            if (o.Kind != "Type") return null;
            if (o.Payload is ITypeDescriptor)
                return ((ITypeDescriptor)o.Payload).FullName;
            if (o.Payload is string)
                return (string)o.Payload;
            return null;
        }

        private object CallExternal(IMethodDescriptor called, object[] args, bool isNewObj)
        {
            var declaring = called.DeclaringType?.FullName ?? "";
            var name = called.Name?.ToString() ?? "";
            string key = StripGenerics(declaring) + "::" + name;

            var rf = args.Length != 0 ? (args[0] as EmulatedOpaque)?.Payload as FieldDefinition : null;
            if (!isNewObj && rf != null && !rf.IsStatic)
            {
                if (key == "System.Reflection.FieldInfo::GetValue" && args[1] is EmulatedInstance)
                    return FieldOf((EmulatedInstance)args[1], rf);
                if (key == "System.Reflection.FieldInfo::SetValue" && args[1] is EmulatedInstance)
                {
                    var si = (EmulatedInstance)args[1];
                    SetFieldOf(si, rf, args[2]);
                    return null;
                }
            }

            if (!isNewObj)
            {
                var member = args.Length == 1 ? (args[0] as EmulatedOpaque)?.Payload as IMemberDescriptor : null;
                if ((key == "System.Reflection.MemberInfo::get_DeclaringType" ||
                        key == "System.Reflection.MethodBase::get_DeclaringType" ||
                        key == "System.Reflection.MethodInfo::get_DeclaringType" ||
                        key == "System.Reflection.FieldInfo::get_DeclaringType") &&
                        args.Length == 1 && member != null && member.DeclaringType != null)
                    return new EmulatedOpaque("Type",
                    (object)member.DeclaringType.ResolveTypeDef() ?? member.DeclaringType.FullName);
                if ((key == "System.Type::op_Equality" || key == "System.Type::op_Inequality") && args.Length == 2)
                {
                    string ta = TypeName(args[0]), tb = TypeName(args[1]);
                    if (ta != null && tb != null)
                        return (ta == tb) == (key == "System.Type::op_Equality") ? 1 : 0;
                }
            }

            if (!isNewObj && key == "System.Runtime.InteropServices.Marshal::SizeOf")
            {
                return StructSize((args[args.Length - 1] as EmulatedOpaque)?.Payload as TypeDefinition);
            }

            if (key == "System.Object::GetType" && args[0] is EmulatedBox)
                return new EmulatedOpaque("Type", ((EmulatedBox)args[0]).Type);
            if (key == "System.Threading.Interlocked::CompareExchange" && args.Length == 1)
                return (args[0] as EmulatedRef)?.Get();
            if (key == "System.Object::ToString" && (args[0] as EmulatedOpaque)?.Payload is StringBuilder)
                return ((EmulatedOpaque)args[0]).Payload.ToString();

            switch (key)
            {
                case "System.Object::.ctor":
                    return null;

                case "System.Activator::CreateInstance":
                {
                    var type = args.Length != 1 ? null : args[0] as TypeDefinition ?? (args[0] as EmulatedOpaque)?.Payload as TypeDefinition;
                    if (type == null)
                        throw new EmulatorException("an instance of an unknown type");
                    var instance = new EmulatedInstance(type);
                    Call(type.Methods.First(m => m.Name == ".ctor" && m.Signature.ParameterTypes.Count == 0), new object[] { instance });
                    return instance;
                }

                case "System.Convert::FromBase64String":
                    return Convert.FromBase64String((string)args[0]);
                case "System.BitConverter::ToInt16":
                    return (int)BitConverter.ToInt16((byte[])args[0], ToInt(args[1]));
                case "System.BitConverter::ToUInt16":
                    return (int)BitConverter.ToUInt16((byte[])args[0], ToInt(args[1]));
                case "System.BitConverter::ToInt32":
                case "System.BitConverter::ToUInt32":
                    return BitConverter.ToInt32((byte[])args[0], ToInt(args[1]));
                case "System.BitConverter::ToInt64":
                case "System.BitConverter::ToUInt64":
                    return BitConverter.ToInt64((byte[])args[0], ToInt(args[1]));
                case "System.BitConverter::ToSingle":
                    return BitConverter.ToSingle((byte[])args[0], ToInt(args[1]));
                case "System.BitConverter::ToDouble":
                    return BitConverter.ToDouble((byte[])args[0], ToInt(args[1]));

                case "System.Convert::ToInt32":
                    return (int)ToLong(args[0]);
                case "System.Convert::ToUInt32":
                    return (int)(uint)ToLong(args[0]);
                case "System.Convert::ToInt64":
                    return ToLong(args[0]);
                case "System.Convert::ToInt16":
                    return (int)(short)ToLong(args[0]);
                case "System.Convert::ToByte":
                    return (int)(byte)ToLong(args[0]);
                case "System.Convert::ToSByte":
                    return (int)(sbyte)ToLong(args[0]);
                case "System.Convert::ToBoolean":
                    return ToLong(args[0]) != 0 ? 1 : 0;

                case "System.Runtime.InteropServices.Marshal::AllocCoTaskMem":
                case "System.Runtime.InteropServices.GCHandle::Alloc":
                    return new EmulatedOpaque("GCHandle", args[0]);
                case "System.Runtime.InteropServices.GCHandle::Free":
                    return null;
                case "System.Runtime.InteropServices.GCHandle::AddrOfPinnedObject":
                {
                    var h = args.Length > 0 ? args[0] : null;
                    var hr = h as EmulatedRef;
                    if (hr != null)
                        h = hr.Get();
                    var obj = (h as EmulatedOpaque)?.Payload;
                    var arr = obj as byte[];
                    if (arr != null && Image != null)
                    {
                        if (!pinned.TryGetValue(arr, out int at))
                        {
                            at = AllocCursor;
                            AllocCursor += (arr.Length + 15) & ~15;
                            if (at + arr.Length <= Image.Length)
                                System.Array.Copy(arr, 0, Image, at, arr.Length);
                            pinned[arr] = at;
                        }
                        return new EmulatedPointer(Image, at);
                    }
                    return new EmulatedPointer(obj as byte[] ?? new byte[0], 0);
                }
                case "System.Runtime.InteropServices.Marshal::AllocHGlobal":
                {
                    long size = args.Length > 0 ? ToLong(args[0]) : 0;
                    if (size <= 0 || size > 0x400000)
                        size = 0x1000;
                    if (Image != null && AllocCursor > 0 && AllocCursor + size <= Image.Length)
                    {
                        int at = AllocCursor;
                        AllocCursor += ((int)size + 15) & ~15;
                        return new EmulatedPointer(Image, at);
                    }
                    return new EmulatedPointer(new byte[size], 0);
                }
                case "System.Runtime.InteropServices.Marshal::FreeCoTaskMem":
                case "System.Runtime.InteropServices.Marshal::FreeHGlobal":
                    return null;

                case "System.Runtime.InteropServices.Marshal::GetHINSTANCE":
                    if (Image == null)
                    {
                        throw new EmulatorException(
                                "the code asks where it is loaded, and no image was supplied");
                    }
                    return new EmulatedPointer(Image, 0);

                case "System.Runtime.InteropServices.Marshal::WriteByte":
                case "System.Runtime.InteropServices.Marshal::WriteInt16":
                case "System.Runtime.InteropServices.Marshal::WriteInt32":
                case "System.Runtime.InteropServices.Marshal::WriteInt64":
                case "System.Runtime.InteropServices.Marshal::WriteIntPtr":
                {
                    var into = args[0] as EmulatedPointer;
                    if (into == null) return null;
                    long offset = args.Length > 2 ? ToLong(args[1]) : 0;
                    var value = args[args.Length - 1];
                    into.Moved(offset).Write(Width(key),
                        value is EmulatedPointer || value is EmulatedRef ? 0 : ToLong(value));
                    return null;
                }
                case "System.Runtime.InteropServices.Marshal::Copy":
                {
                    if (args.Length >= 4 && args[0] is byte[] && args[1] is EmulatedPointer)
                    {
                        var target = (EmulatedPointer)args[1];
                        var source = (byte[])args[0];
                        int at = ToInt(args[2]), count = ToInt(args[3]);
                        for (int i = 0; i < count && at + i < source.Length; i++)
                        {
                            target.Moved(i).Write(1, source[at + i]);
                        }
                        return null;
                    }
                    if (args.Length >= 4 && args[0] is EmulatedPointer && args[1] is byte[])
                    {
                        var destination = (byte[])args[1];
                        var held = (EmulatedPointer)args[0];
                        int at = ToInt(args[2]), count = ToInt(args[3]);
                        for (int i = 0; i < count && at + i < destination.Length; i++)
                        {
                            destination[at + i] = (byte)held.Moved(i).Read(1);
                        }
                        return null;
                    }
                    return null;
                }

                case "System.Nullable::.ctor":
                    return args[args.Length - 1];
                case "System.Nullable::get_HasValue":
                    return DerefIfRef(args[0]) == null ? 0 : 1;
                case "System.Nullable::get_Value":
                case "System.Nullable::GetValueOrDefault":
                    return DerefIfRef(args[0]) ?? 0;

                case "System.Threading.Volatile::Read":
                    return (args[0] as EmulatedRef)?.Get();
                case "System.Threading.Volatile::Write":
                {
                    var target = args[0] as EmulatedRef;
                    if (target != null)
                        target.Set(args[args.Length - 1]);
                    return null;
                }

                case "System.Reflection.Assembly::get_EntryPoint":
                    if (module.ManagedEntryPointMethod == null)
                        throw new EmulatorException("this module has no entry point");
                    return module.ManagedEntryPointMethod;

                case "System.Runtime.InteropServices.OSPlatform::get_Windows":
                    return new EmulatedOpaque("OSPlatform", "Windows");
                case "System.Runtime.InteropServices.OSPlatform::get_Linux":
                    return new EmulatedOpaque("OSPlatform", "Linux");
                case "System.Runtime.InteropServices.OSPlatform::get_OSX":
                case "System.Runtime.InteropServices.OSPlatform::get_FreeBSD":
                    return new EmulatedOpaque("OSPlatform", "Other");
                case "System.Runtime.InteropServices.OSPlatform::Create":
                    return new EmulatedOpaque("OSPlatform", args[args.Length - 1] as string ?? "");
                case "System.Runtime.InteropServices.OSPlatform::op_Equality":
                    return SameOpaque(args[0], args[1]) ? 1 : 0;
                case "System.Runtime.InteropServices.OSPlatform::op_Inequality":
                    return SameOpaque(args[0], args[1]) ? 0 : 1;
                case "System.Runtime.InteropServices.RuntimeInformation::IsOSPlatform":
                {
                    var which = (args[args.Length - 1] as EmulatedOpaque)?.Payload as string;
                    return which == "Windows" ? 1 : 0;
                }
                case "System.Runtime.InteropServices.RuntimeInformation::get_OSArchitecture":
                case "System.Runtime.InteropServices.RuntimeInformation::get_ProcessArchitecture":
                    return 1;
                case "System.Runtime.InteropServices.RuntimeInformation::get_FrameworkDescription":
                    return ".NET";
                case "System.Environment::get_Is64BitProcess":
                case "System.Environment::get_Is64BitOperatingSystem":
                    return 1;
                case "System.Environment::get_ProcessorCount":
                    return 1;

                case "System.Threading.Thread::MemoryBarrier":
                    return null;

                case "System.Reflection.IntrospectionExtensions::GetTypeInfo":
                case "System.Reflection.TypeInfo::get_AsType":
                    return args[args.Length - 1];

                case "System.Threading.Monitor::Enter":
                case "System.Threading.Monitor::Exit":
                    return null;

                case "System.Reflection.Assembly::GetExecutingAssembly":
                case "System.Reflection.Assembly::GetCallingAssembly":
                    return thisAssembly;

                case "System.Reflection.Assembly::GetManifestResourceStream":
                {
                    var resourceName = args[args.Length - 1] as string ?? "";
                    if (!resources.TryGetValue(resourceName, out byte[] data))
                        throw new EmulatorException($"the decrypter asked for resource '{resourceName}'");
                    return new EmulatedOpaque("Stream", new StreamState(data));
                }

                case "System.Reflection.Assembly::GetName":
                    return new EmulatedOpaque("AssemblyName");
                case "System.Reflection.AssemblyName::get_Name":
                    return module.Assembly?.Name?.ToString() ?? "";
                case "System.Reflection.AssemblyName::get_FullName":
                    return module.Assembly?.FullName ?? "";
                case "System.Reflection.AssemblyName::GetPublicKeyToken":
                {
                    var token = module.Assembly?.GetPublicKeyToken();
                    return token ?? new byte[0];
                }
                case "System.Reflection.Assembly::get_FullName":
                    return module.Assembly?.FullName ?? "";

                case "System.Reflection.MemberInfo::get_MetadataToken":
                case "System.Type::get_MetadataToken":
                case "System.Reflection.MethodBase::get_MetadataToken":
                {
                    var payload = (args[0] as EmulatedOpaque)?.Payload;
                    if (payload is TypeDefinition)
                        return ((TypeDefinition)payload).MetadataToken.ToInt32();
                    if (payload is MethodDefinition)
                        return ((MethodDefinition)payload).MetadataToken.ToInt32();
                    throw new EmulatorException("get_MetadataToken on something we don't model");
                }
                case "System.Type::get_Name":
                {
                    var payload = (args[0] as EmulatedOpaque)?.Payload;
                    return (payload as TypeDefinition)?.Name?.ToString() ?? payload as string ?? "";
                }
                case "System.Type::get_FullName":
                {
                    var payload = (args[0] as EmulatedOpaque)?.Payload;
                    return (payload as TypeDefinition)?.FullName ?? payload as string ?? "";
                }

                case "System.Reflection.Assembly::GetModules":
                case "System.Reflection.Assembly::GetLoadedModules":
                    return new object[] { new EmulatedOpaque("Module") };
                case "System.Reflection.Assembly::get_ManifestModule":
                case "System.Type::get_Module":
                    return new EmulatedOpaque("Module");
                case "System.Reflection.Module::get_ModuleHandle":
                    return new EmulatedOpaque("ModuleHandle");
                case "System.Reflection.Module::get_Assembly":
                    return thisAssembly;
                case "System.ModuleHandle::GetRuntimeTypeHandleFromMetadataToken":
                case "System.Reflection.Module::ResolveType":
                {
                    var resolved = module.LookupMember(new AsmResolver.PE.DotNet.Metadata.Tables.MetadataToken(
                        (uint)ToInt(args[args.Length - 1])));
                    var type = resolved as TypeDefinition;
                    if (type != null) return type;
                    throw new EmulatorException("token " + ToInt(args[args.Length - 1]) +
                        " is not a type of this module");
                }
                case "System.ModuleHandle::ResolveFieldHandle":
                case "System.ModuleHandle::GetRuntimeFieldHandleFromMetadataToken":
                {
                    var resolved = module.LookupMember(new AsmResolver.PE.DotNet.Metadata.Tables.MetadataToken(
                        (uint)ToInt(args[args.Length - 1])));
                    var field = resolved as FieldDefinition;
                    if (field != null)
                        return new EmulatedOpaque("FieldHandle", field);
                    throw new EmulatorException("token " + ToInt(args[args.Length - 1]) +
                        " is not a field of this module");
                }

                case "System.Type::GetTypeFromHandle":
                    return args[args.Length - 1];

                case "System.Reflection.MethodInfo::op_Equality":
                case "System.Reflection.MemberInfo::op_Equality":
                case "System.Type::op_Equality":
                    return SameOpaque(args[0], args[1]) ? 1 : 0;
                case "System.Reflection.MethodInfo::op_Inequality":
                case "System.Reflection.MemberInfo::op_Inequality":
                case "System.Type::op_Inequality":
                    return SameOpaque(args[0], args[1]) ? 0 : 1;
                case "System.Type::get_Assembly":
                    return thisAssembly;

                case "System.Diagnostics.StackTrace::.ctor":
                    return new EmulatedOpaque("StackTrace");
                case "System.Diagnostics.StackTrace::GetFrame":
                    return new EmulatedOpaque("StackFrame");
                case "System.Diagnostics.StackFrame::GetMethod":
                    return new EmulatedOpaque("MethodBase", PretendCaller);
                case "System.Reflection.MemberInfo::get_DeclaringType":
                case "System.Reflection.MethodBase::get_DeclaringType":
                {
                    var owner = (args[0] as EmulatedOpaque)?.Payload as MethodDefinition;
                    return owner?.DeclaringType == null ? null : new EmulatedOpaque("Type", owner.DeclaringType);
                }

                case "System.Threading.Thread::get_CurrentThread":
                    return new EmulatedOpaque("Thread");
                case "System.Threading.Thread::get_ManagedThreadId":
                    return 1;

                case "System.Text.Encoding::get_Unicode":
                    return new EmulatedOpaque("Encoding", "unicode");
                case "System.Text.Encoding::get_UTF8":
                    return new EmulatedOpaque("Encoding", "utf8");
                case "System.Text.Encoding::get_ASCII":
                    return new EmulatedOpaque("Encoding", "ascii");
                case "System.Text.Encoding::GetString":
                {
                    var bytes = args[1] as byte[] ?? new byte[0];
                    int from = args.Length > 3 ? ToInt(args[2]) : 0;
                    int count = args.Length > 3 ? ToInt(args[3]) : bytes.Length;
                    var which = (args[0] as EmulatedOpaque)?.Payload as string;
                    if (which == "utf8")
                        return Encoding.UTF8.GetString(bytes, from, count);
                    if (which == "ascii")
                        return Encoding.ASCII.GetString(bytes, from, count);
                    return Encoding.Unicode.GetString(bytes, from, count);
                }
                case "System.Text.Encoding::GetBytes":
                {
                    var text = args[1] as string ?? "";
                    var which = (args[0] as EmulatedOpaque)?.Payload as string;
                    if (which == "utf8")
                        return Encoding.UTF8.GetBytes(text);
                    if (which == "ascii")
                        return Encoding.ASCII.GetBytes(text);
                    return Encoding.Unicode.GetBytes(text);
                }

                case "System.Collections.Generic.Stack::.ctor":
                    return new EmulatedOpaque("Stack", new List<object>());
                case "System.Collections.Generic.Stack::Push":
                    ((List<object>)((EmulatedOpaque)args[0]).Payload).Add(args[1]);
                    return null;
                case "System.Collections.Generic.Stack::Pop":
                {
                    var items = (List<object>)((EmulatedOpaque)args[0]).Payload;
                    if (items.Count == 0)
                        throw new EmulatorException("pop from an empty VM stack");
                    var top = items[items.Count - 1];
                    items.RemoveAt(items.Count - 1);
                    return top;
                }
                case "System.Collections.Generic.Stack::Peek":
                {
                    var items = (List<object>)((EmulatedOpaque)args[0]).Payload;
                    if (items.Count == 0)
                        throw new EmulatorException("peek at an empty VM stack");
                    return items[items.Count - 1];
                }
                case "System.Collections.Generic.Stack::get_Count":
                    return ((List<object>)((EmulatedOpaque)args[0]).Payload).Count;
                case "System.Collections.Generic.Stack::Clear":
                    ((List<object>)((EmulatedOpaque)args[0]).Payload).Clear();
                    return null;

                case "System.Collections.Generic.List::.ctor":
                    return new EmulatedOpaque("List", new List<object>());
                case "System.Collections.Generic.List::Add":
                    ((List<object>)((EmulatedOpaque)args[0]).Payload).Add(args[1]);
                    return null;
                case "System.Collections.Generic.List::AddRange":
                {
                    var list = (List<object>)((EmulatedOpaque)args[0]).Payload;
                    if (args[1] is byte[])
                    {
                        var bytes = (byte[])args[1];
                        foreach (byte b in bytes)
                        {
                            list.Add((int)b);
                        }
                    }
                    else if (args[1] is object[])
                        list.AddRange((object[])args[1]);
                    else if (args[1] is EmulatedOpaque && ((EmulatedOpaque)args[1]).Payload is List<object>)
                        list.AddRange((List<object>)((EmulatedOpaque)args[1]).Payload);
                    else
                    {
                        throw new EmulatorException("List.AddRange from an unmodelled source");
                    }
                    return null;
                }
                case "System.Collections.Generic.List::get_Count":
                    return ((List<object>)((EmulatedOpaque)args[0]).Payload).Count;
                case "System.Collections.Generic.List::get_Item":
                    return ((List<object>)((EmulatedOpaque)args[0]).Payload)[ToInt(args[1])];
                case "System.Collections.Generic.List::ToArray":
                {
                    var list = (List<object>)((EmulatedOpaque)args[0]).Payload;
                    var bytes = new byte[list.Count];
                    for (int i = 0; i < list.Count; i++)
                    {
                        bytes[i] = (byte)ToInt(list[i]);
                    }
                    return bytes;
                }

                case "System.String::get_Length":
                    return ((string)args[0]).Length;
                case "System.String::get_Chars":
                    return (int)((string)args[0])[ToInt(args[1])];
                case "System.String::Concat":
                    return string.Concat(args.Select(x => x as string ?? Convert.ToString(x)));

                case "System.String::Intern":
                    return args[args.Length - 1];
                case "System.String::.ctor":
                {
                    var chars = args[args.Length - 1] as object[];
                    if (chars == null)
                        throw new EmulatorException("String..ctor with an unmodelled argument");
                    var sb = new StringBuilder(chars.Length);
                    foreach (object c in chars)
                    {
                        sb.Append((char)ToInt(c));
                    }
                    return sb.ToString();
                }

                case "System.Int32::ToString":
                    return ToInt(((EmulatedRef)args[0]).Get()).ToString(System.Globalization.CultureInfo.InvariantCulture);

                case "System.Text.StringBuilder::.ctor":
                    return new EmulatedOpaque("StringBuilder", new StringBuilder());
                case "System.Text.StringBuilder::Append":
                {
                    var sb = (StringBuilder)((EmulatedOpaque)args[0]).Payload;
                    var value = args[1];
                    var s = value as string;
                    if (s != null)
                        sb.Append(s);
                    else if (value is object[])
                    {
                        var chars = (object[])value;
                        int start = args.Length > 3 ? ToInt(args[2]) : 0;
                        int count = args.Length > 3 ? ToInt(args[3]) : chars.Length;
                        for (int i = 0; i < count; i++)
                        {
                            sb.Append((char)ToInt(chars[start + i]));
                        }
                    }
                    else
                    {
                        sb.Append((char)ToInt(value));
                    }
                    return args[0];
                }
                case "System.Text.StringBuilder::ToString":
                    return ((StringBuilder)((EmulatedOpaque)args[0]).Payload).ToString();

                case "System.IO.Stream::set_Position":
                case "System.IO.MemoryStream::set_Position":
                    StreamOf(args[0]).Position = (int)ToLong(args[1]);
                    return null;
                case "System.IO.Stream::get_Position":
                case "System.IO.MemoryStream::get_Position":
                    return (long)StreamOf(args[0]).Position;
                case "System.IO.Stream::get_Length":
                case "System.IO.MemoryStream::get_Length":
                    return (long)StreamOf(args[0]).Data.Length;
                case "System.IO.Stream::Read":
                case "System.IO.MemoryStream::Read":
                {
                    var stream = StreamOf(args[0]);
                    var buffer = args[1] as byte[];
                    if (buffer == null)
                        throw new EmulatorException("Stream.Read into something other than a byte[]");
                    int offset = ToInt(args[2]);
                    int count = ToInt(args[3]);
                    int available = Math.Max(0, Math.Min(count, stream.Data.Length - stream.Position));
                    Array.Copy(stream.Data, stream.Position, buffer, offset, available);
                    stream.Position += available;
                    return available;
                }
                case "System.IO.Stream::ReadByte":
                case "System.IO.MemoryStream::ReadByte":
                {
                    var stream = StreamOf(args[0]);
                    if (stream.Position >= stream.Data.Length) return -1;
                    return (int)stream.Data[stream.Position++];
                }
                case "System.IO.Stream::Seek":
                case "System.IO.MemoryStream::Seek":
                {
                    var stream = StreamOf(args[0]);
                    long target = ToLong(args[1]);
                    int origin = ToInt(args[2]);
                    stream.Position = (int)(origin == 1 ? stream.Position + target
                        : origin == 2 ? stream.Data.Length + target : target);
                    return (long)stream.Position;
                }
                case "System.IO.Stream::Close":
                case "System.IO.Stream::Dispose":
                case "System.IDisposable::Dispose":
                    return null;
                case "System.IO.MemoryStream::.ctor":
                    return new EmulatedOpaque("Stream",
                        new StreamState(args.Length > 0 ? args[0] as byte[] ?? new byte[0] : new byte[0]));
                case "System.IO.MemoryStream::ToArray":
                {
                    var stream = StreamOf(args[0]);
                    return (byte[])stream.Data.Clone();
                }

                case "System.Runtime.InteropServices.Marshal::ReadByte":
                case "System.Runtime.InteropServices.Marshal::ReadInt16":
                case "System.Runtime.InteropServices.Marshal::ReadInt32":
                case "System.Runtime.InteropServices.Marshal::ReadInt64":
                case "System.Runtime.InteropServices.Marshal::ReadIntPtr":
                {
                    int readWidth = Width(key);

                    var from = args[0] as EmulatedPointer;
                    if (from != null)
                    {
                        long got = from.Moved(args.Length > 1 ? ToLong(args[1]) : 0).Read(readWidth);
                        return readWidth <= 4 ? (object)(int)got : got;
                    }

                    if (args[0] is EmulatedRef)
                        return readWidth <= 4 ? (object)0 : 0L;
                    if (Image == null)
                        throw new EmulatorException("the code reads its own image, which was not supplied");
                    long at = ToLong(args[0]);
                    if (args.Length > 1)
                        at += ToLong(args[1]);
                    int width = key.EndsWith("Byte", StringComparison.Ordinal) ? 1
                        : key.EndsWith("Int16", StringComparison.Ordinal) ? 2
                        : key.EndsWith("Int32", StringComparison.Ordinal) ? 4 : 8;
                    if (at < 0 || at + width > Image.Length)
                        throw new EmulatorException("a read of the image falls outside it: " + at);
                    long value = 0;
                    for (int i = width - 1; i >= 0; i--)
                    {
                        value = (value << 8) | Image[at + i];
                    }
                    switch (width)
                    {
                        case 1:
                            return (int)(byte)value;
                        case 2:
                            return (int)(short)value;
                        case 4:
                            return (int)value;
                        default:
                            return value;
                    }
                }

                case "System.Array::Empty":
                    return new object[0];
                case "System.Array::Resize":
                {
                    var where = (EmulatedRef)args[0];
                    var old = where.Get() as Array;
                    int size = ToInt(args[1]);
                    var grown = Array.CreateInstance(old?.GetType().GetElementType() ?? typeof(object), size);
                    if (old != null)
                        Array.Copy(old, grown, Math.Min(old.Length, size));
                    where.Set(grown);
                    return null;
                }
                case "System.GC::KeepAlive":
                    return null;

                case "System.Buffer::BlockCopy":
                {
                    Array.Copy((Array)args[0], ToInt(args[1]), (Array)args[2], ToInt(args[3]), ToInt(args[4]));
                    return null;
                }
                case "System.Array::Copy":
                {
                    if (args.Length == 3)
                        Array.Copy((Array)args[0], (Array)args[1], ToInt(args[2]));
                    else
                        Array.Copy((Array)args[0], ToInt(args[1]), (Array)args[2], ToInt(args[3]), ToInt(args[4]));
                    return null;
                }

                case "System.DateTime::get_Now":
                case "System.DateTime::get_UtcNow":
                case "System.DateTime::get_Today":
                case "System.DateTime::.ctor":
                    return BuildTime;
                case "System.DateTime::op_Subtraction":
                    return TimeSpan.Zero;
                case "System.TimeSpan::get_Days":
                case "System.TimeSpan::get_Hours":
                case "System.TimeSpan::get_Minutes":
                    return 0;
                case "System.TimeSpan::get_TotalDays":
                case "System.TimeSpan::get_TotalHours":
                    return 0.0;

                case "System.Math::Min":
                case "System.Math::Max":
                {
                    if (args.Length < 2)
                        throw new EmulatorException($"{key} wants two arguments");
                    bool wide = args[0] is long || args[1] is long;
                    bool min = key.EndsWith("Min", StringComparison.Ordinal);
                    if (args[0] is double || args[1] is double || args[0] is float || args[1] is float)
                    {
                        double left = Convert.ToDouble(args[0]), right = Convert.ToDouble(args[1]);
                        return min ? Math.Min(left, right) : Math.Max(left, right);
                    }
                    long a = Convert.ToInt64(args[0]), b = Convert.ToInt64(args[1]);
                    long answer = min ? Math.Min(a, b) : Math.Max(a, b);
                    return wide ? (object)answer : (object)(int)answer;
                }
                case "System.Array::get_Length":
                case "System.Array::Reverse":
                {
                    var toReverse = args[0] as Array;
                    if (toReverse != null)
                    {
                        if (args.Length >= 3)
                            Array.Reverse(toReverse, ToInt(args[1]), ToInt(args[2]));
                        else
                            Array.Reverse(toReverse);
                    }
                    return null;
                }

                case "System.Reflection.Assembly::get_Location":
                case "System.Reflection.Assembly::get_CodeBase":
                    return module.FilePath ?? "";
                case "System.Array::Clear":
                    Array.Clear((Array)args[0], ToInt(args[1]), ToInt(args[2]));
                    return null;

                case "System.Array::GetValue":
                    return ((Array)args[0]).GetValue(ToInt(args[1]));
                case "System.Array::SetValue":
                    ((Array)args[0]).SetValue(args[1], ToInt(args[2]));
                    return null;
                case "System.Array::CreateInstance":
                    return Array.CreateInstance(typeof(object), ToInt(args[1]));
                case "System.Array::get_Rank":
                    return ((Array)args[0]).Rank;
                case "System.Array::GetLowerBound":
                    return ((Array)args[0]).GetLowerBound(ToInt(args[1]));

                case "System.Runtime.InteropServices.Marshal::SizeOf":
                {
                    return StructSize((args[args.Length - 1] as EmulatedOpaque)?.Payload as TypeDefinition);
                }
                case "System.IntPtr::get_Size":
                case "System.UIntPtr::get_Size":
                    return 8;
                case "System.IntPtr::op_Explicit":
                case "System.UIntPtr::op_Explicit":
                case "System.IntPtr::ToInt64":
                case "System.IntPtr::ToInt32":
                case "System.IntPtr::.ctor":
                case "System.UIntPtr::.ctor":
                {
                    if (args.Length == 0) return 0L;
                    var address = args[args.Length - 1];

                    var eref = address as EmulatedRef;
                    if (eref != null)
                        address = eref.Get();
                    var ptr = address as EmulatedPointer;
                    if (ptr != null)
                        return (long)ptr.Offset;
                    if (address is EmulatedRef)
                        return address;
                    return ToLong(address);
                }
                case "System.Double::IsNaN":
                    return double.IsNaN(ToDouble(args[0])) ? 1 : 0;
                case "System.Double::IsInfinity":
                    return double.IsInfinity(ToDouble(args[0])) ? 1 : 0;
                case "System.Single::IsNaN":
                    return float.IsNaN((float)ToDouble(args[0])) ? 1 : 0;
                case "System.Math::Abs":
                    return args[0] is double ? (object)Math.Abs((double)args[0]) : Math.Abs(ToLong(args[0]));

                case "System.Runtime.ExceptionServices.ExceptionDispatchInfo::Capture":
                    return new EmulatedOpaque("ExceptionDispatchInfo", args[0]);
                case "System.Runtime.ExceptionServices.ExceptionDispatchInfo::Throw":
                    throw new EmulatorException("the VM rethrew a captured exception");

                case "System.Collections.Concurrent.ConcurrentDictionary::.ctor":
                case "System.Collections.Generic.Dictionary::.ctor":
                    return new EmulatedOpaque("Dictionary", new Dictionary<int, object>());
                case "System.Collections.Concurrent.ConcurrentDictionary::TryGetValue":
                case "System.Collections.Generic.Dictionary::TryGetValue":
                {
                    var map = MapOf(args[0]);
                    bool found = map.TryGetValue(ToInt(args[1]), out object value);
                    ((EmulatedRef)args[2]).Set(found ? value : null);
                    return found ? 1 : 0;
                }
                case "System.Collections.Concurrent.ConcurrentDictionary::set_Item":
                case "System.Collections.Generic.Dictionary::set_Item":
                case "System.Collections.Generic.Dictionary::Add":
                    MapOf(args[0])[ToInt(args[1])] = args[2];
                    return null;
                case "System.Collections.Generic.Dictionary::get_Item":
                {
                    var map = MapOf(args[0]);
                    if (!map.TryGetValue(ToInt(args[1]), out object value))
                        throw new EmulatorException("no dictionary entry for " + ToInt(args[1]));
                    return value;
                }
                case "System.Collections.Concurrent.ConcurrentDictionary::get_Count":
                case "System.Collections.Generic.Dictionary::get_Count":
                    return MapOf(args[0]).Count;

                case "System.IO.BinaryReader::.ctor":
                    return args.Length > 0 ? args[0] : null;
                case "System.IO.BinaryReader::get_BaseStream":
                    return args[0];
                case "System.IO.BinaryReader::Close":
                case "System.IO.BinaryReader::Dispose":
                    return null;
                case "System.IO.BinaryReader::ReadBytes":
                {
                    var stream = StreamOf(args[0]);
                    int want = ToInt(args[1]);
                    int have = Math.Max(0, Math.Min(want, stream.Data.Length - stream.Position));
                    var taken = new byte[have];
                    Array.Copy(stream.Data, stream.Position, taken, 0, have);
                    stream.Position += have;
                    return taken;
                }
                case "System.IO.BinaryReader::ReadByte":
                case "System.IO.BinaryReader::ReadSByte":
                {
                    var stream = StreamOf(args[0]);
                    if (stream.Position >= stream.Data.Length)
                        throw new EmulatorException("read past the end of a block");
                    return (int)stream.Data[stream.Position++];
                }
                case "System.IO.BinaryReader::ReadUInt16":
                case "System.IO.BinaryReader::ReadInt16":
                case "System.IO.BinaryReader::ReadUInt32":
                case "System.IO.BinaryReader::ReadInt32":
                {
                    var stream = StreamOf(args[0]);
                    int width = key.EndsWith("16", StringComparison.Ordinal) ? 2 : 4;
                    if (stream.Position + width > stream.Data.Length)
                        throw new EmulatorException("read past the end of a block");
                    long value = 0;
                    for (int i = width - 1; i >= 0; i--)
                    {
                        value = (value << 8) | stream.Data[stream.Position + i];
                    }
                    stream.Position += width;
                    return width == 2 ? (object)(int)(ushort)value : (object)(int)(uint)value;
                }

                default:
                    if (isNewObj && declaring.StartsWith("System.", StringComparison.Ordinal))
                        return new EmulatedOpaque(declaring);
                    if (called.Signature?.ReturnType?.ElementType == ElementType.Void)
                        return null;
                    throw new EmulatorException($"unsupported external call {key}");
            }
        }

        private static string StripGenerics(string name)
        {
            int tick = name.IndexOf('`');
            return tick < 0 ? name : name.Substring(0, tick);
        }

        private static bool SameOpaque(object a, object b)
        {
            var oa = a as EmulatedOpaque;
            var ob = b as EmulatedOpaque;
            if (oa != null && ob != null)
            {
                var ta = oa.Payload as TypeDefinition;
                if (ta != null && ob.Payload is TypeDefinition)
                    return ta == ((TypeDefinition)ob.Payload);
                if (oa.Payload == null && ob.Payload == null)
                    return oa.Kind == ob.Kind;
                return Equals(oa.Payload, ob.Payload);
            }
            var da = a as TypeDefinition;
            var db = b as TypeDefinition;
            if (da != null && db != null)
                return da == db;
            return ReferenceEquals(a, b);
        }

        private class StreamState
        {
            public readonly byte[] Data;
            public int Position;
            public StreamState(byte[] data)
            {
                Data = data;
            }
        }

        private static Dictionary<int, object> MapOf(object value)
        {
            var map = (value as EmulatedOpaque)?.Payload as Dictionary<int, object>;
            if (map == null)
                throw new EmulatorException("expected a dictionary");
            return map;
        }

        public static byte[] StreamBytes(object value)
        {
            return ((value as EmulatedOpaque)?.Payload as StreamState)?.Data;
        }

        private static StreamState StreamOf(object value)
        {
            var state = (value as EmulatedOpaque)?.Payload as StreamState;
            if (state == null)
                throw new EmulatorException("expected the resource stream");
            return state;
        }

        private object Execute(MethodDefinition method, object[] args)
        {
            var body = method.CilMethodBody;
            if (body == null)
                throw new EmulatorException($"no body for {method.MetadataToken}");
            var instrs = body.Instructions;
            var locals = new object[body.LocalVariables.Count];
            for (int i = 0; i < locals.Length; i++)
            {
                locals[i] = DefaultOf(body.LocalVariables[i].VariableType);
            }
            var stack = new List<object>();
            int index = 0;
            var pendingLeave = new Stack<int>();

            Dictionary<CilInstruction, int> positions = null;
            Func<ICilLabel, int> indexOfLabel = label =>
            {
                var il = label as CilInstructionLabel;
                if (il != null && il.Instruction != null)
                {
                    if (positions == null)
                    {
                        positions = new Dictionary<CilInstruction, int>(instrs.Count, ReferenceEqualityComparer.Instance);
                        for (int i = 0; i < instrs.Count; i++)
                        {
                            positions[instrs[i]] = i;
                        }
                    }
                    if (positions.TryGetValue(il.Instruction, out int at))
                        return at;
                }
                for (int i = 0; i < instrs.Count; i++)
                {
                    if (instrs[i].Offset == label.Offset) return i;
                }
                throw new EmulatorException("bad branch target");
            };

            while (true)
            {
                if (++steps > MaxSteps)
                    throw new EmulatorException($"step limit exceeded in {method.DeclaringType?.Name}::{method.Name}");
                if (index < 0 || index >= instrs.Count)
                    throw new EmulatorException("ran off the end of a method");
                var instr = instrs[index];
                index++;
                try
                {
                    switch (instr.OpCode.Code)
                    {
                        case CilCode.Nop:
                        case CilCode.Break:
                        case CilCode.Volatile:
                        case CilCode.Readonly:
                        case CilCode.Constrained:
                        case CilCode.Tailcall:
                        case CilCode.Unaligned:
                            break;

                        case CilCode.Ldc_I4:
                        case CilCode.Ldc_I4_S:
                        case CilCode.Ldc_I4_0:
                        case CilCode.Ldc_I4_1:
                        case CilCode.Ldc_I4_2:
                        case CilCode.Ldc_I4_3:
                        case CilCode.Ldc_I4_4:
                        case CilCode.Ldc_I4_5:
                        case CilCode.Ldc_I4_6:
                        case CilCode.Ldc_I4_7:
                        case CilCode.Ldc_I4_8:
                        case CilCode.Ldc_I4_M1:
                            stack.Add(instr.GetLdcI4Constant());
                            break;
                        case CilCode.Ldc_I8:
                            stack.Add((long)instr.Operand);
                            break;
                        case CilCode.Ldc_R4:
                            stack.Add((float)instr.Operand);
                            break;
                        case CilCode.Ldc_R8:
                            stack.Add((double)instr.Operand);
                            break;
                        case CilCode.Ldstr:
                            stack.Add(instr.Operand as string);
                            break;
                        case CilCode.Ldnull:
                            stack.Add(null);
                            break;

                        case CilCode.Ldarg:
                        case CilCode.Ldarg_S:
                        case CilCode.Ldarg_0:
                        case CilCode.Ldarg_1:
                        case CilCode.Ldarg_2:
                        case CilCode.Ldarg_3:
                            stack.Add(args[ArgIndex(instr, method, args.Length)]);
                            break;
                        case CilCode.Starg:
                        case CilCode.Starg_S:
                        {
                            int slot = ArgIndex(instr, method, args.Length);
                            int sigIdx = slot - (method.Signature.HasThis ? 1 : 0);
                            var at = sigIdx >= 0 &&
                                sigIdx < method.Signature.ParameterTypes.Count ? method.Signature.ParameterTypes[sigIdx]
                                : null;
                            args[slot] = Narrow(Pop(stack), at);
                            break;
                        }
                        case CilCode.Ldarga:
                        case CilCode.Ldarga_S:
                        {
                            int slot = ArgIndex(instr, method, args.Length);
                            stack.Add(new EmulatedRef { Get = () => args[slot], Set = v => args[slot] = v });
                            break;
                        }

                        case CilCode.Ldloc:
                        case CilCode.Ldloc_S:
                        case CilCode.Ldloc_0:
                        case CilCode.Ldloc_1:
                        case CilCode.Ldloc_2:
                        case CilCode.Ldloc_3:
                            stack.Add(locals[LocalIndex(instr)]);
                            break;
                        case CilCode.Stloc:
                        case CilCode.Stloc_S:
                        case CilCode.Stloc_0:
                        case CilCode.Stloc_1:
                        case CilCode.Stloc_2:
                        case CilCode.Stloc_3:
                        {
                            int slot = LocalIndex(instr);
                            locals[slot] = Narrow(Pop(stack), body.LocalVariables[slot].VariableType);
                            break;
                        }
                        case CilCode.Ldloca:
                        case CilCode.Ldloca_S:
                        {
                            int slot = LocalIndex(instr);
                            stack.Add(new EmulatedRef { Get = () => locals[slot], Set = v => locals[slot] = v });
                            break;
                        }

                        case CilCode.Ldsfld:
                        {
                            var f = ResolveField(instr);
                            var opcodeField = instr.Operand as IFieldDescriptor;
                            if (opcodeField != null && opcodeField.DeclaringType.FullName == "System.Reflection.Emit.OpCodes")
                                stack.Add(new EmulatedOpaque("Opcode", opcodeField));
                            else
                                stack.Add(staticFields.TryGetValue(f, out object v) ? v : DefaultOf(f.Signature?.FieldType));
                            break;
                        }
                        case CilCode.Stsfld:
                            staticFields[ResolveField(instr)] = Pop(stack);
                            break;
                        case CilCode.Ldsflda:
                        {
                            var f = ResolveField(instr);
                            stack.Add(new EmulatedRef
                            {
                                Get = () => staticFields.TryGetValue(f, out object v) ? v : DefaultOf(f.Signature?.FieldType),
                                Set = v => staticFields[f] = v,
                            });
                            break;
                        }
                        case CilCode.Ldfld:
                        {
                            var f = ResolveField(instr);
                            var target = PtrIfNumber(Pop(stack));
                            stack.Add(FieldOf(target, f));
                            break;
                        }
                        case CilCode.Stfld:
                        {
                            var f = ResolveField(instr);
                            var v = Pop(stack);
                            SetFieldOf(PtrIfNumber(Pop(stack)), f, v);
                            break;
                        }
                        case CilCode.Ldflda:
                        {
                            var f = ResolveField(instr);
                            var target = PtrIfNumber(Pop(stack));
                            var fp = target as EmulatedPointer;
                            if (fp != null)
                                stack.Add(fp.Moved(FieldByteOffset(f)));
                            else
                                stack.Add(new EmulatedRef
                                {
                                    Get = () => FieldOf(target, f),
                                    Set = v => SetFieldOf(target, f, v)
                                });
                            break;
                        }

                        case CilCode.Newarr:
                        {
                            int length = ToInt(Pop(stack));
                            stack.Add(NewArray(instr.Operand as ITypeDefOrRef, length));
                            break;
                        }
                        case CilCode.Ldlen:
                        {
                            var arr = Pop(stack);
                            stack.Add(((Array)arr).Length);
                        }
                        break;
                        case CilCode.Ldelem:
                        case CilCode.Ldelem_Ref:
                        case CilCode.Ldelem_I1:
                        case CilCode.Ldelem_U1:
                        case CilCode.Ldelem_I2:
                        case CilCode.Ldelem_U2:
                        case CilCode.Ldelem_I4:
                        case CilCode.Ldelem_U4:
                        case CilCode.Ldelem_I8:
                        case CilCode.Ldelem_I:
                        case CilCode.Ldelem_R4:
                        case CilCode.Ldelem_R8:
                        {
                            int i = ToInt(Pop(stack));
                            stack.Add(GetElement((Array)Pop(stack), i, instr.OpCode.Code));
                            break;
                        }
                        case CilCode.Stelem:
                        case CilCode.Stelem_Ref:
                        case CilCode.Stelem_I1:
                        case CilCode.Stelem_I2:
                        case CilCode.Stelem_I4:
                        case CilCode.Stelem_I8:
                        case CilCode.Stelem_I:
                        case CilCode.Stelem_R4:
                        case CilCode.Stelem_R8:
                        {
                            var value = Pop(stack);
                            int i = ToInt(Pop(stack));
                            SetElement((Array)Pop(stack), i, value);
                            break;
                        }
                        case CilCode.Ldelema:
                        {
                            int i = ToInt(Pop(stack));
                            var array = (Array)Pop(stack);

                            stack.Add(new EmulatedRef
                            {
                                Get = () => GetElement(array, i, CilCode.Ldelem),
                                Set = v => SetElement(array, i, v),
                                Block = array as byte[],
                                Index = i,
                            });
                            break;
                        }

                        case CilCode.Ldind_I1:
                            stack.Add((int)(sbyte)ReadAt(PtrIfNumber(Pop(stack)), 1));
                            break;
                        case CilCode.Ldind_U1:
                            stack.Add((int)(byte)ReadAt(PtrIfNumber(Pop(stack)), 1));
                            break;
                        case CilCode.Ldind_I2:
                            stack.Add((int)(short)ReadAt(PtrIfNumber(Pop(stack)), 2));
                            break;
                        case CilCode.Ldind_U2:
                            stack.Add((int)(ushort)ReadAt(PtrIfNumber(Pop(stack)), 2));
                            break;
                        case CilCode.Ldind_I4:
                        case CilCode.Ldind_U4:
                        case CilCode.Ldind_I:
                            stack.Add((int)ReadAt(PtrIfNumber(Pop(stack)), 4));
                            break;
                        case CilCode.Ldind_I8:
                        {
                            var at = PtrIfNumber(Pop(stack));
                            var p8 = at as EmulatedPointer;
                            stack.Add(p8 != null ? p8.Read(8) : ToLong(DerefGet(at)));
                            break;
                        }
                        case CilCode.Ldind_Ref:
                            stack.Add(DerefGet(Pop(stack)));
                            break;
                        case CilCode.Ldobj:
                        {
                            var addr = PtrIfNumber(Pop(stack));
                            int sz = PrimSizeName((instr.Operand as ITypeDefOrRef)?.FullName);
                            var op = addr as EmulatedPointer;
                            stack.Add(op != null && sz > 0 ? (sz <= 4 ? (object)(int)op.Read(sz) : (object)op.Read(sz)) : addr);
                            break;
                        }
                        case CilCode.Stobj:
                        {
                            var val = Pop(stack);
                            var addr = PtrIfNumber(Pop(stack));
                            int sz = PrimSizeName((instr.Operand as ITypeDefOrRef)?.FullName);
                            var sp = addr as EmulatedPointer;
                            if (sp != null && sz > 0 && !(val is EmulatedPointer) && !(val is EmulatedRef))
                                sp.Write(sz, ToLong(val));
                            break;
                        }
                        case CilCode.Stind_I1:
                        {
                            var v = Pop(stack);
                            var at = PtrIfNumber(Pop(stack));
                            var p1 = at as EmulatedPointer;
                            if (p1 != null)
                            {
                                p1.Write(1, ToInt(v));
                            }
                            else
                            {
                                ((EmulatedRef)at).Set((byte)ToInt(v));
                            }
                            break;
                        }
                        case CilCode.Stind_I2:
                        {
                            var v = Pop(stack);
                            var at = PtrIfNumber(Pop(stack));
                            var p2 = at as EmulatedPointer;
                            if (p2 != null)
                            {
                                p2.Write(2, ToInt(v));
                            }
                            else
                            {
                                ((EmulatedRef)at).Set((ushort)ToInt(v));
                            }
                            break;
                        }
                        case CilCode.Stind_I4:
                        case CilCode.Stind_I:
                        {
                            var v = Pop(stack);
                            var at = PtrIfNumber(Pop(stack));
                            var p4 = at as EmulatedPointer;
                            if (p4 != null)
                            {
                                p4.Write(4, ToInt(v));
                            }
                            else
                            {
                                ((EmulatedRef)at).Set(ToInt(v));
                            }
                            break;
                        }
                        case CilCode.Stind_I8:
                        {
                            var v = Pop(stack);
                            var at = PtrIfNumber(Pop(stack));
                            var p8 = at as EmulatedPointer;
                            if (p8 != null)
                            {
                                p8.Write(8, ToLong(v));
                            }
                            else
                            {
                                ((EmulatedRef)at).Set(ToLong(v));
                            }
                            break;
                        }
                        case CilCode.Stind_Ref:
                        {
                            var v = Pop(stack);
                            ((EmulatedRef)Pop(stack)).Set(v);
                            break;
                        }

                        case CilCode.Ldftn:
                        {
                            stack.Add(new EmulatedFtn(instr.Operand as IMethodDescriptor));
                            break;
                        }
                        case CilCode.Ldvirtftn:
                        {
                            var ftnMethod = instr.Operand as IMethodDescriptor;
                            var self = Pop(stack);
                            var resolved = self is EmulatedInstance ? ResolveVirtual(self, ftnMethod) : null;
                            stack.Add(new EmulatedFtn((IMethodDescriptor)resolved ?? ftnMethod));
                            break;
                        }

                        case CilCode.Newobj:
                        {
                            var ctor = instr.Operand as IMethodDescriptor;
                            int count = ctor?.Signature?.ParameterTypes.Count ?? 0;
                            var ctorArgs = new object[count + 1];
                            for (int i = count; i >= 1; i--)
                            {
                                ctorArgs[i] = Pop(stack);
                            }

                            var declType = ctor?.DeclaringType?.ResolveTypeDef();
                            if (count == 2 && declType?.BaseType != null &&
                                (declType.BaseType.FullName == "System.MulticastDelegate" ||
                                declType.BaseType.FullName == "System.Delegate"))
                            {
                                stack.Add(new EmulatedDelegate(ctorArgs[1], (ctorArgs[2] as EmulatedFtn)?.Method));
                                break;
                            }
                            var ctorDef = ctor as MethodDefinition ?? (ctor?.DeclaringType?.ResolveTypeDef()?.DeclaringModule == module
                                ? ctor.ResolveMethodDef() : null);
                            if (ctorDef?.DeclaringType?.DeclaringModule == module && ctorDef.CilMethodBody != null)
                            {
                                var instance = new EmulatedInstance(ctorDef.DeclaringType);
                                instance.Instantiation = ConcreteSignature(args,
                                    ctor.DeclaringType.ToTypeSignature(module.RuntimeContext));
                                ctorArgs[0] = instance;
                                Call(ctorDef, ctorArgs);
                                stack.Add(instance);
                            }
                            else
                            {
                                var shimArgs = new object[count];
                                Array.Copy(ctorArgs, 1, shimArgs, 0, count);
                                stack.Add(CallExternal(ctor, shimArgs, true));
                            }
                            break;
                        }

                        case CilCode.Call:
                        case CilCode.Callvirt:
                        {
                            var called = instr.Operand as IMethodDescriptor;
                            if (called == null)
                                throw new EmulatorException("call without a target");
                            int count = called.Signature?.ParameterTypes.Count ?? 0;
                            bool hasThis = called.Signature?.HasThis ?? false;
                            var callArgs = new object[count + (hasThis ? 1 : 0)];
                            for (int i = callArgs.Length - 1; i >= 0; i--)
                            {
                                callArgs[i] = Pop(stack);
                            }

                            if (hasThis && callArgs.Length >= 1 && callArgs[0] is EmulatedDelegate && called.Name == "Invoke")
                            {
                                var deleg = (EmulatedDelegate)callArgs[0];
                                var dm = deleg.Method as MethodDefinition ?? deleg.Method?.ResolveMethodDef();
                                var invokeArgs = callArgs.Skip(1).ToArray();
                                object[] inner = invokeArgs;
                                if ((dm?.Signature?.HasThis ?? false) && deleg.Target != null)
                                {
                                    inner = new object[invokeArgs.Length + 1];
                                    inner[0] = deleg.Target;
                                    Array.Copy(invokeArgs, 0, inner, 1, invokeArgs.Length);
                                }
                                object dr;
                                if (dm?.CilMethodBody != null)
                                    dr = Call(dm, inner);
                                else
                                    dr = CallExternal(deleg.Method, inner, false);
                                if (called.Signature?.ReturnType?.ElementType != ElementType.Void)
                                    stack.Add(dr);
                                break;
                            }

                            var def = called as MethodDefinition ?? called.ResolveMethodDef();
                            bool ours = called.DeclaringType?.ResolveTypeDef()?.DeclaringModule == module ||
                                    def?.DeclaringType?.DeclaringModule == module;
                            MethodDefinition target = null;
                            if (ours)
                            {
                                if (hasThis && callArgs[0] is EmulatedInstance &&
                                        (def == null || def.IsVirtual || def.CilMethodBody == null))
                                    target = ResolveVirtual(callArgs[0], called);
                                else
                                    target = def;
                                if (target?.CilMethodBody == null)
                                    target = null;
                            }
                            if (target != null)
                            {
                                var result = Call(target, callArgs);
                                if (target.Signature?.ReturnType?.ElementType != ElementType.Void)
                                    stack.Add(result);
                            }
                            else
                            {
                                var result = CallExternal(called, callArgs, false);
                                if (called.Signature?.ReturnType?.ElementType != ElementType.Void)
                                    stack.Add(result);
                            }
                            break;
                        }

                        case CilCode.Ret:
                        {
                            var result = method.Signature?.ReturnType?.ElementType == ElementType.Void
                                ? null : (stack.Count > 0 ? Pop(stack) : null);
                            return result;
                        }

                        case CilCode.Br:
                        case CilCode.Br_S:
                            index = indexOfLabel(instr.Operand as ICilLabel);
                            break;
                        case CilCode.Brtrue:
                        case CilCode.Brtrue_S:
                            if (IsTrue(Pop(stack)))
                                index = indexOfLabel(instr.Operand as ICilLabel);
                            break;
                        case CilCode.Brfalse:
                        case CilCode.Brfalse_S:
                            if (!IsTrue(Pop(stack)))
                                index = indexOfLabel(instr.Operand as ICilLabel);
                            break;
                        case CilCode.Beq:
                        case CilCode.Beq_S:
                            if (CompareEqual(Pop(stack), Pop(stack)))
                                index = indexOfLabel(instr.Operand as ICilLabel);
                            break;
                        case CilCode.Bne_Un:
                        case CilCode.Bne_Un_S:
                            if (!CompareEqual(Pop(stack), Pop(stack)))
                                index = indexOfLabel(instr.Operand as ICilLabel);
                            break;
                        case CilCode.Bgt:
                        case CilCode.Bgt_S:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            if (Compare(a, b) > 0)
                                index = indexOfLabel(instr.Operand as ICilLabel);
                        }
                        break;
                        case CilCode.Bgt_Un:
                        case CilCode.Bgt_Un_S:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            if (CompareUn(a, b) > 0)
                                index = indexOfLabel(instr.Operand as ICilLabel);
                        }
                        break;
                        case CilCode.Bge:
                        case CilCode.Bge_S:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            if (Compare(a, b) >= 0)
                                index = indexOfLabel(instr.Operand as ICilLabel);
                        }
                        break;
                        case CilCode.Bge_Un:
                        case CilCode.Bge_Un_S:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            if (CompareUn(a, b) >= 0)
                                index = indexOfLabel(instr.Operand as ICilLabel);
                        }
                        break;
                        case CilCode.Blt:
                        case CilCode.Blt_S:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            if (Compare(a, b) < 0)
                                index = indexOfLabel(instr.Operand as ICilLabel);
                        }
                        break;
                        case CilCode.Blt_Un:
                        case CilCode.Blt_Un_S:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            if (CompareUn(a, b) < 0)
                                index = indexOfLabel(instr.Operand as ICilLabel);
                        }
                        break;
                        case CilCode.Ble:
                        case CilCode.Ble_S:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            if (Compare(a, b) <= 0)
                                index = indexOfLabel(instr.Operand as ICilLabel);
                        }
                        break;
                        case CilCode.Ble_Un:
                        case CilCode.Ble_Un_S:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            if (CompareUn(a, b) <= 0)
                                index = indexOfLabel(instr.Operand as ICilLabel);
                        }
                        break;
                        case CilCode.Switch:
                        {
                            int value = ToInt(Pop(stack));
                            var labels = instr.Operand as IList<ICilLabel>;
                            if (labels != null && value >= 0 && value < labels.Count)
                                index = indexOfLabel(labels[value]);
                            break;
                        }

                        case CilCode.Ceq:
                            stack.Add(CompareEqual(Pop(stack), Pop(stack)) ? 1 : 0);
                            break;
                        case CilCode.Cgt:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            stack.Add(Compare(a, b) > 0 ? 1 : 0);
                        }
                        break;
                        case CilCode.Cgt_Un:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            stack.Add(CompareUn(a, b) > 0 ? 1 : 0);
                        }
                        break;
                        case CilCode.Clt:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            stack.Add(Compare(a, b) < 0 ? 1 : 0);
                        }
                        break;
                        case CilCode.Clt_Un:
                        {
                            var b = Pop(stack);
                            var a = Pop(stack);
                            stack.Add(CompareUn(a, b) < 0 ? 1 : 0);
                        }
                        break;

                        case CilCode.Add:
                            stack.Add(Arith(Pop(stack), Pop(stack), '+'));
                            break;
                        case CilCode.Sub:
                            stack.Add(Arith(Pop(stack), Pop(stack), '-'));
                            break;
                        case CilCode.Mul:
                            stack.Add(Arith(Pop(stack), Pop(stack), '*'));
                            break;
                        case CilCode.Add_Ovf:
                            stack.Add(CheckedArith(Pop(stack), Pop(stack), '+', false));
                            break;
                        case CilCode.Sub_Ovf:
                            stack.Add(CheckedArith(Pop(stack), Pop(stack), '-', false));
                            break;
                        case CilCode.Mul_Ovf:
                            stack.Add(CheckedArith(Pop(stack), Pop(stack), '*', false));
                            break;
                        case CilCode.Add_Ovf_Un:
                            stack.Add(CheckedArith(Pop(stack), Pop(stack), '+', true));
                            break;
                        case CilCode.Sub_Ovf_Un:
                            stack.Add(CheckedArith(Pop(stack), Pop(stack), '-', true));
                            break;
                        case CilCode.Mul_Ovf_Un:
                            stack.Add(CheckedArith(Pop(stack), Pop(stack), '*', true));
                            break;
                        case CilCode.Div:
                            stack.Add(Arith(Pop(stack), Pop(stack), '/'));
                            break;
                        case CilCode.Div_Un:
                            stack.Add(Arith(Pop(stack), Pop(stack), 'd'));
                            break;
                        case CilCode.Rem:
                            stack.Add(Arith(Pop(stack), Pop(stack), '%'));
                            break;
                        case CilCode.Rem_Un:
                            stack.Add(Arith(Pop(stack), Pop(stack), 'r'));
                            break;
                        case CilCode.And:
                            stack.Add(Arith(Pop(stack), Pop(stack), '&'));
                            break;
                        case CilCode.Or:
                            stack.Add(Arith(Pop(stack), Pop(stack), '|'));
                            break;
                        case CilCode.Xor:
                            stack.Add(Arith(Pop(stack), Pop(stack), '^'));
                            break;
                        case CilCode.Shl:
                        {
                            int s = ToInt(Pop(stack));
                            var v = Pop(stack);
                            stack.Add(v is long ? (object)(((long)v) << s) : (object)(ToInt(v) << s));
                        }
                        break;
                        case CilCode.Shr:
                        {
                            int s = ToInt(Pop(stack));
                            var v = Pop(stack);
                            stack.Add(v is long ? (object)(((long)v) >> s) : (object)(ToInt(v) >> s));
                        }
                        break;
                        case CilCode.Shr_Un:
                        {
                            int s = ToInt(Pop(stack));
                            var v = Pop(stack);
                            stack.Add(v is long ? (object)(long)((ulong)((long)v) >> s) : (object)(int)((uint)ToInt(v) >> s));
                        }
                        break;
                        case CilCode.Neg:
                        {
                            var v = Pop(stack);
                            stack.Add(v is long ? (object)(-((long)v)) : v is double ? (object)(-((double)v))
                                : (object)(-ToInt(v)));
                        }
                        break;
                        case CilCode.Not:
                        {
                            var v = Pop(stack);
                            stack.Add(v is long ? (object)(~((long)v)) : (object)(~ToInt(v)));
                        }
                        break;

                        case CilCode.Conv_I1:
                            stack.Add((int)(sbyte)ToInt(Pop(stack)));
                            break;
                        case CilCode.Conv_U1:
                            stack.Add((int)(byte)ToInt(Pop(stack)));
                            break;
                        case CilCode.Conv_I2:
                            stack.Add((int)(short)ToInt(Pop(stack)));
                            break;
                        case CilCode.Conv_U2:
                            stack.Add((int)(ushort)ToInt(Pop(stack)));
                            break;
                        case CilCode.Conv_I4:
                            stack.Add(ToInt(Pop(stack)));
                            break;
                        case CilCode.Conv_U4:
                        case CilCode.Conv_U:
                        case CilCode.Conv_I:
                        {
                            var v = Pop(stack);

                            if (v is EmulatedPointer)
                                stack.Add(v);
                            else if (v is EmulatedRef && ((EmulatedRef)v).Block != null)
                                stack.Add(new EmulatedPointer(((EmulatedRef)v).Block, ((EmulatedRef)v).Index));
                            else if (v is EmulatedRef)

                                stack.Add(v);
                            else if (instr.OpCode.Code == CilCode.Conv_I)
                                stack.Add(ToLong(v));
                            else
                                stack.Add((int)(uint)ToLong(v));
                            break;
                        }
                        case CilCode.Conv_I8:
                        {
                            var v = Pop(stack);
                            stack.Add(v is EmulatedPointer ? v : (object)ToLong(v));
                        }
                        break;
                        case CilCode.Conv_U8:
                            stack.Add((long)(ulong)(uint)ToInt(Pop(stack)));
                            break;
                        case CilCode.Conv_R4:
                            stack.Add((float)ToDouble(Pop(stack)));
                            break;
                        case CilCode.Conv_R8:
                            stack.Add(ToDouble(Pop(stack)));
                            break;

                        case CilCode.Conv_R_Un:
                        {
                            var value = Pop(stack);
                            stack.Add(value is long ? (double)(ulong)((long)value) : (double)(uint)ToInt(value));
                            break;
                        }

                        case CilCode.Conv_Ovf_I1:
                            stack.Add(CheckedRange(ToLong(Pop(stack)), -128, 127));
                            break;
                        case CilCode.Conv_Ovf_U1:
                            stack.Add(CheckedRange(ToLong(Pop(stack)), 0, 255));
                            break;
                        case CilCode.Conv_Ovf_I2:
                            stack.Add(CheckedRange(ToLong(Pop(stack)), -32768, 32767));
                            break;
                        case CilCode.Conv_Ovf_U2:
                            stack.Add(CheckedRange(ToLong(Pop(stack)), 0, 65535));
                            break;
                        case CilCode.Conv_Ovf_I4:
                        case CilCode.Conv_Ovf_I:
                            stack.Add(CheckedRange(ToLong(Pop(stack)), int.MinValue, int.MaxValue));
                            break;
                        case CilCode.Conv_Ovf_U4:
                        case CilCode.Conv_Ovf_U:
                            stack.Add(CheckedRange(ToLong(Pop(stack)), 0, uint.MaxValue));
                            break;
                        case CilCode.Conv_Ovf_I8:
                            stack.Add(ToLong(Pop(stack)));
                            break;
                        case CilCode.Conv_Ovf_U8:
                        {
                            long value = ToLong(Pop(stack));
                            if (value < 0)
                                throw new EmulatorException("overflow converting to an unsigned 64 bit value");
                            stack.Add(value);
                            break;
                        }
                        case CilCode.Conv_Ovf_I1_Un:
                            stack.Add(CheckedUnsigned(ToLong(Pop(stack)), 127));
                            break;
                        case CilCode.Conv_Ovf_U1_Un:
                            stack.Add(CheckedUnsigned(ToLong(Pop(stack)), 255));
                            break;
                        case CilCode.Conv_Ovf_I2_Un:
                            stack.Add(CheckedUnsigned(ToLong(Pop(stack)), 32767));
                            break;
                        case CilCode.Conv_Ovf_U2_Un:
                            stack.Add(CheckedUnsigned(ToLong(Pop(stack)), 65535));
                            break;
                        case CilCode.Conv_Ovf_I4_Un:
                        case CilCode.Conv_Ovf_I_Un:
                            stack.Add(CheckedUnsigned(ToLong(Pop(stack)), int.MaxValue));
                            break;
                        case CilCode.Conv_Ovf_U4_Un:
                        case CilCode.Conv_Ovf_U_Un:
                            stack.Add(CheckedUnsigned(ToLong(Pop(stack)), uint.MaxValue));
                            break;
                        case CilCode.Conv_Ovf_I8_Un:
                        case CilCode.Conv_Ovf_U8_Un:
                            stack.Add(ToLong(Pop(stack)));
                            break;

                        case CilCode.Dup:
                        {
                            var v = Pop(stack);
                            stack.Add(v);
                            stack.Add(v);
                            break;
                        }
                        case CilCode.Pop:
                            Pop(stack);
                            break;

                        case CilCode.Box:
                            break;
                        case CilCode.Mkrefany:
                            stack.Add(new EmulatedTypedReference(Pop(stack), (ITypeDefOrRef)instr.Operand));
                            break;
                        case CilCode.Refanyval:
                        {
                            var typed = Pop(stack) as EmulatedTypedReference;
                            if (typed == null)
                                throw new EmulatorException("invalid typed reference");
                            if (typed.Type.FullName != ((ITypeDefOrRef)instr.Operand).FullName)
                                throw new EmulatorException("invalid typed reference");
                            stack.Add(typed.Address);
                            break;
                        }
                        case CilCode.Refanytype:
                        {
                            var typed = Pop(stack) as EmulatedTypedReference;
                            if (typed == null)
                                throw new EmulatorException("invalid typed reference");
                            stack.Add(new EmulatedOpaque("Type", typed.Type));
                            break;
                        }
                        case CilCode.Unbox_Any:
                        case CilCode.Unbox:
                            break;
                        case CilCode.Castclass:
                        case CilCode.Isinst:
                        {
                            if (instr.OpCode.Code != CilCode.Isinst) break;
                            if (stack.Count == 0) break;
                            var member = stack[stack.Count - 1] as EmulatedOpaque;
                            if (member == null) break;
                            if (member.Kind != "Member") break;
                            var want = (instr.Operand as ITypeDefOrRef)?.FullName;
                            if (want == null) break;
                            var p = member.Payload;
                            var im = p as IMethodDescriptor;
                            bool isCtor = im != null && (im.Name == ".ctor" || im.Name == ".cctor");
                            bool ok;
                            switch (want)
                            {
                                case "System.Reflection.ConstructorInfo":
                                    ok = isCtor;
                                    break;
                                case "System.Reflection.MethodInfo":
                                    ok = p is IMethodDescriptor && !isCtor;
                                    break;
                                case "System.Reflection.MethodBase":
                                    ok = p is IMethodDescriptor;
                                    break;
                                case "System.Reflection.FieldInfo":
                                    ok = p is IFieldDescriptor;
                                    break;
                                default:
                                    ok = true;
                                    break;
                            }
                            if (!ok)
                            {
                                Pop(stack);
                                stack.Add(null);
                            }
                            break;
                        }

                        case CilCode.Ldtoken:
                            if (instr.Operand is TypeDefinition)
                                stack.Add(new EmulatedOpaque("Type", instr.Operand));
                            else if (instr.Operand is ITypeDefOrRef)
                                stack.Add(new EmulatedOpaque("Type", ((ITypeDefOrRef)instr.Operand).FullName));
                            else
                                stack.Add(new EmulatedOpaque("Token", instr.Operand));
                            break;

                        case CilCode.Initobj:
                        {
                            var target = PtrIfNumber(Pop(stack));
                            var r = target as EmulatedRef;
                            if (r != null)
                                r.Set(0);
                            break;
                        }

                        case CilCode.Leave:
                        case CilCode.Leave_S:
                        {
                            stack.Clear();
                            int target = indexOfLabel(instr.Operand as ICilLabel);
                            int handler = FindFinally(body, index - 1, target);
                            if (handler >= 0)
                            {
                                pendingLeave.Push(target);
                                index = handler;
                            }
                            else
                            {
                                index = target;
                            }
                            break;
                        }
                        case CilCode.Endfinally:
                            if (pendingLeave.Count == 0)
                                throw new EmulatorException("endfinally with nothing to return to");
                            index = pendingLeave.Pop();
                            break;

                        case CilCode.Throw:
                        case CilCode.Rethrow:
                            throw new EmulatorException("the decrypter threw");

                        case CilCode.Sizeof:
                        {
                            var st = instr.Operand as ITypeDefOrRef;
                            int ssz = PrimSizeName(st?.FullName);
                            if (ssz == 0)
                                ssz = StructSize((st as TypeDefinition) ?? (st as TypeReference)?.ResolveTypeDef());
                            stack.Add(ssz > 0 ? ssz : 4);
                            break;
                        }

                        default:
                            throw new EmulatorException($"unsupported opcode {instr.OpCode.Mnemonic}");
                    }
                }
                catch (Exception ex) when (!(ex is OutOfMemoryException))
                {
                    throw new EmulatorException(
                        $"{ex.Message} [at {method.MetadataToken} #{index - 1} {instr.OpCode.Mnemonic}]");
                }
            }
        }

        private static object Pop(List<object> stack)
        {
            if (stack.Count == 0)
                throw new EmulatorException("stack underflow");
            var v = stack[stack.Count - 1];
            stack.RemoveAt(stack.Count - 1);
            return v;
        }

        private static TypeSignature ConcreteSignature(object[] args, TypeSignature signature)
        {
            object first = args.Length == 0 ? null : args[0];
            if (first is EmulatedRef)
                first = ((EmulatedRef)first).Get();
            var instantiation = (first as EmulatedInstance)?.Instantiation as GenericInstanceTypeSignature;
            var parameter = signature as GenericParameterSignature;
            if (parameter != null && instantiation != null && parameter.Index < instantiation.TypeArguments.Count)
                return instantiation.TypeArguments[parameter.Index];
            var generic = signature as GenericInstanceTypeSignature;
            if (generic != null)
                return new GenericInstanceTypeSignature(generic.GenericType, generic.IsValueType,
                    generic.TypeArguments.Select(signature => ConcreteSignature(args, signature)).ToArray());
            return signature;
        }

        private static int FindFinally(CilMethodBody body, int from, int target)
        {
            var instrs = body.Instructions;
            int best = -1;
            int bestSize = int.MaxValue;
            foreach (CilExceptionHandler handler in body.ExceptionHandlers)
            {
                if (handler.HandlerType != CilExceptionHandlerType.Finally)
                    continue;
                int tryStart = IndexOf(instrs, handler.TryStart);
                int tryEnd = IndexOf(instrs, handler.TryEnd);
                if (tryStart < 0 || tryEnd < 0 || from < tryStart || from >= tryEnd)
                    continue;
                if (target >= tryStart && target < tryEnd) continue;
                int size = tryEnd - tryStart;
                if (size < bestSize)
                {
                    bestSize = size;
                    best = IndexOf(instrs, handler.HandlerStart);
                }
            }
            return best;
        }

        private static int IndexOf(CilInstructionCollection instrs, ICilLabel label)
        {
            if (label == null) return -1;
            var il = label as CilInstructionLabel;
            if (il != null && il.Instruction != null)
            {
                for (int i = 0; i < instrs.Count; i++)
                {
                    if (ReferenceEquals(instrs[i], il.Instruction)) return i;
                }
            }
            for (int i = 0; i < instrs.Count; i++)
            {
                if (instrs[i].Offset == label.Offset) return i;
            }
            return instrs.Count;
        }

        private MethodDefinition ResolveVirtual(object instance, IMethodDescriptor declared)
        {
            var type = (instance as EmulatedInstance)?.Type;
            if (type == null || declared == null)
                return declared as MethodDefinition;
            for (var current = type; current != null; current = current.BaseType?.ResolveTypeDef())
            {
                foreach (MethodImplementation impl in current.MethodImplementations)
                {
                    var body = impl.Body as MethodDefinition;
                    if (body != null && body.CilMethodBody != null &&
                        SameSignature(impl.Declaration, declared))
                        return body;
                }
                foreach (MethodDefinition candidate in current.Methods)
                {
                    if (candidate.CilMethodBody != null && SameSignature(candidate, declared))
                        return candidate;
                }
            }
            return declared as MethodDefinition;
        }

        private static bool SameSignature(IMethodDescriptor candidate, IMethodDescriptor declared)
        {
            if (candidate == null || declared == null || candidate.Name != declared.Name)
                return false;
            var a = candidate.Signature;
            var b = declared.Signature;
            if (a == null || b == null || a.ParameterTypes.Count != b.ParameterTypes.Count)
                return false;

            if (a.ReturnType?.ElementType != b.ReturnType?.ElementType)
                return false;
            return UnderlyingName(a.ReturnType) == UnderlyingName(b.ReturnType);
        }

        private static string UnderlyingName(TypeSignature type)
        {
            var generic = type as GenericInstanceTypeSignature;
            if (generic != null)
                return generic.GenericType?.Name;
            return type?.Name;
        }

        private FieldDefinition ResolveField(CilInstruction instr)
        {
            var f = (instr.Operand as IFieldDescriptor).ResolveFieldDef();
            if (f == null)
                throw new EmulatorException("cannot resolve a field");
            if (f.IsStatic)
                EnsureInitialized(f.DeclaringType);
            return f;
        }

        private static object FieldOf(object target, FieldDefinition f)
        {
            var instance = target as EmulatedInstance;
            if (instance != null)
                return instance.Fields.TryGetValue(f, out object v) ? v : DefaultOf(f.Signature?.FieldType);
            var boxed = (target as EmulatedRef)?.Get() as EmulatedInstance;
            if (boxed != null)
                return boxed.Fields.TryGetValue(f, out object v2) ? v2 : DefaultOf(f.Signature?.FieldType);

            var p = target as EmulatedPointer;
            if (p != null)
            {
                int off = FieldByteOffset(f);
                int size = PrimSize(f.Signature?.FieldType);
                if (size > 0)
                {
                    long raw = p.Moved(off).Read(size);
                    return size <= 4 ? (object)(int)raw : raw;
                }
                return p.Moved(off);
            }
            throw new EmulatorException("ldfld on a value we don't model");
        }

        private static void SetFieldOf(object target, FieldDefinition f, object value)
        {
            var instance = target as EmulatedInstance;
            if (instance != null)
            {
                instance.Fields[f] = value;
                return;
            }
            var boxed = (target as EmulatedRef)?.Get() as EmulatedInstance;
            if (boxed != null)
            {
                boxed.Fields[f] = value;
                return;
            }
            var p = target as EmulatedPointer;
            if (p != null)
            {
                int off = FieldByteOffset(f);
                int size = PrimSize(f.Signature?.FieldType);
                if (size > 0 && !(value is EmulatedPointer) && !(value is EmulatedRef))
                    p.Moved(off).Write(size, System.Convert.ToInt64(value));
                return;
            }
            throw new EmulatorException("stfld on a value we don't model");
        }

        private static int StructSize(TypeDefinition t)
        {
            if (t == null) return 0;
            if (t.ClassLayout != null && t.ClassLayout.ClassSize > 0)
                return (int)t.ClassLayout.ClassSize;
            int max = 0;
            foreach (FieldDefinition fld in t.Fields)
            {
                if (fld.IsStatic) continue;
                int off = FieldByteOffset(fld);
                int sz = PrimSize(fld.Signature?.FieldType);
                if (sz == 0)
                    sz = StructSize(fld.Signature?.FieldType?.ResolveTypeDef());
                if (sz == 0)
                    sz = 4;
                if (off + sz > max)
                    max = off + sz;
            }
            return max;
        }

        private static int PrimSizeName(string full)
        {
            switch (full)
            {
                case "System.Byte":
                case "System.SByte":
                case "System.Boolean":
                    return 1;
                case "System.Int16":
                case "System.UInt16":
                case "System.Char":
                    return 2;
                case "System.Int32":
                case "System.UInt32":
                case "System.Single":
                    return 4;
                case "System.Int64":
                case "System.UInt64":
                case "System.Double":
                    return 8;
                case "System.IntPtr":
                case "System.UIntPtr":
                    return 4;
                default:
                    return 0;
            }
        }

        private static int PrimSize(TypeSignature t)
        {
            switch (t?.ElementType)
            {
                case ElementType.Boolean:
                case ElementType.I1:
                case ElementType.U1:
                    return 1;
                case ElementType.Char:
                case ElementType.I2:
                case ElementType.U2:
                    return 2;
                case ElementType.I4:
                case ElementType.U4:
                case ElementType.R4:
                    return 4;
                case ElementType.I8:
                case ElementType.U8:
                case ElementType.R8:
                    return 8;
                case ElementType.I:
                case ElementType.U:
                    return 4;
                default:
                    return 0;
            }
        }

        private static int FieldByteOffset(FieldDefinition f)
        {
            if (f.FieldOffset.HasValue)
                return f.FieldOffset.Value;
            int off = 0;
            foreach (FieldDefinition fld in f.DeclaringType.Fields)
            {
                if (fld.IsStatic) continue;
                if (Equals(fld, f)) return off;
                int s = PrimSize(fld.Signature?.FieldType);
                off += s > 0 ? s : 4;
            }
            return 0;
        }

        private static Array NewArray(ITypeDefOrRef elementType, int length)
        {
            switch (elementType?.FullName)
            {
                case "System.Byte":
                case "System.SByte":
                    return new byte[length];
                case "System.Char":
                case "System.UInt16":
                case "System.Int16":
                    return new object[length];
                case "System.Int32":
                case "System.UInt32":
                    return new int[length];
                case "System.Int64":
                case "System.UInt64":
                    return new long[length];
                default:
                    var td = (elementType as TypeDefinition) ?? (elementType as TypeReference)?.ResolveTypeDef();
                    if (td != null && td.IsValueType && !td.IsEnum)
                    {
                        var arr = new object[length];
                        for (int i = 0; i < length; i++)
                        {
                            arr[i] = new EmulatedInstance(td);
                        }
                        return arr;
                    }
                    return new object[length];
            }
        }

        private static object GetElement(Array array, int index, CilCode code)
        {
            if (array is byte[])
                return code == CilCode.Ldelem_I1 ? (int)(sbyte)((byte[])array)[index] : (int)((byte[])array)[index];
            if (array is int[])
                return ((int[])array)[index];
            if (array is long[])
                return ((long[])array)[index];
            return array.GetValue(index);
        }

        private static void SetElement(Array array, int index, object value)
        {
            if (array is byte[])
                ((byte[])array)[index] = (byte)ToInt(value);
            else if (array is int[])
                ((int[])array)[index] = ToInt(value);
            else if (array is long[])
                ((long[])array)[index] = ToLong(value);
            else
            {
                array.SetValue(value, index);
            }
        }

        private static object CheckedRange(long value, long low, long high)
        {
            if (value < low || value > high)
                throw new EmulatorException($"overflow converting {value} to [{low}, {high}]");
            return (int)value;
        }

        private static object CheckedUnsigned(long value, long high)
        {
            ulong unsigned = unchecked((ulong)value);
            if (unsigned > (ulong)high)
                throw new EmulatorException($"overflow converting unsigned {unsigned} to [0,{high}]");
            return (int)unsigned;
        }

        private static object DerefIfRef(object value)
        {
            var r = value as EmulatedRef;
            return r != null ? r.Get() : value;
        }

        private static long ReadAt(object at, int width)
        {
            var p = at as EmulatedPointer;
            return p != null ? p.Read(width) : ToLong(DerefGet(at));
        }

        private static object DerefGet(object value)
        {
            var r = value as EmulatedRef;
            if (r != null)
                return r.Get();
            throw new EmulatorException("expected a reference");
        }

        private static int ArgIndex(CilInstruction instr, MethodDefinition method, int available)
        {
            int index;
            switch (instr.OpCode.Code)
            {
                case CilCode.Ldarg_0:
                    index = 0;
                    break;
                case CilCode.Ldarg_1:
                    index = 1;
                    break;
                case CilCode.Ldarg_2:
                    index = 2;
                    break;
                case CilCode.Ldarg_3:
                    index = 3;
                    break;
                default:
                    var p = instr.Operand as AsmResolver.DotNet.Collections.Parameter;
                    if (p != null)
                        index = p.MethodSignatureIndex;
                    else
                        index = ToInt(instr.Operand);
                    break;
            }
            if (index < 0 || index >= available)
            {
                throw new EmulatorException(
                        $"argument {index} of {available} (hasThis={method.Signature?.HasThis}, " +
                        $"params={method.Signature?.ParameterTypes.Count})");
            }
            return index;
        }

        private static int LocalIndex(CilInstruction instr)
        {
            switch (instr.OpCode.Code)
            {
                case CilCode.Ldloc_0:
                case CilCode.Stloc_0:
                    return 0;
                case CilCode.Ldloc_1:
                case CilCode.Stloc_1:
                    return 1;
                case CilCode.Ldloc_2:
                case CilCode.Stloc_2:
                    return 2;
                case CilCode.Ldloc_3:
                case CilCode.Stloc_3:
                    return 3;
            }
            var local = instr.Operand as CilLocalVariable;
            if (local != null)
                return local.Index;
            return ToInt(instr.Operand);
        }

        private static int ToInt(object v)
        {
            var box = v as EmulatedBox;
            if (box != null)
                return ToInt(box.Value);
            if (v is int) return (int)v;
            if (v is long)
                return (int)(long)v;
            if (v is byte)
                return (byte)v;
            if (v is sbyte)
                return (sbyte)v;
            if (v is short)
                return (short)v;
            if (v is ushort)
                return (ushort)v;
            if (v is uint)
                return (int)(uint)v;
            if (v is ulong)
                return (int)(ulong)v;
            if (v is bool)
                return (bool)v ? 1 : 0;
            if (v is char)
                return (char)v;
            if (v is double)
                return (int)(double)v;
            if (v is float)
                return (int)(float)v;
            if (v == null) return 0;
            throw new EmulatorException($"not an integer: {v.GetType().Name}");
        }

        private static long ToLong(object v)
        {
            var box = v as EmulatedBox;
            if (box != null)
                return ToLong(box.Value);
            if (v is long)
                return (long)v;
            if (v is int) return (int)v;
            if (v == null) return 0;
            if (v is double)
                return (long)(double)v;
            if (v is float)
                return (long)(float)v;
            return ToInt(v);
        }

        private static double ToDouble(object v)
        {
            var box = v as EmulatedBox;
            if (box != null)
                return ToDouble(box.Value);
            if (v is double)
                return (double)v;
            if (v is float)
                return (float)v;
            if (v is long)
                return (long)v;
            if (v is int) return (int)v;
            if (v == null) return 0;
            return ToInt(v);
        }

        private static bool IsTrue(object v)
        {
            if (v == null) return false;
            if (v is int)
                return ((int)v) != 0;
            if (v is long)
                return ((long)v) != 0;
            var s = v as string;
            if (s != null)
                return s.Length >= 0;
            return true;
        }

        private static object Narrow(object v, TypeSignature t)
        {
            if (t == null || v == null || v is EmulatedRef || v is EmulatedPointer || v is EmulatedInstance ||
                    v is EmulatedOpaque)
                return v;
            switch (t.ElementType)
            {
                case ElementType.I1:
                    return (int)(sbyte)ToInt(v);
                case ElementType.U1:
                case ElementType.Boolean:
                    return (int)(byte)ToInt(v);
                case ElementType.I2:
                    return (int)(short)ToInt(v);
                case ElementType.U2:
                case ElementType.Char:
                    return (int)(ushort)ToInt(v);
                default:
                    return v;
            }
        }

        private static bool IsReference(object value)
        {
            return value == null || value is EmulatedBox || value is EmulatedInstance || value is EmulatedOpaque ||
                value is Array || value is string || value is EmulatedRef;
        }

        private static bool CompareEqual(object b, object a)
        {
            bool aRef = IsReference(a);
            bool bRef = IsReference(b);
            if (aRef || bRef)
            {
                if (a is EmulatedOpaque || b is EmulatedOpaque)
                    return SameOpaque(a, b);
                return ReferenceEquals(a, b);
            }
            if (a is double || b is double || a is float || b is float)
                return ToDouble(a) == ToDouble(b);
            return ToLong(a) == ToLong(b);
        }

        private static int Compare(object a, object b)
        {
            if (a is double || b is double || a is float || b is float)
                return ToDouble(a).CompareTo(ToDouble(b));
            return ToLong(a).CompareTo(ToLong(b));
        }

        private static int CompareUn(object a, object b)
        {
            if (a == null || b == null || a is EmulatedBox || b is EmulatedBox || a is EmulatedInstance ||
                    b is EmulatedInstance ||
                a is EmulatedOpaque || b is EmulatedOpaque || a is Array || b is Array || a is string || b is string)
                return CompareEqual(b, a) ? 0 : 1;
            if (a is double || b is double || a is float || b is float)
                return ToDouble(a).CompareTo(ToDouble(b));
            if (a is long || b is long)
                return ((ulong)ToLong(a)).CompareTo((ulong)ToLong(b));
            return ((uint)ToInt(a)).CompareTo((uint)ToInt(b));
        }

        private static object CheckedArith(object top, object under, char op, bool unsigned)
        {
            bool wide = under is long || top is long;
            try
            {
                if (unsigned)
                {
                    ulong x = unchecked((ulong)ToLong(under)), y = unchecked((ulong)ToLong(top));
                    if (!wide)
                    {
                        uint a = unchecked((uint)x), b = unchecked((uint)y);
                        switch (op)
                        {
                            case '+':
                                return unchecked((int)checked(a + b));
                            case '-':
                                return unchecked((int)checked(a - b));
                            case '*':
                                return unchecked((int)checked(a * b));
                        }
                    }
                    switch (op)
                    {
                        case '+':
                            return unchecked((long)checked(x + y));
                        case '-':
                            return unchecked((long)checked(x - y));
                        case '*':
                            return unchecked((long)checked(x * y));
                    }
                }
                else if (wide)
                {
                    long x = ToLong(under), y = ToLong(top);
                    switch (op)
                    {
                        case '+':
                            return checked(x + y);
                        case '-':
                            return checked(x - y);
                        case '*':
                            return checked(x * y);
                    }
                }
                else
                {
                    int x = ToInt(under), y = ToInt(top);
                    switch (op)
                    {
                        case '+':
                            return checked(x + y);
                        case '-':
                            return checked(x - y);
                        case '*':
                            return checked(x * y);
                    }
                }
            }
            catch (OverflowException)
            {
                throw new EmulatorException($"overflow in a checked '{op}'");
            }
            return Arith(top, under, op);
        }

        private static object Arith(object top, object under, char op)
        {
            var pointer = under as EmulatedPointer;
            if (pointer != null)
            {
                if (op == '+')
                    return pointer.Moved(ToLong(top));
                if (op == '-')
                {
                    var other = top as EmulatedPointer;
                    return other != null
                            ? (object)(long)(pointer.Offset - other.Offset)
                            : pointer.Moved(-ToLong(top));
                }
            }
            var moved = top as EmulatedPointer;
            if (moved != null && op == '+')
                return moved.Moved(ToLong(under));

            var masked = under as EmulatedPointer;
            if (op == '&' && masked != null && !(top is EmulatedPointer) && (ToLong(top) & 0xFFFFFFFF) == 0xFFFFFFFF)
                return masked;
            var masked2 = top as EmulatedPointer;
            if (op == '&' && masked2 != null && !(under is EmulatedPointer) && (ToLong(under) & 0xFFFFFFFF) == 0xFFFFFFFF)
                return masked2;

            if (under is long || top is long)
            {
                long x = ToLong(under), y = ToLong(top);
                switch (op)
                {
                    case '+':
                        return unchecked(x + y);
                    case '-':
                        return unchecked(x - y);
                    case '*':
                        return unchecked(x * y);
                    case '/':
                        if (y == 0)
                            throw new EmulatorException("divide by zero");
                        return x / y;
                    case 'd':
                        if (y == 0)
                            throw new EmulatorException("divide by zero");
                        return (long)((ulong)x / (ulong)y);
                    case '%':
                        if (y == 0)
                            throw new EmulatorException("divide by zero");
                        return x % y;
                    case 'r':
                        if (y == 0)
                            throw new EmulatorException("divide by zero");
                        return (long)((ulong)x % (ulong)y);
                    case '&':
                        return x & y;
                    case '|':
                        return x | y;
                    case '^':
                        return x ^ y;
                }
            }
            if (under is double || top is double || under is float || top is float)
            {
                double x = ToDouble(under), y = ToDouble(top);
                switch (op)
                {
                    case '+':
                        return x + y;
                    case '-':
                        return x - y;
                    case '*':
                        return x * y;
                    case '/':
                        return x / y;
                    case '%':
                        return x % y;
                }
            }
            int a = ToInt(under), b = ToInt(top);
            switch (op)
            {
                case '+':
                    return unchecked(a + b);
                case '-':
                    return unchecked(a - b);
                case '*':
                    return unchecked(a * b);
                case '/':
                    if (b == 0)
                        throw new EmulatorException("divide by zero");
                    return a / b;
                case 'd':
                    if (b == 0)
                        throw new EmulatorException("divide by zero");
                    return (int)((uint)a / (uint)b);
                case '%':
                    if (b == 0)
                        throw new EmulatorException("divide by zero");
                    return a % b;
                case 'r':
                    if (b == 0)
                        throw new EmulatorException("divide by zero");
                    return (int)((uint)a % (uint)b);
                case '&':
                    return a & b;
                case '|':
                    return a | b;
                case '^':
                    return a ^ b;
            }
            throw new EmulatorException("bad arithmetic op");
        }
    }
}
