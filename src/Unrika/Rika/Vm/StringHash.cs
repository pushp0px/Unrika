using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Unrika.Rika.Vm
{
    // A string the program compares with may only be known by its hash, so what computes it has to stay in the program.
    internal class StringHash
    {
        private readonly ModuleDefinition module;
        private readonly CorLibTypeFactory corLib;
        private MethodDefinition contains;

        public TypeDefinition Holder { get; private set; }

        public StringHash(ModuleDefinition module)
        {
            this.module = module;
            corLib = module.CorLibTypeFactory;
        }

        public MethodDefinition Compute(MethodDefinition original)
        {
            if (Holder == null)
            {
                Holder = new TypeDefinition(null, "StringHash", TypeAttributes.Abstract | TypeAttributes.Sealed,
                    corLib.Object.Type);
                module.TopLevelTypes.Add(Holder);
                original.DeclaringType.Methods.Remove(original);
                original.Name = "Compute";
                Holder.Methods.Add(original);
            }
            return original;
        }

        // Is any part of the text that is as long as the lost string equal to it?
        public MethodDefinition Contains(MethodDefinition original)
        {
            var compute = Compute(original);
            if (contains != null) return contains;
            contains = new MethodDefinition("Contains", MethodAttributes.Assembly | MethodAttributes.Static,
                MethodSignature.CreateStatic(corLib.Boolean, new TypeSignature[] { corLib.String, corLib.Double, corLib.Int32 }));
            Holder.Methods.Add(contains);

            var body = new CilMethodBody { InitializeLocals = true };
            contains.CilMethodBody = body;
            var start = new CilLocalVariable(corLib.Int32);
            body.LocalVariables.Add(start);
            var length = new MemberReference(corLib.String.Type, "get_Length", MethodSignature.CreateInstance(corLib.Int32));
            var substring = new MemberReference(corLib.String.Type, "Substring",
                MethodSignature.CreateInstance(corLib.String, new TypeSignature[] { corLib.Int32, corLib.Int32 }));

            var next = new CilInstruction(CilOpCodes.Ldloc, start);
            var check = new CilInstruction(CilOpCodes.Ldloc, start);
            var code = body.Instructions;
            code.Add(CilOpCodes.Br, check.CreateLabel());
            var again = code.Add(CilOpCodes.Ldarg_0);
            code.Add(CilOpCodes.Ldloc, start);
            code.Add(CilOpCodes.Ldarg_2);
            code.Add(CilOpCodes.Callvirt, substring);
            code.Add(CilOpCodes.Call, compute);
            code.Add(CilOpCodes.Ldarg_1);
            code.Add(CilOpCodes.Bne_Un, next.CreateLabel());
            code.Add(CilOpCodes.Ldc_I4_1);
            code.Add(CilOpCodes.Ret);
            code.Add(next);
            code.Add(CilOpCodes.Ldc_I4_1);
            code.Add(CilOpCodes.Add);
            code.Add(CilOpCodes.Stloc, start);
            code.Add(check);
            code.Add(CilOpCodes.Ldarg_0);
            code.Add(CilOpCodes.Callvirt, length);
            code.Add(CilOpCodes.Ldarg_2);
            code.Add(CilOpCodes.Sub);
            code.Add(CilOpCodes.Ble, again.CreateLabel());
            code.Add(CilOpCodes.Ldc_I4_0);
            code.Add(CilOpCodes.Ret);
            return contains;
        }
    }
}
