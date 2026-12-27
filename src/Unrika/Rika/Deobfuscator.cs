using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.File;
using Unrika.Il;
using Unrika.Rika.Vm;

namespace Unrika.Rika
{
    internal class Deobfuscator
    {
        private const string Mark = "<Rika>";

        private readonly ModuleDefinition module;
        private readonly byte[] file;
        private readonly bool keepNames;

        private readonly HashSet<TypeDefinition> protection = new HashSet<TypeDefinition>();
        private readonly HashSet<TypeDefinition> program = new HashSet<TypeDefinition>();

        private VmRuntime vm;
        private VmReader reader;
        private VmLifter lifter;
        private VmWriter writer;

        public Deobfuscator(byte[] file, string path, bool keepNames)
        {
            this.file = file;
            this.keepNames = keepNames;
            module = ModuleDefinition.FromBytes(file, new AsmResolver.DotNet.Serialized.ModuleReaderParameters(
                Path.GetDirectoryName(Path.GetFullPath(path)), AsmResolver.EmptyErrorListener.Instance));
        }

        private List<MethodDefinition> Methods
        {
            get { return module.GetAllTypes().SelectMany(t => t.Methods).Where(m => m.CilMethodBody != null).ToList(); }
        }

        public ModuleDefinition Run()
        {
            // The virtual machine is flattened too, and is only recognised once it has been cleaned.
            CleanAll(Methods);
            vm = VmRuntime.Find(module, PEFile.FromBytes(file));
            if (vm == null) return null;
            Log.Info("Found Rika .NET Obfuscator: {0} virtual opcodes, {1} bytes of virtual code",
                vm.Opcodes.Count, vm.Code.Length);

            Devirtualize();
            RemoveProtection();
            CleanAll(Methods.Where(m => program.Contains(m.DeclaringType)));
            if (!keepNames)
                Renamer.Rename(module);
            return module;
        }

        private static void CleanAll(IEnumerable<MethodDefinition> methods)
        {
            int strings = 0;
            foreach (MethodDefinition method in methods)
            {
                try
                {
                    new Cleaner().Clean(method);
                    strings += HiddenStrings.Restore(method);
                }
                catch (Exception ex)
                {
                    Log.Warn("{0} could not be cleaned: {1}", method.FullName, ex.Message);
                }
            }
            if (strings != 0)
                Log.Verbose("Put back {0} hidden string(s)", strings);
        }

        private void Devirtualize()
        {
            reader = new VmReader(module, vm);
            lifter = new VmLifter(vm, reader);
            writer = new VmWriter(module);

            // Some opcodes are virtualized themselves, so they come first.
            foreach (string key in vm.OwnMethods.Where(k => k != null))
            {
                Restore(key);
            }

            var stubs = Methods.Where(IsStub).ToList();
            var starters = Methods.Where(m => m.DeclaringType.IsModuleType || m.DeclaringType == vm.Host)
                .SelectMany(m => m.CilMethodBody.Instructions).Select(i => i.Operand).OfType<MethodDefinition>().ToHashSet();
            protection.UnionWith(starters.Where(m => Renamer.IsSymbols(m.DeclaringType.Name)).Select(m => m.DeclaringType));
            stubs.RemoveAll(starters.Contains);
            int restored = 0;
            foreach (MethodDefinition stub in stubs)
            {
                program.Add(stub.DeclaringType);
                string key = stub.CilMethodBody.Instructions.Select(i => i.Operand).OfType<string>().First();
                if (Restore(key))
                    restored++;
            }
            if (writer.Hashes.Holder != null)
            {
                program.Add(writer.Hashes.Holder);
                Log.Info("Some strings survive only as a hash: see StringHash");
            }
            Log.Info("Devirtualized {0} of {1} method(s)", restored, stubs.Count);
            if (restored != stubs.Count)
                Log.Warn("The others will fail if they are called: the code they need is not in the new file");
        }

        private bool IsStub(MethodDefinition method)
        {
            var code = method.CilMethodBody.Instructions;
            return code.Any(i => i.OpCode.Code == CilCode.Call && i.Operand == vm.Entry) && code.Any(i => i.Operand is string);
        }

        private bool Restore(string key)
        {
            VmMethod method = null;
            try
            {
                method = reader.Read(key);
                method.Method.CilMethodBody = writer.Write(method, method.Handlers.Select(lifter.Lift).ToList());
                CleanAll(new[] { method.Method });
                return true;
            }
            catch (Exception ex) when (!(ex is OutOfMemoryException))
            {
                Log.Warn("{0} stays virtualized: {1}", method?.Method?.FullName ?? key, Log.IsVerbose ? ex.ToString() : ex.Message);
                return false;
            }
        }

        private void RemoveProtection()
        {
            var interpreter = new HashSet<TypeDefinition>
            {
                vm.Entry.DeclaringType, vm.Host, vm.Handler, vm.Context, vm.Reader, vm.Resolver, vm.Stack, vm.Value,
            };
            protection.UnionWith(interpreter);
            program.ExceptWith(protection);

            var start = module.GetModuleType()?.GetStaticConstructor();
            if (start?.CilMethodBody != null)
            {
                foreach (CilInstruction call in start.CilMethodBody.Instructions)
                {
                    var called = call.Operand as MethodDefinition;
                    if (called != null && protection.Contains(called.DeclaringType) && called.Signature.ParameterTypes.Count == 0)
                        call.ReplaceWithNop();
                }
                new Cleaner().Clean(start);
                if (start.CilMethodBody.Instructions.Count == 1)
                    start.DeclaringType.Methods.Remove(start);
            }
            RemoveMark(module.CustomAttributes);
            if (module.Assembly != null)
                RemoveMark(module.Assembly.CustomAttributes);

            // The opcodes the program does not use leave dead code behind, but only the runtime has names like %$@#%?>/.
            var suspects = Leftovers.Suspects(module, protection, interpreter, program, new HashSet<TypeDefinition>());
            var dead = module.TopLevelTypes.Where(t => !program.Contains(t) && !t.IsModuleType &&
                (Renamer.IsSymbols(t.Name) || t.Name == Mark || t.Fields.Any(f => f.HasFieldRva))).ToList();
            suspects.UnionWith(dead.Concat(dead.SelectMany(t => t.NestedTypes)));
            Leftovers.Remove(module, suspects);
        }

        private static void RemoveMark(IList<CustomAttribute> attributes)
        {
            foreach (CustomAttribute attribute in attributes.Where(a => a.Constructor?.DeclaringType?.Name == Mark).ToList())
            {
                attributes.Remove(attribute);
            }
        }
    }
}
