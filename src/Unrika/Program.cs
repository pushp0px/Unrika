using System;
using System.IO;
using AsmResolver.DotNet;
using Unrika.Rika;

namespace Unrika
{
    public class Program
    {
        public static bool KeepNames { get; private set; }

        public static int Main(string[] args)
        {
            string path = null;
            foreach (string arg in args)
            {
                if (arg == "--keep-names")
                    KeepNames = true;
                else if (arg == "-v")
                    Log.IsVerbose = true;
                else
                    path = arg;
            }
            if (path == null)
            {
                Console.Write("Path: ");
                path = Console.ReadLine();
            }
            path = path?.Trim().Trim('"');
            if (!File.Exists(path))
            {
                Log.Warn("Usage: Unrika <file> [--keep-names] [-v]");
                return 1;
            }

            try
            {
                return Clean(path) ? 0 : 1;
            }
            catch (Exception ex)
            {
                Log.Warn("{0}", Log.IsVerbose ? ex.ToString() : ex.Message);
                return 1;
            }
        }

        public static bool Clean(string path)
        {
            byte[] file = File.ReadAllBytes(path);
            var deobfuscator = new Deobfuscator(file, path, KeepNames);
            ModuleDefinition module = deobfuscator.Run();
            if (module == null)
            {
                Log.Warn("This file is not protected by Rika .NET Obfuscator");
                return false;
            }

            string name = Path.GetFileNameWithoutExtension(path) + "-clean" + Path.GetExtension(path);
            string output = Path.Combine(Path.GetDirectoryName(Path.GetFullPath(path)), name);
            module.Write(output);
            Log.Info("Saved {0}", output);
            return true;
        }
    }
}
