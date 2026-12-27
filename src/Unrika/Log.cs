using System;

namespace Unrika
{
    public static class Log
    {
        public static bool IsVerbose { get; set; }

        public static void Info(string format, params object[] args)
        {
            Console.WriteLine("[+] " + format, args);
        }

        public static void Warn(string format, params object[] args)
        {
            Console.WriteLine("[!] " + format, args);
        }

        public static void Verbose(string format, params object[] args)
        {
            if (IsVerbose)
                Console.WriteLine("    " + format, args);
        }
    }
}
