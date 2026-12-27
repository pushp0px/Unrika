using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Unrika.Il;

namespace Unrika.Rika
{
    // Strings that are built one character at a time.
    internal static class HiddenStrings
    {
        public static int Restore(MethodDefinition method)
        {
            var body = method.CilMethodBody;
            var graph = BlockGraph.Read(body);
            if (graph == null) return 0;
            int restored = 0;
            foreach (Block block in graph.Blocks)
            {
                for (int i = 1; i < block.Code.Count; i++)
                {
                    if (block.Code[i].OpCode.Code == CilCode.Newarr && block.Code[i - 1].IsLdcI4() && Read(block.Code, i))
                        restored++;
                }
            }
            if (restored == 0) return 0;
            graph.Write();
            new Cleaner().Clean(method);
            return restored;
        }

        private static bool Loads(CilInstruction instruction, object array)
        {
            return array == null ? instruction.OpCode.Code == CilCode.Dup
                : instruction.OpCode.Code == CilCode.Ldloc && instruction.Operand == array;
        }

        private static bool Read(List<CilInstruction> code, int start)
        {
            if ((code[start].Operand as ITypeDefOrRef)?.FullName != "System.Char") return false;
            var text = new char[code[start - 1].GetLdcI4Constant()];
            int at = start + 1;
            object array = null;
            if (at + 1 < code.Count && code[at].OpCode.Code == CilCode.Dup && code[at + 1].OpCode.Code == CilCode.Stloc)
            {
                array = code[at + 1].Operand;
                at += 2;
            }
            for (int written = 0; written < text.Length; written++, at += 4)
            {
                if (at + 3 >= code.Count || !Loads(code[at], array) || !code[at + 1].IsLdcI4() ||
                        !code[at + 2].IsLdcI4() || code[at + 3].OpCode.Code != CilCode.Stelem_I2)
                    return false;
                int index = code[at + 1].GetLdcI4Constant();
                if (index < 0 || index >= text.Length) return false;
                text[index] = (char)code[at + 2].GetLdcI4Constant();
            }
            if (at >= code.Count || code[at].OpCode.Code != CilCode.Newobj ||
                    (code[at].Operand as IMethodDescriptor)?.DeclaringType?.FullName != "System.String")
                return false;
            code.RemoveRange(start, at - start + 1);
            code[start - 1] = new CilInstruction(CilOpCodes.Ldstr, new string(text));
            return true;
        }
    }
}
