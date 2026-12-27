using AsmResolver.PE.DotNet.Cil;

namespace Unrika.Il
{
    internal static class Arithmetic
    {
        public static int? Unary(CilCode code, int value)
        {
            switch (code)
            {
                case CilCode.Neg:
                    return unchecked(-value);
                case CilCode.Not:
                    return ~value;
                case CilCode.Conv_I1:
                    return (sbyte)value;
                case CilCode.Conv_I2:
                    return (short)value;
                case CilCode.Conv_U1:
                    return (byte)value;
                case CilCode.Conv_U2:
                    return (ushort)value;
                case CilCode.Conv_I4:
                case CilCode.Conv_U4:
                    return value;
                default:
                    return null;
            }
        }

        public static int? Binary(CilCode code, int a, int b)
        {
            unchecked
            {
                switch (code)
                {
                    case CilCode.Add:
                        return a + b;
                    case CilCode.Sub:
                        return a - b;
                    case CilCode.Mul:
                        return a * b;
                    case CilCode.And:
                        return a & b;
                    case CilCode.Or:
                        return a | b;
                    case CilCode.Xor:
                        return a ^ b;
                    case CilCode.Ceq:
                        return a == b ? 1 : 0;
                    case CilCode.Cgt:
                        return a > b ? 1 : 0;
                    case CilCode.Cgt_Un:
                        return (uint)a > (uint)b ? 1 : 0;
                    case CilCode.Clt:
                        return a < b ? 1 : 0;
                    case CilCode.Clt_Un:
                        return (uint)a < (uint)b ? 1 : 0;
                }

                // The JIT masks shift counts, and the obfuscator counts on it.
                switch (code)
                {
                    case CilCode.Shl:
                        return a << b;
                    case CilCode.Shr:
                        return a >> b;
                    case CilCode.Shr_Un:
                        return (int)((uint)a >> b);
                }
                if (b != 0)
                {
                    bool overflows = a == int.MinValue && b == -1;
                    switch (code)
                    {
                        case CilCode.Div:
                            if (!overflows) return a / b;
                            break;
                        case CilCode.Rem:
                            if (!overflows) return a % b;
                            break;
                        case CilCode.Div_Un:
                            return (int)((uint)a / (uint)b);
                        case CilCode.Rem_Un:
                            return (int)((uint)a % (uint)b);
                    }
                }
                return null;
            }
        }

        public static bool? Taken(CilCode code, int a, int b)
        {
            switch (code)
            {
                case CilCode.Brtrue:
                    return a != 0;
                case CilCode.Brfalse:
                    return a == 0;
                case CilCode.Beq:
                    return a == b;
                case CilCode.Bne_Un:
                    return a != b;
                case CilCode.Bgt:
                    return a > b;
                case CilCode.Bge:
                    return a >= b;
                case CilCode.Blt:
                    return a < b;
                case CilCode.Ble:
                    return a <= b;
                case CilCode.Bgt_Un:
                    return (uint)a > (uint)b;
                case CilCode.Bge_Un:
                    return (uint)a >= (uint)b;
                case CilCode.Blt_Un:
                    return (uint)a < (uint)b;
                case CilCode.Ble_Un:
                    return (uint)a <= (uint)b;
                default:
                    return null;
            }
        }
    }
}
