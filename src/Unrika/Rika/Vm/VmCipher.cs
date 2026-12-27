using System;
using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text;

namespace Unrika.Rika.Vm
{
    // The virtual machine's code is encrypted with Ascon-128 and then with ChaCha20, both keyed from one string.
    internal static class VmCipher
    {
        private const int Rounds = 12;
        private const ulong Iv = 0x80400C0600000000;

        public static byte[] Decrypt(byte[] data, string key)
        {
            var text = Encoding.UTF8.GetBytes(key);
            var nonce = MD5.HashData(Encoding.UTF8.GetBytes(Hash(key)));
            var plain = (byte[])data.Clone();
            ChaCha(plain, SHA256.HashData(text), nonce);
            return Ascon(plain, MD5.HashData(text), nonce);
        }

        public static string Hash(string text)
        {
            uint hash = 5381;
            foreach (byte b in Encoding.UTF8.GetBytes(text))
            {
                hash = unchecked(hash * 33) ^ b;
            }
            return hash.ToString("x8");
        }

        private static void ChaCha(byte[] data, byte[] key, byte[] nonce)
        {
            var state = new uint[16];
            state[0] = 0x61707865;
            state[1] = 0x3320646E;
            state[2] = 0x79622D32;
            state[3] = 0x6B206574;
            for (int i = 0; i < 8; i++)
            {
                state[4 + i] = BitConverter.ToUInt32(key, i * 4);
            }
            for (int i = 0; i < 3; i++)
            {
                state[13 + i] = BitConverter.ToUInt32(nonce, i * 4);
            }
            for (int at = 0; at < data.Length; at += 64, state[12]++)
            {
                var block = (uint[])state.Clone();
                for (int round = 0; round < 10; round++)
                {
                    for (int i = 0; i < 4; i++)
                    {
                        Quarter(block, i, 4 + i, 8 + i, 12 + i);
                    }
                    for (int i = 0; i < 4; i++)
                    {
                        Quarter(block, i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4);
                    }
                }
                for (int i = 0; i < 64 && at + i < data.Length; i++)
                {
                    data[at + i] ^= (byte)(unchecked(block[i / 4] + state[i / 4]) >> i % 4 * 8);
                }
            }
        }

        private static void Quarter(uint[] x, int a, int b, int c, int d)
        {
            unchecked
            {
                x[a] += x[b];
                x[d] = uint.RotateLeft(x[d] ^ x[a], 16);
                x[c] += x[d];
                x[b] = uint.RotateLeft(x[b] ^ x[c], 12);
                x[a] += x[b];
                x[d] = uint.RotateLeft(x[d] ^ x[a], 8);
                x[c] += x[d];
                x[b] = uint.RotateLeft(x[b] ^ x[c], 7);
            }
        }

        private static byte[] Ascon(byte[] data, byte[] key, byte[] nonce)
        {
            ulong key0 = BinaryPrimitives.ReadUInt64BigEndian(key), key1 = BinaryPrimitives.ReadUInt64BigEndian(key.AsSpan(8));
            var x = new ulong[]
            {
                Iv, key0, key1, BinaryPrimitives.ReadUInt64BigEndian(nonce), BinaryPrimitives.ReadUInt64BigEndian(nonce.AsSpan(8)),
            };
            Permute(x);
            x[3] ^= key0;
            x[4] ^= key1;

            var plain = new byte[data.Length];
            var block = new byte[8];
            for (int at = 0; at < data.Length; at += 8)
            {
                int count = Math.Min(8, data.Length - at);
                Array.Clear(block, 0, 8);
                Array.Copy(data, at, block, 0, count);
                ulong cipher = BinaryPrimitives.ReadUInt64BigEndian(block);
                BinaryPrimitives.WriteUInt64BigEndian(block, x[0] ^ cipher);
                Array.Copy(block, 0, plain, at, count);
                x[0] = cipher;
                Permute(x);
            }
            return plain;
        }

        // Not quite the standard: the round constant is the number of the round.
        private static void Permute(ulong[] x)
        {
            for (int round = Rounds; round >= 1; round--)
            {
                x[2] ^= (ulong)round;
                x[0] ^= x[4];
                x[4] ^= x[3];
                x[2] ^= x[1];
                var s = (ulong[])x.Clone();
                for (int i = 0; i < 5; i++)
                {
                    x[i] = s[i] ^ ~s[(i + 1) % 5] & s[(i + 2) % 5];
                }
                x[0] ^= ulong.RotateRight(x[0], 19) ^ ulong.RotateRight(x[0], 28);
                x[1] ^= ulong.RotateRight(x[1], 61) ^ ulong.RotateRight(x[1], 39);
                x[2] ^= ulong.RotateRight(x[2], 1) ^ ulong.RotateRight(x[2], 6);
                x[3] ^= ulong.RotateRight(x[3], 10) ^ ulong.RotateRight(x[3], 17);
                x[4] ^= ulong.RotateRight(x[4], 7) ^ ulong.RotateRight(x[4], 41);
            }
        }
    }
}
