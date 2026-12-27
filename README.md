# Unrika

Deobfuscate and Devirtualize Rika .NET Obfuscator

| Protection | What Unrika does |
|---|---|
| Virtualization | decrypts the virtual code and translates it back to IL, exception handlers included |
| Fused opcodes | splits the opcodes made for one file back into ordinary ones |
| Virtualized opcodes | restores the parts of the interpreter that are virtualized themselves |
| Control flow | unflattens state machines, folds constants, drops dead code |
| Hidden strings | puts strings that are built character by character back |
| Integrity check | removes it |
| The runtime itself | removes its types once nothing uses them |
| Renaming | gives obfuscated names readable ones; the originals are not recoverable |

## Use

    Unrika <file>

Or drag a file onto `Unrika.exe`. The result is written next to it as `<name>-clean<ext>`.

- `--keep-names` leaves obfuscated names as they are
- `-v` prints more



## Build

    dotnet publish src/Unrika -c Release -o Release

Needs the .NET 8 SDK or later.

## Layout

- `Rika/`: one file per protection; `Deobfuscator.cs` is the order they are undone in
- `Rika/Vm/`: decrypting and reading the virtual code, working out what each opcode does, and writing IL
- `Emulation/`: the IL interpreter
- `Il/`: the block graph and the optimizer every method goes through

Built on [AsmResolver](https://github.com/Washi1337/AsmResolver).
