"""Run on a split release build. Mutate only in-memory copies of its linked code."""
import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from struct import pack_into
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import viz_guard as guard


def rejected(label, run, expected):
    with redirect_stdout(StringIO()):
        try:
            run()
        except ValueError as exc:
            if expected not in str(exc):
                raise
        else:
            raise AssertionError(f'accepted {label}')
    print('PASS rejected', label)


def mach_checks(out_path, off_path, frozen, metal):
    out, off = guard.executable(out_path), guard.executable(off_path)
    objects = guard.archive(frozen)
    hot = guard.METAL_HOT if metal else guard.HOT
    symbols = guard.names(out_path, out, hot)
    symbol = next(symbols[name] for name in symbols if guard.instance(name, hot[0]))
    _, code, rel = guard.prelink(objects, symbol)
    pc, linked = off.span(symbol)
    start = off.text.offset + pc - off.text.address
    off.data = bytearray(off.data)

    def check():
        guard.compare(symbol, out, off, objects, {})

    def bad(label, at, new, reason):
        old = guard.word(linked, at)
        pack_into('<I', off.data, start+at, new)
        rejected(label, check, reason)
        pack_into('<I', off.data, start+at, old)

    bad('ordinary instruction', 0, guard.word(linked, 0) ^ 1, 'outside a relocation')
    if len(linked) > len(code):
        bad('alignment word', len(code), 1, 'linker padding')
    page = min(i for i in rel if rel[i][0] == 3)
    bad('ADRP register', page, guard.word(linked, page) ^ 1, 'opcode or operand')
    bad('constant displacement', page+4, guard.word(linked, page+4) ^ 1024, 'constant')
    branches = sorted(i for i in rel if rel[i][0] == 2)
    first = branches[0]
    second = next(i for i in branches if rel[i][1] != rel[first][1])
    bad('call changed to jump', first, guard.word(linked, first) ^ (1 << 31), 'opcode or operand')
    opcode = guard.word(linked, first) & ~guard.MASK[2]
    target = (guard.word(linked, second) + (second-first)//4) & guard.MASK[2]
    bad('wrong named callee', first, opcode | target, 'does not resolve')
    if metal:
        sel = next(i for i, (kind, name, _, _) in rel.items()
                   if kind == 5 and 'waitUntilCompleted' in name)
        bad('Metal selector', sel+4, guard.word(linked, sel+4) ^ 1024, 'wrong reference')
        source = Path(__file__).parents[1] / 'src'
        shader = (source / 'metal_kernels.metal').read_bytes()
        for text in (source / 'kernels').iterdir():
            shader = shader.replace(b'#include "kernels/%s"\n' % text.name.encode(), text.read_bytes())
        symbol = symbols['days_executor::metal::compile_library']
        # The two libraries can contain separate copies of the source.
        modified = []
        while shader in off.data:
            pos = off.data.index(shader)
            off.data[pos] ^= 1
            modified.append(pos)
        assert modified
        rejected('embedded ordinary shader', check, 'wrong contents')
        for pos in modified:
            off.data[pos] ^= 1
        objects.extend(guard.archive(metal.read_bytes()))
        symbol = symbols['ordinary_metal::run_metal']
        pc, linked = off.span(symbol)
        start = off.text.offset + pc - off.text.address
        bad('ordinary Metal entry', 0, guard.word(linked, 0) ^ 1, 'outside a relocation')
    check()


def merged_string_check():
    # R_X86_64_64 points at the second string via a section symbol plus an
    # addend. SHF_MERGE lets the linker reorder those strings independently.
    def fixture(data):
        elf = guard.Elf.__new__(guard.Elf)
        elf.data = data
        elf.sections = [None, guard.Section('.data.rel.ro', 0, 8, 0, 0, 0),
                        guard.Section('.rodata.str1.1', 8, 8, 8, 0, 0)]
        elf.alloc = {1, 2}
        elf.by_addr = guard.defaultdict(set)
        elf.reloc = guard.defaultdict(dict)
        elf.merged = {2: (1, True)}
        return elf

    obj = fixture(bytes(8) + b'old\0new\0')
    obj.sections[2] = guard.Section('.rodata.str1.1', 0, 8, 8, 0, 0)
    obj.reloc[1][0] = (1, guard.Symbol('', 2, 0, 0, 3), 4)
    linked = fixture(bytearray(bytes(8) + b'new\0old\0'))
    ref = guard.Symbol('', 1, 0, 8, 3)
    pack_into('<Q', linked.data, 0, 8)
    guard.elf_reference(obj, linked, ref, 0)
    pack_into('<Q', linked.data, 0, 12)
    rejected('wrong merged string', lambda: guard.elf_reference(obj, linked, ref, 0),
             'wrong ELF constant')


def elf_checks(off_path, frozen):
    off = guard.Elf(off_path.read_bytes())
    objects = [guard.Elf(b, True) for b in guard.members(frozen) if b.startswith(b'\x7fELF')]
    name = next(n for n, method in guard.elf_names(off).items() if guard.instance(method, guard.HOT[0])
                and any(n in obj.by_name for obj in objects))
    obj = guard.only_owner(objects, name)
    routine = obj.function(name)
    linked = off.function(name)
    section = off.sections[linked.section]
    start = section.offset + linked.value - section.address
    off.data = bytearray(off.data)

    def check():
        guard.check_elf_link(obj, routine, off)

    off.data[start] ^= 1
    rejected('ordinary instruction', check, 'ELF instruction')
    off.data[start] ^= 1
    relocation = next(d for d in sorted(obj.reloc[routine.section])
                      if routine.value <= d < routine.value + routine.size)
    # Displace the first reference outside the executable address space.
    byte = start + relocation - routine.value + 3
    off.data[byte] ^= 128
    rejected('wrong relocation target', check, 'unmapped')
    off.data[byte] ^= 128
    check()


def main():
    merged_string_check()
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('out', 'off', 'ordinary'):
        parser.add_argument(arg, type=Path)
    parser.add_argument('--metal', type=Path, metavar='LIBVIZ_METAL_RLIB')
    args = parser.parse_args()
    out, off, ordinary = args.out, args.off, args.ordinary

    def verify(a, b, lib=ordinary):
        guard.guard(a, b, ordinary, lib, metal_bridge=args.metal)

    with redirect_stdout(StringIO()):
        verify(out, off)
    print('PASS both graphs')
    rejected('only the ordinary graph', lambda: verify(out, out),
             'observed entry')
    rejected('observed code in Out', lambda: verify(off, off),
             'observed code in Out')
    rejected('changed frozen archive', lambda: verify(out, off, out),
             'archive changed')
    with out.open('rb') as stream:
        elf = stream.read(4) == b'\x7fELF'
    if elf:
        elf_checks(off, ordinary.read_bytes())
    else:
        mach_checks(out, off, ordinary.read_bytes(), args.metal)
    print('PASS restored input')


if __name__ == '__main__':
    main()
