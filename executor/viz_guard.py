"""Verify ordinary machine code and both graphs in a split release executable."""
import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
from struct import error as StructError, unpack_from
import subprocess
import sys


# The handlers of events, the loops of a worker and of the coordinator, the driver and the gather.
# A generic routine counts with each of its instances.
HOT = (
    '<days_executor::scalar::TransitionState>::dispatch_selected',
    'days_executor::cpu::pool::worker_thread',
    'days_executor::cpu::rounds::work',
    'days_executor::cpu::pool::run',
    'days_executor::cpu::run_cpu_with_progress',
    'days_executor::cpu::end::gather_lps',
)

METAL_HOT = (
    '<days_executor::metal::DirectMetal>::run',
    '<days_executor::metal::DirectMetal>::compact',
    '<days_executor::metal::DirectMetal>::device_memory_limit',
    '<days_executor::metal::MetalExecutor>::cached',
    'days_executor::metal::compile_library',
    'days_executor::metal::create_pipeline',
    'days_executor::metal::selected_round_kernel',
    '<days_executor::metal::MetalPlan>::new_with_capacity_mode_and_tcp_floors',
    '<days_executor::metal::MetalPlan>::device_bytes',
    '<days_executor::metal::MetalBuffers>::new',
    '<days_executor::metal::MetalBuffers>::finish',
    'ordinary_metal::run_metal',
)

# Check the caller as well as any standalone copies. A routine inlined
# through several wrappers can end up in the outermost entry.
INLINED_IN = {
    'days_executor::cpu::pool::run': ('days_executor::cpu::run_tapped',),
    'days_executor::cpu::run_cpu_with_progress': (
        'days_executor::cpu::run_cpu_with_observations', 'days_executor::cpu::run_cpu'),
    'days_executor::metal::selected_round_kernel': (
        '<days_executor::metal::MetalExecutor>::run_with_observations_mode', 'ordinary_metal::run_metal'),
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def llvm(*args):
    return subprocess.check_output(['xcrun', *args], text=True)


@dataclass(frozen=True)
class Section:
    name: str
    address: int
    size: int
    offset: int
    reloff: int
    nreloc: int

    def contains(self, address):
        return self.address <= address < self.address + self.size


class Mach:
    """Little-endian Mach-O arm64, retaining raw names including crate suffixes."""
    def __init__(self, data, kind):
        self.data = data
        magic, cpu, _, filetype, ncmds = unpack_from('<5I', data)
        require((magic, cpu, filetype) == (0xfeedfacf, 0x100000c, kind), 'expected arm64 Mach-O')
        cursor = 32
        self.sections = [None]
        symtab = None
        for _ in range(ncmds):
            cmd, size = unpack_from('<II', data, cursor)
            if cmd == 0x19:  # LC_SEGMENT_64
                nsect, = unpack_from('<I', data, cursor + 64)
                for index in range(nsect):
                    at = cursor + 72 + index*80
                    name = data[at:at+16].split(b'\0')[0].decode()
                    self.sections.append(Section(name, *unpack_from('<QQI4xII', data, at+32)))
            if cmd == 2:  # LC_SYMTAB
                symtab = unpack_from('<4I', data, cursor+8)
            cursor += size
        require(symtab is not None, 'missing symbol table')
        self.text = next((s for s in self.sections[1:] if s.name == '__text'), None)
        if self.text is None and kind == 1:  # Rust metadata object
            return
        require(self.text is not None, 'missing text section')
        self.by_addr = defaultdict(set)
        self.by_name = defaultdict(set)
        self.syms = []
        offset, count, strings, length = symtab
        for i in range(count):
            idx, flags, sec, _, value = unpack_from('<IBBHQ', data, offset + i*16)
            name = data[strings+idx:data.index(b'\0', strings+idx, strings+length)].decode()
            self.syms.append((name, sec, value))
            if flags & 0xee == 0xe:  # N_SECT
                self.by_addr[value].add(name)
                self.by_name[name].add(value)
        self.pcs = sorted({a for a in self.by_addr if self.text.contains(a)}
                          | {self.text.address + self.text.size})

    def read(self, start, size):
        s = next(s for s in self.sections[1:] if s.contains(start))
        require(s.contains(start+size-1), f'{s.name} span outside section')
        pos = start - s.address + s.offset
        data = self.data[pos:pos+size]
        require(len(data) == size, 'short section')
        return data

    def span(self, name):
        pcs = self.by_name.get(name, set())
        require(len(pcs) == 1, f'expected one definition, found {len(pcs)}')
        pc, = pcs
        require(self.text.contains(pc), 'symbol outside text')
        stop = self.pcs[bisect_right(self.pcs, pc)]
        return pc, self.read(pc, stop-pc)

    def relocations(self, start, size):
        result = {}
        extra = {}
        for i in range(self.text.nreloc):
            at, info = unpack_from('<II', self.data, self.text.reloff + 8*i)
            delta = at + self.text.address - start
            if not 0 <= delta < size:
                continue
            kind = info >> 28
            index = info & 0xffffff
            if kind == 10:  # ARM64_RELOC_ADDEND
                require(delta not in extra, 'duplicate relocation addend')
                extra[delta] = (index ^ (1<<23)) - (1<<23)
                continue
            require(delta % 4 == 0 and delta not in result, 'invalid relocation position')
            require(((info >> 25) & 7) == 6, 'expected external 32-bit relocation')
            sym = self.syms[index][0]
            result[delta] = (kind, sym, (info >> 24) & 1)
        require(extra.keys() <= result.keys(), 'unpaired addend')
        return {at: (*item, extra.get(at, 0)) for at, item in result.items()}


def members(data):
    """Read GNU or BSD archive payloads without extracting files."""
    require(data.startswith(b'!<arch>\n'), 'expected an rlib')
    p = 8
    while p < len(data):
        require(data[p+58:p+60] == b'`\n', 'bad ar member')
        length = int(data[p+48:p+58])
        name = data[p:p+16].strip()
        n = int(name[3:]) if name.startswith(b'#1/') else 0
        member = data[p+60+n:p+60+length]
        require(len(member) == length - n, 'short archive member')
        yield member
        p += 60 + length + (length & 1)


def archive(data):
    objects = [Mach(b, 1) for b in members(data) if b[:4] == bytes.fromhex('cffaedfe')]
    return [obj for obj in objects if obj.text is not None]


def executable(path):
    m = Mach(path.read_bytes(), 2)
    stubs = llvm('llvm-objdump', '--macho', '--indirect-symbols', str(path))
    for row in re.finditer(r'^(0x[0-9a-f]+)\s+\d+ (\S+)$', stubs, re.M):
        pc = int(row[1], 16)
        if any(s.name == '__stubs' and s.contains(pc) for s in m.sections[1:]):
            m.by_addr[pc].add(row[2])
    return m


def instance(name, method):
    return name == method or name.startswith(method + '::<')


def covers(name, method):
    if instance(name, method):
        return True
    if method == 'days_executor::cpu::pool::worker_thread':
        # Pool::start spawns the worker. Its body can land in the thread's
        # call_once shim. Drop glue for the same closure must not count.
        return (name.startswith('<<crossbeam_utils::thread::ScopedThreadBuilder>::spawn<'
                                '<days_executor::cpu::pool::Pool>::start<')
                and '>>::call_once::' in name)
    return any(instance(name, caller) for caller in INLINED_IN.get(method, ()))


def require_coverage(names, hot):
    absent = [method for method in hot if not any(covers(name, method) for name in names)]
    require(not absent, f'missing Out symbols {absent}')


def names(path, image, hot=HOT):
    nm = llvm('llvm-nm', '--defined-only', '--numeric-sort', '--demangle', str(path))
    result = {}
    for m in re.finditer(r'^([0-9a-f]+) [Tt] (.+)$', nm, re.M):
        if any(covers(m[2], method) for method in hot):
            labels = image.by_addr[int(m[1], 16)]
            require(len(labels) == 1 and m[2] not in result, f'ambiguous Out symbol {m[2]}')
            result[m[2]], = labels
    require_coverage(result, hot)
    return result


def digest(data):
    return sha256(data).hexdigest()


def word(data, offset):
    return unpack_from('<I', data, offset)[0]


def sign(value, bits):
    half = 1 << (bits-1)
    return (value ^ half) - half


def only_owner(objects, symbol):
    matches = [o for o in objects if symbol in o.by_name]
    require(len(matches) == 1, f'expected one object definition, found {len(matches)}')
    return matches[0]


# ARM64_RELOC_BRANCH26, PAGE21 and PAGEOFF12. Require the correct operation and
# unchanged register bits. Reject additional relocation forms until audited.
MASK = {2: 0x03ffffff, 3: 0x60ffffe0, 4: 0x003ffc00}


def verify_word(obj, linked, kind, d):
    require(kind in MASK, f'+{d:#x} unsupported relocation {kind}')
    require(not (obj & MASK[kind]), f'+{d:#x} unexpected embedded addend')
    require(not ((obj ^ linked) & ~MASK[kind]), f'+{d:#x} modified opcode or operand')


def resolve_call(objects, obj, image, name, address):
    # ld removes a terminal ThinLTO suffix from private definitions. Keep
    # the Rust crate disambiguator, and never use the displayed demangled name.
    require(image.text.contains(address) or any(
        sec.name == '__stubs' and sec.contains(address) for sec in image.sections[1:]),
        f'branch outside executable code at {address:#x}')
    labels = image.by_addr.get(address, set())
    short = re.sub(r'\.llvm\.\d+$', '', name)
    label = name if name in labels else short
    require(label in labels, f'call target {address:#x} does not resolve to {name}')
    if len(image.by_name.get(label, ())) > 1:
        # The same helper can be emitted in multiple codegen units. Verify the
        # selected copy against the object body at all non-relocation bits.
        if name not in obj.by_name:
            obj = only_owner(objects, name)
        start, code = obj.span(name)
        rel = obj.relocations(start, len(code))
        target = image.read(address, len(code))
        for i in range(0, len(code), 4):
            x, y = word(code, i), word(target, i)
            if i in rel:
                # ld relaxes GOT and TLV loads to ADD for a local definition.
                kind, sym, _, extra = rel[i]
                if kind in (5, 8):
                    verify_word(x, y, 3, i)
                elif kind in (6, 9):
                    require(x & ~0x3ff == 0xf9400000 and not extra,
                            'unsupported helper indirection')
                    verify_word(0x91000000 | (x & 0x3ff), y, 4, i)
                    require(rel.get(i-4) == (kind-1, sym, 1, 0), 'unpaired helper address')
                    high = word(target, i-4)
                    imm = (((high >> 5) & 0x7ffff) << 2) | ((high >> 29) & 3)
                    page = ((address + i - 4) & ~4095) + sign(imm, 21)*4096
                    addr = page + ((y >> 10) & 4095)
                    require(sym in image.by_addr.get(addr, ()), 'wrong relaxed helper reference')
                else:
                    verify_word(x, y, kind, i)
            else:
                require(x == y, f'wrong local copy of {label} at {address:#x}')
    return label


def data_reference(objects, obj, image, name, target):
    # The linker drops private constant names. Compare literal bytes and
    # resolve every nested pointer in static panic locations or vtables.
    # Direct addresses of Rust functions, mutable statics and Objective-C
    # selector caches must resolve to the exact named definition.
    actual_section = next(s for s in image.sections[1:] if s.contains(target))
    if actual_section.name in ('__text', '__bss', '__common', '__thread_vars'):
        require(name in image.by_addr.get(target, ()), f'wrong reference to {name}')
        return
    if name not in obj.by_name:
        obj = only_owner(objects, name)
    pcs = obj.by_name.get(name, set())
    require(len(pcs) == 1, f'missing object constant {name}')
    start, = pcs
    section = next(s for s in obj.sections[1:] if s.contains(start))
    end = min([s for s in obj.by_addr if s > start] + [section.address + section.size])
    size = end-start
    expected = bytearray(obj.read(start, size))
    linked = image.read(target, size)
    require(actual_section.name in ('__const', '__cstring'),
            f'constant moved to {actual_section.name}')
    for i in range(section.nreloc):
        loc, info = unpack_from('<II', obj.data, section.reloff + 8*i)
        at = section.address + loc - start
        if not 0 <= at < size:
            continue
        require(info >> 24 == 0x0e and expected[at:at+8] == bytes(8),
                f'{name} unsupported data fixup')
        ref, sec, _ = obj.syms[info & 0xffffff]
        value, = unpack_from('<Q', linked, at)
        if sec and obj.sections[sec] != obj.text:
            data_reference(objects, obj, image, ref, value)
        else:
            require(ref in image.by_addr.get(value, ()), f'wrong function pointer for {name}')
        expected[at:at+8] = linked[at:at+8]
    if expected != linked:
        index = next(i for i in range(size) if expected[i] != linked[i])
        raise ValueError(f'wrong contents for relocated constant {name} at +{index:#x}: '
                         f'expected {expected[index]:02x}, got {linked[index]:02x}')


def check_link(objects, image, obj, symbol, code, rel):
    start, linked = image.span(symbol)
    require(len(linked) >= len(code), f'linked span {len(linked)} shorter than object span {len(code)}')
    require(not any(linked[len(code):]), 'nonzero trailing linker padding')
    calls = {}
    data = {}
    pages = {}
    for d in range(0, len(code), 4):
        x, y = word(code, d), word(linked, d)
        if d not in rel:
            require(x == y, f'+{d:#x} modified outside a relocation')
            if x & 0x7c000000 == 0x14000000:
                target = d + sign(x & MASK[2], 26)*4
                require(0 <= target < len(code), f'+{d:#x} unrelocated external branch')
            continue
        kind, name, pcrel, addend = rel[d]
        # For local GOT/TLV references ld relaxes ADRP+LDR to ADRP+ADD.
        # Still resolve the pair below, including the exact selector symbol.
        if kind in (6, 9):
            require(x & ~0x3ff == 0xf9400000 and not addend, 'unsupported indirect load')
            x = 0x91000000 | (x & 0x3ff)
        verify_word(x, y, {5: 3, 6: 4, 8: 3, 9: 4}.get(kind, kind), d)
        require(pcrel == int(kind in (2, 3, 5, 8)) and (not addend or kind in (3, 4)),
                f'+{d:#x} invalid relocation flags')
        if kind == 2:
            require(x & 0x7c000000 == 0x14000000, f'+{d:#x} expected B or BL')
            dest = start + d + sign(y & MASK[2], 26)*4
            label = resolve_call(objects, obj, image, name, dest)
            calls[d] = (label, dest)
        elif kind in (3, 5, 8):
            require(rel.get(d+4) == (kind+1, name, 0, addend), f'+{d:#x} unmatched ADRP')
            require(x & 0x9f000000 == 0x90000000, f'+{d:#x} expected ADRP')
            high = (((y >> 5) & 0x7ffff) << 2) | ((y >> 29) & 3)
            pages[name, addend, x & 31] = ((start + d) & ~4095) + sign(high, 21)*4096
        else:
            # A store to a cached static can reuse an earlier ADRP base.
            base = (name, addend, (y >> 5) & 31)
            adjacent = rel.get(d-4) == (kind-1, name, 1, addend)
            store = kind == 4 and y & 0xffc00000 == 0xf9000000
            require(base in pages and (adjacent or store),
                    f'+{d:#x} orphan PAGEOFF12')
            page = pages[base]
            low = y
            if low & 0xffc00000 in (0x91000000, 0x39000000):  # ADD or STRB
                scale = 1
            elif low & 0xffc00000 in (0xf9400000, 0xf9000000):  # LDR or STR Xt
                scale = 8
            elif low & 0xffc00000 == 0x3dc00000:  # LDR Qt, [Xn, #imm]
                scale = 16
            else:
                raise ValueError(f'+{d:#x} unsupported page offset opcode {low:#x}')
            offset = ((low >> 10) & 0xfff)*scale
            require(offset < 4096, f'+{d:#x} offset outside page')
            target = page + offset - addend
            data_reference(objects, obj, image, name, target)
            require(data.setdefault(name, target) == target, 'inconsistent constant target')
    return linked, calls


def prelink(objects, symbol):
    obj = only_owner(objects, symbol)
    pc, code = obj.span(symbol)
    require(len(code) > 0 and len(code) % 4 == 0, 'invalid object span')
    return obj, code, obj.relocations(pc, len(code))


def compare(symbol, out, off, objects, calls):
    obj, code, rel = prelink(objects, symbol)
    def checked(label, image):
        try:
            return check_link(objects, image, obj, symbol, code, rel)
        except ValueError as error:
            raise ValueError(f'{label} {error}') from error
    a, ac = checked('Out', out)
    b, bc = checked('Off', off)
    require(len(a) == len(b), 'different linked span lengths')
    for d, (label, addr) in ac.items():
        name, dest = bc[d]
        require(label == name and calls.setdefault(addr, dest) == dest,
                f'+{d:#x} inconsistent call destination')
    changes = Counter(rel[i][0] for i in rel if word(a, i) != word(b, i))
    return (len(code), len(a), len(ac), len(rel)-len(ac), dict(changes), digest(code))


# Rust v0 symbols preserve the crate disambiguator when two versions have
# indistinguishable demangled paths. Do not identify a graph by display name.
CRATE = re.compile(r'C(?:s[0-9A-Za-z]*_)?13days_executor')
OBSERVED = re.compile(r'^_+RNvNt(C(?:s[0-9A-Za-z]*_)?13days_executor)3viz7run_cpu$')
METAL_OBSERVED = re.compile(r'^_+RNvNt(C(?:s[0-9A-Za-z]*_)?13days_executor)3viz9run_metal$')


def check_out(out, objects):
    require(not any('13days_executor3viz' in name for name in out.by_name), 'observed code in Out')
    require(not any('13days_executor3viz' in name for obj in objects for name in obj.by_name),
            'observed code in Out archive')


def check_graphs(off, ordinary, entry=OBSERVED):
    entries = [name for name in off.by_name if entry.fullmatch(name)]
    require(len(entries) == 1, f'expected one observed entry, found {len(entries)}')
    tags = {m[0] for name in ordinary if (m := CRATE.search(name))}
    observed = entry.fullmatch(entries[0])[1]
    require(len(tags) == 1 and observed not in tags, 'missing distinct ordinary executor')
    print('ordinary graph', next(iter(tags)), 'observed entry', observed)
    return entries[0]


def guard_mach(out_path, off_path, out_lib, metal_bridge):
    out, off = executable(out_path), executable(off_path)
    objects = archive(out_lib)
    if metal_bridge:
        bridge = metal_bridge.read_bytes()
        print('Metal entry', metal_bridge, digest(bridge))
        objects.extend(archive(bridge))
    check_out(out, objects)
    hot = METAL_HOT if metal_bridge else HOT
    raw_names = names(out_path, out, hot)
    off.span(check_graphs(off, raw_names.values(), METAL_OBSERVED if metal_bridge else OBSERVED))
    failures = []
    calls = {}
    totals = Counter()
    for method, symbol in raw_names.items():
        try:
            result = compare(symbol, out, off, objects, calls)
            pre, linked, branches, operands, changed, sha = result
            totals.update(object_bytes=pre, linked_bytes=linked, calls=branches,
                          address_fields=operands, relocated_words=sum(changed.values()))
            print('PASS', method, 'object_bytes', pre, 'linked_bytes', linked,
                  'calls', branches, 'address_fields', operands,
                  'changed_fields', changed, 'object_sha256', sha, 'symbol', symbol)
        except (ValueError, StopIteration) as error:
            print('FAIL', method, str(error) or 'invalid section address')
            failures.append(method)
    require(not failures, f'{len(failures)}/{len(raw_names)} ordinary routines failed')
    print('PASS all', len(raw_names), 'ordinary routines, pre-link and linked', dict(totals))


@dataclass(frozen=True)
class Symbol:
    name: str
    section: int
    value: int
    size: int
    kind: int


class Elf:
    """Little-endian x86-64 ELF. Keep each relocation tied to its own symbol table."""

    def __init__(self, data, relocatable=False):
        self.data = data
        kind, cpu = unpack_from('<HH', data, 16)
        require(data[:6] == b'\x7fELF\x02\x01' and cpu == 62, 'expected ELF64 x86-64')
        require(kind in ((1,) if relocatable else (2, 3)), 'unexpected ELF type')
        shoff, = unpack_from('<Q', data, 40)
        entsize, count, names_index = unpack_from('<HHH', data, 58)
        require(entsize == 64 and count, 'missing ELF sections')
        headers = [unpack_from('<II4QIIQQ', data, shoff + 64*i) for i in range(count)]

        def string(table, index):
            pos = headers[table][4] + index
            return data[pos:data.index(b'\0', pos)].decode()

        self.sections = [Section(string(names_index, h[0]), h[3], h[5], h[4], 0, 0)
                         for h in headers]
        self.alloc = {i for i, h in enumerate(headers) if h[2] & 2}
        self.executable = {i for i, h in enumerate(headers) if h[2] & 4}
        self.merged = {i: (h[9], h[2] & 32) for i, h in enumerate(headers) if h[2] & 16}
        self.by_name = defaultdict(list)
        self.by_addr = defaultdict(set)
        tables = {}
        for i, (_, tag, _, _, pos, n, strings, _, _, stride) in enumerate(headers):
            if tag not in (2, 11):  # SYMTAB, DYNSYM
                continue
            require(stride == 24, 'invalid ELF symbols')
            tables[i] = []
            for at in range(pos, pos+n, stride):
                p, info, _, sec, addr, size = unpack_from('<IBBHQQ', data, at)
                sym = Symbol(string(strings, p), sec, addr, size, info & 15)
                tables[i].append(sym)
                if tag == 2 and sym.name and 0 < sec < count:
                    self.by_name[sym.name].append(sym)
                    self.by_addr[sec, addr].add(sym.name)
        self.reloc = defaultdict(dict)
        for _, tag, _, _, pos, n, table, sec, _, stride in headers:
            if tag == 4:  # SHT_RELA, section-relative in objects, virtual addresses in images
                require(stride == 24, 'invalid ELF relocations')
                for at in range(pos, pos+n, stride):
                    loc, info, addend = unpack_from('<QQq', data, at)
                    self.reloc[sec][loc] = info & 0xffffffff, tables[table][info >> 32], addend

    def function(self, name):
        hits = [s for s in self.by_name.get(name, ()) if s.kind == 2 and s.size and s.section in self.executable]
        require(len(hits) == 1, f'expected one function {name}, found {len(hits)}')
        return hits[0]

    def read(self, symbol):
        s = self.sections[symbol.section]
        pos = s.offset + symbol.value - s.address
        require(s.contains(symbol.value) and s.contains(symbol.value + symbol.size - 1)
                and pos+symbol.size <= len(self.data), 'symbol exceeds section')
        return self.data[pos:pos+symbol.size]

    def address(self, pc):
        return next((i for i in self.alloc if self.sections[i].contains(pc)), None)

    def pointer(self, address):
        # Resolve a GOT slot via a dynamic relocation or a statically fixed address.
        for section in (0, self.address(address)):
            if address in self.reloc[section]:
                kind, target, addend = self.reloc[section][address]
                if kind == 8:  # RELATIVE
                    return addend
                require(kind in (6, 7) and addend == 0, 'unrecognized GOT binding')
                return target.name
        sec = self.address(address)
        require(sec and self.sections[sec].name.startswith('.got'), 'missing GOT slot')
        return unpack_from('<Q', self.read(Symbol('', sec, address, 8, 0)))[0]


def elf_reference(obj, image, ref, dest):
    """Bind a RIP-relative reference to its symbol, PLT import or local constant."""
    names = {ref.name} if ref.name else obj.by_addr[ref.section, ref.value]
    if isinstance(dest, int):
        sec = image.address(dest)
        require(sec, f'unmapped ELF reference {dest:#x}')
        section = image.sections[sec]
        if section.name.startswith('.plt'):
            code = image.read(Symbol('', sec, dest, min(16, section.address+section.size-dest), 0))
            offset = 4 if code.startswith(b'\xf3\x0f\x1e\xfa') else 0
            require(code[offset:offset+2] == b'\xff\x25', 'unsupported PLT entry')
            dest = image.pointer(dest + offset + 6 + unpack_from('<i', code, offset+2)[0])
    if isinstance(dest, str):
        require(dest in names, f'wrong import {dest} for {ref.name}')
        return
    sec = image.address(dest)
    require(sec, f'unmapped ELF target {dest:#x}')
    if names & image.by_addr[sec, dest]:
        return
    # Private LLVM constants may have only a section symbol in the object.
    source = obj.sections[ref.section]
    require(ref.section and source.name.startswith(('.rodata', '.data.rel.ro')),
            f'unresolved reference {ref.name or source.name} at {dest:#x}')
    width = ref.size or source.size - ref.value
    if ref.section in obj.merged:
        # SHF_MERGE permits independent reordering of constants in one section.
        stride, string = obj.merged[ref.section]
        require(stride and (not string or stride == 1), 'unsupported merged ELF constant')
        p = source.offset + ref.value
        width = obj.data.index(b'\0', p, p+width) - p + 1 if string else stride
    original = obj.read(Symbol('', ref.section, ref.value, width, 0))
    linked = image.read(Symbol('', sec, dest, width, 0))
    expected = bytearray(original)
    for loc, (kind, target, addend) in obj.reloc[ref.section].items():
        i = loc - ref.value
        if not 0 <= i < width:
            continue
        if kind == 2:  # PC32, e.g. jump table
            goal = dest + i + unpack_from('<i', linked, i)[0] - addend
            n = 4
        else:
            require(kind == 1, 'unsupported ELF constant relocation')
            goal = image.pointer(dest+i) if dest+i in image.reloc[0] else unpack_from('<Q', linked, i)[0]
            require(isinstance(goal, int), 'expected a local address')
            if target.section in obj.merged and target.kind == 3:  # STT_SECTION
                # The addend selects an input fragment. After merging, the
                # pointer names the relocated fragment, not section+addend.
                offset = target.value + addend
                require(0 <= offset < obj.sections[target.section].size,
                        'invalid merged ELF offset')
                target = Symbol('', target.section, offset, 0, 0)
            else:
                goal -= addend
            n = 8
        labels = {target.name} if target.name else obj.by_addr[target.section, target.value]
        if not (labels & image.by_addr[image.address(goal), goal]):
            require(target.section and obj.sections[target.section].name.startswith('.rodata')
                    and not obj.reloc[target.section], 'unresolved nested constant')
            elf_reference(obj, image, target, goal)
        expected[i:i+n] = linked[i:i+n]
    require(linked == expected, 'wrong ELF constant')


def check_elf_link(obj, routine, image):
    placed = image.function(routine.name)
    require(routine.size == placed.size, 'different ELF routine length')
    code = obj.read(routine)
    linked = image.read(placed)
    fixed, normalized = bytearray(code), bytearray(linked)
    n = 0
    for loc, (kind, ref, addend) in obj.reloc[routine.section].items():
        i = loc - routine.value
        if not 0 <= i < len(code):
            continue
        require(kind in (2, 4, 9, 41, 42), f'unsupported x86-64 text relocation {kind}')
        require(code[i:i+4] == bytes(4), f'unexpected embedded addend at {i}')
        # GOTPCRELX permits three size-preserving linker relaxations. Apply
        # the exact rewrite and also require identical choices in both images.
        got = kind in (9, 41, 42)
        if kind in (41, 42) and code[i-2:i] != linked[i-2:i]:
            opcode = code[i-2:i]
            if opcode == b'\xff\x15':  # call *slot -> addr32 call
                fixed[i-2:i] = b'\x67\xe8'
            elif opcode == b'\xff\x25':  # jmp *slot -> jmp; nop
                fixed[i-2:i+4] = b'\xe9' + bytes(4) + b'\x90'
                i -= 1
            else:
                require(opcode[0] == 0x8b and opcode[1] & 0xc7 == 5, 'unknown GOT relaxation')
                fixed[i-2] = 0x8d  # mov -> lea, retain register and ModRM
            got = False
        address = placed.value + i + unpack_from('<i', linked, i)[0] - addend
        if got:
            sec = image.address(address)
            require(sec and image.sections[sec].name.startswith('.got'), 'unmapped GOT reference')
        elf_reference(obj, image, ref, image.pointer(address) if got else address)
        fixed[i:i+4] = linked[i:i+4]
        normalized[i:i+4] = bytes(4)
        n += 1
    require(fixed == linked, 'ELF instruction or non-relocated operand changed')
    return normalized, n


def elf_names(image):
    raw = [name for name in image.by_name if '13days_executor' in name]
    text = '\n'.join(re.sub(r'\.llvm\.\d+$', '', name) for name in raw)
    plain = subprocess.check_output(['c++filt'], input=text, text=True)
    plain = re.sub(r'\[[0-9a-f]+\]', '', plain).splitlines()  # GNU prints the hash of a crate
    return {name: method for name, method in zip(raw, plain, strict=True)
            if any(covers(method, hot) for hot in HOT)}


def guard_elf(out_path, off_path, out_lib):
    out, off = Elf(out_path.read_bytes()), Elf(off_path.read_bytes())
    objects = [Elf(b, True) for b in members(out_lib) if b.startswith(b'\x7fELF')]
    check_out(out, objects)
    hot = elf_names(out)
    off.function(check_graphs(off, hot))
    require_coverage(hot.values(), HOT)
    for name, method in sorted(hot.items()):
        obj = only_owner(objects, name)
        routine = obj.function(name)
        a, count = check_elf_link(obj, routine, out)
        b, _ = check_elf_link(obj, routine, off)
        require(a == b, f'different linked operations in {method}')
        print('PASS', method, 'object_bytes', routine.size, 'relocations', count,
              'object_sha256', digest(obj.read(routine)), 'symbol', name)
    print('PASS', len(hot), 'ordinary ELF routines, pre-link and linked')


def guard(out_path, off_path, out_lib, off_lib, *, metal_bridge=None):
    files = (out_path, off_path, out_lib, off_lib)
    # Use these exact bytes for both pre-link views. Never reopen a mutable
    # Cargo output path as a substitute for the verified frozen archive.
    frozen = off_lib.read_bytes()
    hashes = [digest(path.read_bytes()) for path in files[:3]] + [digest(frozen)]
    for label, path, sha in zip(('Out', 'Off', 'Out lib', 'Frozen lib'), files, hashes):
        print(label, path, sha)
    require(hashes[2] == hashes[3], 'ordinary executor archive changed before linking')
    with out_path.open('rb') as file:
        magic = file.read(4)
    if magic == bytes.fromhex('cffaedfe'):
        guard_mach(out_path, off_path, frozen, metal_bridge)
    elif magic == b'\x7fELF':
        require(not metal_bridge, 'Metal requires arm64 Mach-O')
        guard_elf(out_path, off_path, frozen)
    else:
        raise ValueError('expected arm64 Mach-O or x86-64 ELF')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('Out_worker', 'Off_worker', 'Out_rlib', 'Frozen_rlib'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--metal', type=Path, metavar='LIBVIZ_METAL_RLIB')
    args = parser.parse_args()
    try:
        guard(args.Out_worker, args.Off_worker, args.Out_rlib, args.Frozen_rlib, metal_bridge=args.metal)
    except (ValueError, OSError, IndexError, StopIteration, StructError, subprocess.CalledProcessError) as error:
        print('FAIL', str(error) or 'invalid section address')
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
