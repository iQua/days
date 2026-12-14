import { readFileSync } from 'node:fs'

// Independently encode a two-window CPU stream using the pulse dictionary.
const pulse = readFileSync(new URL('../../golden/pulse.bin', import.meta.url))
export const wide = (1n << 65n) + 3n
function fnv(hash, bytes) {
  for (const x of bytes) hash = BigInt.asUintN(64, (hash ^ BigInt(x)) * 1099511628211n)
  return hash
}
function le(value, width = 8) {
  const b = Buffer.alloc(width)
  b.writeBigUInt64LE(BigInt.asUintN(64, BigInt(value)))
  if (width === 16) b.writeBigUInt64LE(BigInt(value) >> 64n, 8)
  return b
}

export function windowStream(flags = 0, mutate = () => {}, empty = false) {
  const dict = Buffer.from(pulse.subarray(0, 648))
  dict[4] = 2
  dict[7] = flags
  function record(tag, seq, size) {
    const b = Buffer.alloc(size)
    dict.copy(b, 0, 0, 32)
    b[6] = tag
    b.writeUInt32LE(size, 8)
    le(seq).copy(b, 24)
    return b
  }
  const seed = [Buffer.from('DVIZ2'), le(114), le(2500, 16), Buffer.of(0, 6, 0, 0, 0)]
  for (let i = 0; i < 6; i++) seed.push(Buffer.of(1, 0, 0, 0), le(i))
  let digest = fnv(0xcbf29ce484222325n, Buffer.concat(seed))
  function sample(seq, first, next, f, h, events, messages, skipped) {
    const b = record(7, seq, 120 + 48 * 6)
    const fields = [le(first), le(next), le(f), le(h, 16), le(events, 16), le(messages, 16), le(skipped)]
    Buffer.concat(fields).copy(b, 32)
    Buffer.concat([le(seq === 1 ? 0 : wide, 16), le(1000, 16), le(1), Buffer.of(1, 8)]).copy(b, 120)
    mutate(b, seq)
    digest = fnv(digest, b.subarray(32, 112))
    for (let i = 120; i < b.length; i += 48) digest = fnv(digest, b.subarray(i, i + 42))
    le(digest).copy(b, 112)
    return b
  }
  const frames = [dict]
  if (!empty) {
    frames.push(sample(1, 0, 1, 0, 114, 3, 1, 0), sample(2, 1, 5, 1000, 2278, wide, 10, 2))
  }
  const end = record(5, frames.length, 96)
  end[7] = 0
  if (!empty) Buffer.concat([le(5), le(wide + 3n, 16), le(11, 16)]).copy(end, 32)
  le(digest).copy(end, 72)
  pulse.subarray(-16).copy(end, 80)
  return [...frames, end]
}
