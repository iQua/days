import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { test } from 'node:test'
import { Decoder, ResourceError, WireError, seed } from '../decoder.js'
import { encodePlacement } from './generate.js'

const fixtures = {
  single: [2120, 0xb0c579c564e18679n, 0x00643e47f6f11c85n],
  pulse: [2144, 0x4636da3017512429n, 0x623272bdb5dd355fn],
  recovery: [1932, 0x4636da3017512429n, 0x623272bdb5dd355fn],
  retry: [2020, 0xcbbc858c6f8bf0ban, 0x4419c97674d54aa0n],
  geo: [2510, 0xb3f9b2df55dd65c3n, 0xed4cfaa6dab342e0n],
  sentinel: [372, 0x45e9c231b683d40en, 0x003598b9853e8526n],
}
const file = name => readFileSync(new URL('../../golden/' + name, import.meta.url))
const expected = name =>
  JSON.parse(file(name + '.json'), (key, value) =>
    typeof value === 'string' && !['type', 'magic', 'name'].includes(key) ? BigInt(value) : value,
  )

function read(chunks, method = 'push') {
  const records = []
  const decoder = new Decoder(record => records.push(record))
  for (const chunk of chunks) decoder[method](chunk)
  decoder.finish()
  return records
}

function split(name) {
  const bytes = file(name + '.bin')
  let start = 0
  return expected(name).map(({ length }) => {
    const record = bytes.subarray(start, start + length)
    start += length
    return record
  })
}

for (const [name, [size, initial, final]] of Object.entries(fixtures)) {
  test(name + ' matches every field, seed and endpoint over both transports', () => {
    const bytes = file(name + '.bin')
    const records = expected(name)
    assert.equal(bytes.length, size)
    assert.equal(records.at(-1).digest, final)
    assert.deepEqual(read([bytes]), records)
    assert.deepEqual(read(Array.from(bytes.keys(), i => bytes.subarray(i, i + 1))), records)
    assert.deepEqual(read(split(name), 'message'), records)
    assert.deepEqual(read([bytes], 'message'), records)
    for (const record of records) if (record.type === 'dict') assert.equal(seed(record), initial)
  })

  test(name + ' rejects every truncated prefix', () => {
    const bytes = file(name + '.bin')
    for (let i = 0; i < bytes.length; i++) {
      assert.throws(() => read([bytes.subarray(0, i)]), WireError, 'prefix ' + i)
    }
  })
}

test('partial records are private, WebSockets require complete binary messages', () => {
  const [dict, round] = split('single')
  const seen = []
  const reader = new Decoder(record => seen.push(record.type))
  reader.push(dict.subarray(0, -1))
  assert.deepEqual(seen, [])
  reader.push(Buffer.concat([dict.subarray(-1), round.subarray(0, -1)]))
  assert.deepEqual(seen, ['dict'])
  assert.throws(() => reader.finish(), { code: 'Truncated' })
  for (const value of ['', 'DVIZ', Buffer.alloc(0), dict.subarray(0, -1)]) {
    assert.throws(() => new Decoder().message(value), WireError)
  }
  assert.throws(() => read([file('pulse.bin'), Buffer.of(1)]), { code: 'AfterEnd' })
})

test('distinguish corrupt headers from local resource refusal', () => {
  const [dict] = split('pulse')
  for (const [offset, code] of [
    [0, 'BadMagic'],
    [4, 'BadVersion'],
    [6, 'UnknownTag'],
    [7, 'BadFlags'],
  ]) {
    const bytes = Buffer.from(dict)
    bytes[offset] = 42
    assert.throws(() => read([bytes]), { name: 'WireError', code })
  }
  dict.writeUInt32LE(0xfffffffc, 8)
  assert.throws(() => new Decoder().push(dict), ResourceError)
})

// Offsets are relative to the specified top-level record. Keep these independent
// of decoder layouts to catch accidental acceptance of shifted fields.
function rejects(name, cases) {
  for (const [index, offset, value, width = 1] of cases) {
    const parts = split(name)
    if (width === 8) parts[index].writeBigUInt64LE(BigInt(value), offset)
    else parts[index].writeUIntLE(value, offset, width)
    assert.throws(() => read(parts), WireError, name + ' record ' + index + ' byte ' + offset)
  }
}

test('reject bad counts, padding, unsorted keys, links, units and path references', () => {
  rejects('pulse', [
    [0, 8, 647, 4],
    [0, 32, 0, 8],
    [0, 56, 1000002, 8],
    [0, 80, 2],
    [0, 81, 2],
    [0, 82, 0],
    [0, 83, 1],
    [0, 84, 6],
    [0, 85, 1],
    [0, 88, 0xffffffff, 4],
    [0, 124, 2],
    [0, 125, 1],
    [0, 132, 1],
    [0, 140, 0],
    [0, 174, 1],
    [0, 220, 4],
    [0, 224, 1],
    [0, 228, 0],
    [0, 316, 4],
    [0, 324, 0, 8],
    [0, 348, 2],
    [0, 356, 0],
    [0, 444, 3],
    [0, 604, 6],
    [0, 612, 8],
    [0, 616, 0xffffffff, 4],
    [0, 624, 1],
    [0, 628, 6],
    [0, 632, 2],
    [0, 644, 4],
  ])
  rejects('retry', [
    [0, 596, 0],
    [0, 600, 6],
    [0, 604, 0],
    [0, 612, 1],
    [0, 680, 1],
    [0, 696, 1],
    [0, 697, 5],
    [0, 698, 4],
    [0, 708, 0],
  ])
  rejects('single', [
    [0, 112, 3],
    [0, 224, 2],
  ])
})

test('reject inconsistent sequence, attempt, horizon, occupancy, digest and END', () => {
  rejects('pulse', [
    [1, 7, 1],
    [1, 8, 281, 4],
    [1, 12, 2],
    [1, 16, 1],
    [1, 24, 0],
    [1, 32, 1],
    [1, 48, 113],
    [1, 64, 0],
    [1, 80, 0],
    [1, 88, 115],
    [1, 117, 1],
    [2, 40, 0, 8],
    [6, 7, 1],
    [6, 32, 4],
    [6, 40, 20],
    [6, 56, 12],
    [6, 72, 0],
    [6, 80, 0, 8],
  ])
  rejects('single', [
    [1, 280, 1],
    [1, 288, 0, 8],
    [1, 296, 1],
    [1, 304, 7],
    [1, 312, 1],
    [1, 336, 1],
    [2, 280, 1, 8],
    [4, 304, 3],
  ])
  rejects('retry', [
    [2, 7, 0],
    [2, 32, 4],
    [3, 12, 0],
    [3, 16, 1],
    [3, 32, 2],
    [3, 40, 2],
    [3, 56, 120],
    [3, 72, 5],
    [4, 12, 0],
  ])
  const [dict, round, invalidation] = split('retry')
  dict[7] = round[7] = 0
  assert.throws(() => new Decoder().push(Buffer.concat([dict, round, invalidation])), WireError)
})

function sequence(...records) {
  return records.map((record, i) => {
    const copy = Buffer.from(record)
    copy.writeBigUInt64LE(BigInt(i), 24)
    return copy
  })
}

test('a periodic snapshot must match every prefix counter, gauge and digest', () => {
  const pulse = split('pulse')
  const snapshot = split('recovery')[3]
  const stream = () => sequence(...pulse.slice(0, 5), snapshot, ...pulse.slice(5))
  assert.equal(read(stream()).at(-1).events_total, 19n)
  for (const offset of [32, 40, 56, 72, 88, 96, 112, 120, 128, 144, 160]) {
    const parts = stream()
    parts[5][offset] ^= 1
    assert.throws(() => read(parts), WireError)
  }
})

test('bound a recovery anchor, require its position and verify its suffix', () => {
  rejects('recovery', [
    [2, 32, 0],
    [2, 40, 1],
    [2, 48, 0],
    [2, 48, 3],
    [3, 32, 3],
    [3, 40, 455, 8],
    [3, 40, 2501, 8],
    [3, 56, 5],
    [3, 64, 3],
    [3, 72, 0],
    [3, 80, 3],
    [3, 88, 0],
    [3, 96, 0, 8],
    [3, 96, 457, 8],
    [3, 132, 3],
    [3, 148, 3],
    [3, 164, 3],
  ])
  const [dict, round, gap, anchor, next, end] = split('recovery')
  assert.throws(() => read(sequence(dict, round, gap, next, end)), WireError)
  gap[32] = 0
  gap[48] = 3
  assert.equal(read(sequence(dict, gap, anchor, next, end)).at(-1).events_total, 19n)
})

test('zero rounds and no-channel last-tick recovery', () => {
  const [dict, , end] = split('sentinel')
  const gap = split('recovery')[2]
  gap.writeBigUInt64LE(0n, 32)
  gap.writeBigUInt64LE(1n, 40)
  gap.writeBigUInt64LE(dict.readBigUInt64LE(16), 16)
  const snapshot = Buffer.from(end)
  snapshot[6] = 4
  snapshot.writeBigUInt64LE(0n, 40)
  snapshot.writeBigUInt64LE(1n, 48)
  snapshot.writeBigUInt64LE(1n, 56)
  snapshot.fill(0, 64, 88)
  snapshot.writeBigUInt64LE(end.readBigUInt64LE(72), 88)
  assert.equal(read(sequence(dict, gap, snapshot, end))[2].prev_h, 1n << 64n)
  snapshot[72] = 1
  assert.throws(() => read(sequence(dict, gap, snapshot, end)), WireError)
  dict.fill(0, 56, 72)
  end.fill(0, 32, 72)
  end.writeBigUInt64LE(seed({ ...expected('sentinel')[0], end: 0n }), 72)
  assert.equal(read(sequence(dict, end))[1].rounds, 0n)
})

test('a failed stream cannot resume at a later valid header', () => {
  const reader = new Decoder()
  const bytes = file('pulse.bin')
  const invalid = Buffer.from(bytes)
  invalid[0] = 0
  assert.throws(() => reader.push(invalid), { code: 'BadMagic' })
  assert.throws(() => reader.push(bytes), { code: 'FailedStream' })
})

test('the projection hashes semantic LinkIds, and skips placement and attempt numbers', () => {
  const parts = split('single')
  for (const record of parts) record[12] = 9
  parts[0][84] = 0
  assert.equal(read(parts).at(-1).digest, 0x00643e47f6f11c85n)
  parts[0].writeBigUInt64LE(0xffffffffffffffffn, 308 + 5 * 48)
  assert.throws(() => read(parts), { code: 'BadDigest' })
})

test('anchor and terminal counts round-trip above u64, without wrapping on resume', () => {
  const parts = split('recovery')
  // Recovery hides three rounds. Each may have up to 2^64 - 1 events.
  const limit = (1n << 64n) - 1n
  const total = 3n + 3n * limit
  function events(record, offset, n) {
    record.writeBigUInt64LE(n & limit, offset)
    record.writeBigUInt64LE(n >> 64n, offset + 8)
  }
  events(parts[3], 56, total)
  events(parts[5], 40, total + 4n)
  assert.equal(read(parts).at(-1).events_total, total + 4n)
  events(parts[3], 56, total + 1n)
  events(parts[5], 40, total + 5n)
  assert.throws(() => read(parts), { code: 'BadDelta' })
})

// Replace only the optional placement inside DICT. Keep the rest of the
// stream intact to catch attempts to read past that record's boundary.
function withPlacement(block) {
  const bytes = file('geo.bin')
  const result = Buffer.concat([bytes.subarray(0, 1208), block, bytes.subarray(1342)])
  result.writeUInt32LE(1208 + block.length, 8)
  return result
}

test('geo with and without placement identifies the same simulation and rounds', () => {
  const bytes = file('geo.bin')
  assert.equal(
    createHash('sha256').update(bytes).digest('hex'),
    '1a655cc40805e67f7701e94bb2ad1e97f43e474b28ae3c9a1f54b0531b653866',
  )
  const [dict, ...records] = read([bytes])
  const { placement, ...original } = dict
  const stripped = read([withPlacement(Buffer.alloc(0))])
  assert.deepEqual(stripped, [{ ...original, length: 1208 }, ...records])
  assert.equal(typeof dict.payloadDigest, 'bigint')
  assert.notEqual(dict.payloadDigest, stripped[0].payloadDigest)
  assert.equal(placement.nodes[0].name, 'Kōwhai')
  assert.deepEqual(encodePlacement(placement), bytes.subarray(1208, 1342))
  assert.deepEqual(withPlacement(encodePlacement(placement)), bytes)
  for (const edit of [b => b.write('X', 1211), b => b.writeDoubleLE(-22.5, 1226)]) {
    const changed = Buffer.from(bytes)
    edit(changed)
    const [updated, ...rest] = read([changed])
    assert.notDeepEqual(updated.placement, placement)
    assert.notEqual(updated.payloadDigest, dict.payloadDigest)
    assert.equal(updated.image_fnv, dict.image_fnv)
    assert.equal(seed(updated), seed(dict))
    assert.deepEqual(rest, records)
  }
})

test('placement rejects malformed versions, systems, names and partial or duplicate blocks', () => {
  rejects('geo', [
    [0, 1208, 0],
    [0, 1208, 2],
    [0, 1209, 3],
    [0, 1209, 0],
    [0, 1209, 2],
    [0, 1210, 0],
    [0, 1210, 255],
    [0, 1212, 255],
    [0, 1211, 0],
  ])
  const hosts = expected('geo')[0].placement.nodes
  hosts[1].name = hosts[0].name
  assert.throws(() => read([withPlacement(encodePlacement({ system: 1, nodes: hosts }))]), { code: 'BadName' })
  const dup = file('geo.bin')
  dup.write('Motu', 1322)
  assert.throws(() => read([dup]), WireError)
  const block = file('geo.bin').subarray(1208, 1342)
  for (let i = 1; i < block.length; i++) {
    assert.throws(() => read([withPlacement(block.subarray(0, i))]), WireError)
  }
  for (const extra of [Buffer.of(0), block]) {
    assert.throws(() => read([withPlacement(Buffer.concat([block, extra]))]), WireError)
  }
})

const nonfinite = [NaN, -Infinity, Infinity]
test('geo coordinates have inclusive bounds and preserve signed zero', () => {
  for (const [offset, key, bound] of [
    [1218, 'lat', 90],
    [1226, 'lon', 180],
  ]) {
    for (const n of [-bound, bound, -0, 0]) {
      const bytes = file('geo.bin')
      bytes.writeDoubleLE(n, offset)
      assert.equal(read([bytes])[0].placement.nodes[0][key], n)
    }
    const outside = bound + Number.EPSILON * bound
    for (const n of [-outside, outside, ...nonfinite]) {
      const bytes = file('geo.bin')
      bytes.writeDoubleLE(n, offset)
      assert.throws(() => read([bytes]), WireError)
    }
  }
})

test('placement preserves exact UTF-8 names, names-only records and extreme finite xyz', () => {
  const names = ['\uFEFFBOM', 'Z'.repeat(255), 'É', 'E\u0301', 'é', 'e\u0301']
  const nodes = names.map(name => ({ name }))
  const block = encodePlacement({ system: 0, nodes })
  const [namesOnly] = read([withPlacement(block)])
  assert.deepEqual(namesOnly.placement, { version: 1, system: 0, nodes })
  assert.throws(() => encodePlacement({ system: 0, nodes: [{ name: 'É'.repeat(128) }] }), RangeError)
  const xyz = nodes.map(({ name }) => ({
    name,
    x: Number.MAX_VALUE,
    y: -Number.MAX_VALUE,
    z: Number.MIN_VALUE,
  }))
  const encoded = encodePlacement({ system: 2, nodes: xyz })
  const [cartesian] = read([withPlacement(encoded)])
  assert.deepEqual(cartesian.placement, { version: 1, system: 2, nodes: xyz })
  for (let axis = 0; axis < 3; axis++) {
    for (const n of nonfinite) {
      const bad = Buffer.from(encoded)
      bad.writeDoubleLE(n, 3 + Buffer.byteLength(names[0]) + 8 * axis)
      assert.throws(() => read([withPlacement(bad)]), WireError)
    }
  }
  const [dict, ...rest] = split('retry')
  const placed = Buffer.concat([dict, encodePlacement({ system: 0, nodes: nodes.slice(0, 4) })])
  placed.writeUInt32LE(placed.length, 8)
  const [first, , , replacement] = read([placed, ...rest])
  assert.ok(first.placement)
  assert.ok(!('placement' in replacement))
})

test('tree, NVLS, broadcast, hierarchical and recursive labels keep their own phases and a positive step', () => {
  // The single fixture has one route (flow 0), no stages and no placement.
  const [dict] = split('single')
  const decode = (algorithm, phase, step, channel = 0) => {
    const stage = Buffer.alloc(36)
    stage[17] = algorithm
    stage[18] = phase
    stage.writeUInt32LE(channel, 24)
    stage.writeUInt32LE(step, 28)
    const bytes = Buffer.concat([dict, stage])
    bytes.writeUInt32LE(bytes.length, 8)
    bytes.writeUInt32LE(1, 108) // n_stages
    let out
    new Decoder(row => { out = row }).push(bytes)
    return out.stages[0]
  }
  for (const phase of [6, 7]) {
    for (const algorithm of [0, 5, 10]) assert.equal(decode(algorithm, phase, 0).phase, phase)
    assert.throws(() => decode(11, phase, 1), /BadCollective/)
    assert.throws(() => decode(0, phase, 0, 1), /BadCollective/)
  }
  for (const phase of [4, 5]) assert.equal(decode(5, phase, 1).phase, phase)
  for (const [id, phase] of [[6, 0], [6, 1], [7, 0], [8, 1], [9, 0], [9, 1], [10, 5], [11, 4], [11, 5]]) {
    assert.equal(decode(id, phase, 3).phase, phase)
  }
  for (const row of [
    [5, 3, 1], [4, 4, 1], [5, 4, 0], [6, 4, 1],
    [6, 0, 0], [7, 1, 2], [8, 0, 2], [9, 0, 0], [9, 2, 1], [10, 0, 1], [10, 4, 2], [11, 3, 1], [11, 5, 0], [12, 5, 1]
  ]) {
    assert.throws(() => decode(...row), /BadCollective/)
  }
})
