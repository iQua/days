import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { Decoder, seed } from '../decoder.js'
import { Store } from '../store.js'
import { readHeader, readRecord } from '../wire.js'

// Section 7, revision 1. These absolute offsets intentionally do not depend
// on the implementation's layouts. The original fixtures remain untouched.
function mutate(name, edits) {
  const b = readFileSync(new URL(`../../golden/${name}.bin`, import.meta.url))
  for (const [offset, value, width = 8] of edits) {
    if (width < 8) b.writeUIntLE(value, offset, width)
    else {
      b.writeBigUInt64LE(BigInt(value), offset)
      if (width === 16) b.writeBigUInt64LE(0n, offset + 8)
    }
  }
  if (name === 'recovery' && edits.some(([p]) => p >= 648 && p < 928)) {
    let digest = 0x4636da3017512429n
    function feed(bytes) {
      for (const byte of bytes) digest = BigInt.asUintN(64, (digest ^ BigInt(byte)) * 0x100000001b3n)
    }
    feed(b.subarray(680, 728))
    for (let i = 736; i < 928; i += 32) feed(b.subarray(i, i + 29))
    b.writeBigUInt64LE(digest, 728)
  }
  return b
}

const limits = last => [600, 700, 800, last].map((limit, i) => [340 + 48 * (i + 2), limit])
const invalid = [
  [
    'single',
    992,
    'BadPartitionTotals',
    [
      [1280, 2000000],
      [1296, 3, 1],
    ],
  ],
  ['recovery', 980, 'BadWait', [[1332, 100001]]],
  ['recovery', 980, 'BadCommands', [[1124, 12, 16]]],
  ['recovery', 980, 'BadCommands', [[1124, 7, 16]]],
  [
    'recovery',
    648,
    'BadCommands',
    [
      [756, 1, 4],
      [856, 1, 4],
    ],
  ],
  ['recovery', 648, 'BadWait', [[840, 100001]]],
  ['retry', 716, 'BadWait', limits(899)],
]

for (const [name, offset, code, edits] of invalid) {
  const changes = edits.map(([at, value]) => `${at}=${value}`).join(', ')
  const title = `rejects ${name} edits ${changes} with ${code}`
  test('decoder ' + title, () => {
    const bytes = mutate(name, edits)
    const seen = []
    const decoder = new Decoder(r => seen.push(r))
    decoder.push(bytes.subarray(0, offset))
    const count = seen.length
    assert.throws(() => decoder.push(bytes.subarray(offset)), { name: 'WireError', code })
    assert.equal(seen.length, count, 'offending record escaped the decoder')
  })

  test('store ' + title, () => {
    const bytes = mutate(name, edits)
    const store = new Store({ live: true })
    new Decoder(r => store.accept(r)).push(bytes.subarray(0, offset))
    const { n_groups, n_links, k } = store.dict
    const rows = n_groups || n_links
    const tail = bytes.subarray(offset)
    const record = readRecord(tail, readHeader(tail, rows, k), rows, k)
    const before = [store.latest, store.length, store.current, store.snapshot]
    assert.throws(() => store.accept(record), { name: 'WireError', code })
    assert.deepEqual([store.latest, store.length, store.current, store.snapshot], before)
    assert.equal(store.end, null)
  })
}

function accept(bytes) {
  const store = new Store()
  const decoder = new Decoder(r => store.accept(r))
  decoder.push(bytes)
  decoder.finish()
  assert.ok(store.end)
  return store
}

test('recovery accepts the byte limit and subtracts previous commands from the snapshot', () => {
  assert.equal(accept(mutate('recovery', [[840, 100000]])).at(0).rows[3].wait, 100000n)
  const store = accept(
    mutate('recovery', [
      [1124, 7, 16],
      [756, 1, 4],
    ]),
  )
  assert.equal(store.snapshot.rows[0].xoff_total, 7n)
})

test('group waits use the maximum byte limit only when all members have byte limits', () => {
  accept(mutate('retry', limits(900)))
  accept(mutate('retry', [...limits(899), [340 + 48 * 5 + 8, 1, 1]]))
})

test('maximum-time send remains present and becomes the next rank’s local root', () => {
  const U = (1n << 64n) - 1n
  function words(b, offset, ...values) {
    for (const value of values) offset = b.writeBigUInt64LE(value, offset)
  }
  function record(tag, length, seq) {
    const b = Buffer.alloc(length)
    b.write('DVIZ')
    b.writeUInt16LE(1, 4)
    b[6] = tag
    b.writeUInt32LE(length, 8)
    words(b, 16, 5n, seq)
    return b
  }
  function oneByteHash(char) {
    return BigInt.asUintN(64, (0xcbf29ce484222325n ^ BigInt(char.charCodeAt(0))) * 0x100000001b3n)
  }

  const dict = record(1, 196, 0n)
  // u128 fields occupy a low word followed by a high word. E = U + 1.
  words(dict, 32, 1n, oneByteHash('I'), U, 0n, 1n, 25n)
  dict.set([1, 1, 1], 80)
  dict.writeUInt32LE(2, 88)
  dict.writeUInt32LE(2, 92)
  dict.writeUInt32LE(2, 112)
  dict.writeBigUInt64LE(1n, 140) // second host
  dict.writeBigUInt64LE(1n, 180) // second LP
  dict.writeUInt32LE(1, 188)
  dict.writeUInt32LE(1, 192)

  const send = record(2, 152, 1n)
  words(send, 32, 0n, U - 25n, U, 0n, 1n, 1n, 0x97b3ba28ce53e900n)
  words(send, 88, U - 25n, U, 1n)
  send[112] = 3

  const receive = record(2, 152, 2n)
  words(receive, 32, 1n, U, 0n, 1n, 1n, 0n, 0x562c886e6406a419n)
  words(receive, 120, U, 0n, 1n)
  receive[144] = 1

  const end = record(5, 96, 3n)
  words(end, 32, 2n, 2n, 0n, 1n, 0n, 0x562c886e6406a419n, 1n, oneByteHash('S'))

  const bytes = Buffer.concat([dict, send, receive, end])
  assert.equal(bytes.length, 596)
  assert.equal(
    createHash('sha256').update(bytes).digest('hex'),
    'd9c5f5016bfdd506df6e5173f4e4ef6e2a92c7ab96d539b0e0d29c5d6dfaf543',
  )
  const store = accept(bytes)
  assert.equal(store.dict.image_fnv, oneByteHash('I'))
  assert.equal(store.end.result_fnv, oneByteHash('S'))
  assert.equal(seed(store.dict), 0x2a9918d064d46bc9n)
  assert.equal(store.at(0).digest, 0x97b3ba28ce53e900n)
  assert.deepEqual(store.at(0).partitions[0], { local: U - 25n, sent: U, events: 1n, valid: 3 })
  assert.deepEqual(store.at(1).partitions[1], { local: U, sent: 0n, events: 1n, valid: 1 })
  assert.equal(store.at(1).h, U + 1n)
  assert.equal(store.end.digest, 0x562c886e6406a419n)
})
