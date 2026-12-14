import assert from 'node:assert/strict'
import test from 'node:test'
import { generate } from './generate.js'

test('small fixture has a direction per row and a single committed attempt', () => {
  const [dict, ...updates] = generate()
  assert.equal(dict[83], 0)
  assert.equal(dict[84], 0)
  assert.equal(dict.readUInt32LE(96), 24)
  assert.equal(dict.readUInt32LE(100), 0)
  assert.equal(updates.length, 21)
  assert.ok(updates.every(b => b[7] === 0))
  const end = updates.pop()
  assert.equal(end[6], 5)
  assert.equal(end.readBigUInt64LE(32), 20n)
  assert.equal(end.readBigUInt64LE(72), updates.at(-1).readBigUInt64LE(80))
  assert.ok(updates.every(b => b[6] === 2 && b.length === 88 + 32 * 24))
})

test('2K has 64 fixed groups covering both directions on both tiers', () => {
  const [dict, round] = generate({ gpus: 2048, rounds: 1 })
  assert.equal(dict[83], 1)
  assert.equal(dict.readUInt32LE(88), 2048 + 16 + 8)
  assert.equal(dict.readUInt32LE(92), 4352)
  assert.equal(dict.readUInt32LE(96), 4352)
  assert.equal(dict.readUInt32LE(100), 64)
  assert.equal(round.length, 2136)
  // First 128 members repeat initial busy times 0, 2, …, 14 ns. The row
  // reports only the peak. Count 3,358 synthetic payloads and 52 commands
  // across the fabric, without treating every member of a busy row as active.
  assert.equal(round.readBigUInt64LE(88), 14n)
  assert.equal(round.readBigUInt64LE(72), 3410n)
  let p = 116 + 24 * 2072 + 16 * 4352 + 48 * 4352
  let link = 0
  for (let leaf = 0; leaf < 16; leaf++) {
    for (const members of [128, 128, 8, 8]) {
      assert.equal(dict.readUInt32LE(p), members)
      p += 4
      for (let i = 0; i < members; i++, p += 4) assert.equal(dict.readUInt32LE(p), link++)
    }
  }
  assert.equal(link, 4352)
  assert.equal(p, dict.length)
})

test('2K groups reduce end gauges and decisions at the correct owners', () => {
  const [, ...updates] = generate({ gpus: 2048, rounds: 50 })
  // 128 GPU-to-leaf members in eight phases. The busiest direction and
  // deepest queue differ. Priorities 4–7 have received XOFF, 3 has not.
  const ingress = updates[49].subarray(88, 120)
  assert.equal(ingress.readBigUInt64LE(0), 100n)
  assert.equal(ingress.readBigUInt64LE(8), 12000n)
  assert.equal(ingress.readUInt32LE(16), 0)
  assert.equal(ingress.readUInt32LE(20), 16)
  assert.equal(ingress.readUInt32LE(24), 0)
  assert.equal(ingress[28], 0xf0)
  // The same phase on leaf-to-GPU links allows marks but no PFC monitor.
  const egress = updates[36].subarray(120, 152)
  assert.equal(egress.readUInt32LE(16), 16)
  assert.equal(egress.readUInt32LE(20), 0)
  assert.equal(egress[28], 0)
})

test('invalidated attempt, snapshot and winning END agree with the unshed run', () => {
  const full = generate({ rounds: 12 })
  const records = generate({ rounds: 12, gap: true, retry: true, provisional: true })
  records.forEach((b, i) => {
    assert.equal(b.readUInt32LE(8), b.length)
    assert.equal(b.readBigUInt64LE(16), records[0].readBigUInt64LE(16))
    assert.equal(b.readBigUInt64LE(24), BigInt(i))
    assert.equal(b.readUInt32LE(12), i < 3 ? 0 : 1)
    assert.equal(b[7], b[6] === 5 ? 0 : 1)
  })
  assert.deepEqual(
    records.slice(0, 5).map(b => b[6]),
    [1, 2, 6, 1, 2],
  )
  assert.deepEqual(records[1].subarray(32), records[4].subarray(32))
  const gap = records.findIndex(b => b[6] === 3)
  const snapshot = records[gap + 1]
  assert.equal(snapshot[6], 4)
  const resume = Number(snapshot.readBigUInt64LE(32))
  assert.equal(records[gap].readBigUInt64LE(40), BigInt(resume))
  assert.equal(snapshot.readBigUInt64LE(88), full[resume].readBigUInt64LE(80))
  const prefix = full.slice(1, resume + 1)
  const sum = offset => prefix.reduce((n, b) => n + b.readBigUInt64LE(offset), 0n)
  assert.equal(snapshot.readBigUInt64LE(56), sum(64))
  assert.equal(snapshot.readBigUInt64LE(72), sum(72))
  for (let i = 0; i < 24; i++) {
    const p = 96 + 80 * i
    const row = 88 + 32 * i
    assert.equal(snapshot.readBigUInt64LE(p), sum(row))
    assert.equal(snapshot.readBigUInt64LE(p + 16), full[resume].readBigUInt64LE(row + 8))
    assert.equal(snapshot[p + 24], full[resume][row + 28])
    for (let j = 0; j < 3; j++) {
      const n = prefix.reduce((acc, b) => acc + b.readUInt32LE(row + 16 + 4 * j), 0)
      assert.equal(snapshot.readBigUInt64LE(p + 32 + 16 * j), BigInt(n))
    }
  }
  assert.deepEqual(records.at(-1).subarray(32), full.at(-1).subarray(32))
})
