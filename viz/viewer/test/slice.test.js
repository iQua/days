import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import test from 'node:test'
import { Decoder } from '../decoder.js'
import { layout } from '../layout.js'
import { worldPlan } from '../world.js'
import { generate } from './generate.js'

const options = { topology: 'clos', slice: true, rounds: 1 }

function recording(dimensions) {
  const bytes = Buffer.concat(generate({ ...options, ...dimensions }))
  const records = []
  const decoder = new Decoder(r => records.push(r))
  decoder.push(bytes)
  decoder.finish()
  assert.deepEqual(
    records.map(r => r.type),
    ['dict', 'round', 'end'],
  )
  return { bytes, dict: records[0], round: records[1], end: records[2] }
}

test('default Clos slice retains its original bytes apart from the random run ID', () => {
  const hash = createHash('sha256')
  for (const record of generate(options)) hash.update(record.fill(0, 16, 24))
  assert.equal(hash.digest('hex'), '03951c6578d7322de2b1086e307810ef396546cd82a2e88ee658170b4cc37161')
})

for (const spines of [29, 30]) {
  test('wide Clos with ' + spines + ' spines preserves TX L256 and its measured queue', () => {
    const { bytes, dict: d, round, end } = recording({ spines })
    assert.equal(bytes.length, spines === 29 ? 395680 : 397880)
    assert.equal(d.n_hw, 2064 + spines)
    assert.equal(d.n_links, 4096 + 32 * spines)
    assert.equal(d.n_groups, 96)
    assert.equal(d.lps[d.links[256].sender].hw, 2048)
    assert.equal(d.links[256].to, 2064)
    assert.deepEqual(d.groups[2], [256])
    assert.equal(round.rows[2].wait, 38872n)
    assert.equal(end.digest, spines === 29 ? 0x1bf2eb39aec6edaan : 0x74f537fdb8f867edn)
  })
}

test('custom halls keep finite positions, complete groups and a measured two-leaf route', () => {
  for (const [leaves, spines, gpusPerLeaf] of [
    [8, 4, 8],
    [13, 31, 16],
    [64, 64, 8],
  ]) {
    const { dict: d } = recording({ leaves, spines, gpusPerLeaf })
    const gpus = leaves * gpusPerLeaf
    assert.equal(d.n_hw, gpus + leaves + spines)
    assert.equal(d.n_links, 2 * leaves * (gpusPerLeaf + spines))
    assert.equal(d.n_groups, 6 * leaves)
    assert.equal(new Set(d.groups.flat()).size, d.n_links)
    const ports = d.groups.filter(g => g.length === 1).flat()
    assert.equal(ports.length, 2 * leaves)
    for (const hops of [d.routes[0].forward, d.routes[0].reverse]) {
      assert.equal(hops.length, 4)
      assert.ok(hops.slice(1, 3).every(i => ports.includes(i)))
    }
    const plan = worldPlan(d, d.groups, layout(d))
    assert.equal(plan.hall.rows.length, Math.ceil(leaves / 2) + 1)
    assert.equal(plan.positions.length, d.n_hw)
    assert.ok(plan.positions.flat().every(Number.isFinite))
  }
})

test('custom dimensions require a Clos slice and complete rack sizes', () => {
  assert.throws(() => generate({ topology: 'clos', spines: 8 }), RangeError)
  for (const invalid of [{ leaves: 7 }, { spines: 65 }, { gpusPerLeaf: 9 }]) {
    assert.throws(() => generate({ ...options, ...invalid }), RangeError)
  }
})

function slice(rounds) {
  const records = []
  const decoder = new Decoder(r => records.push(r))
  for (const frame of generate({ topology: 'clos', slice: true, rounds, provisional: true })) {
    decoder.message(frame)
  }
  decoder.finish()
  assert.ok(records.slice(0, -1).every(r => r.flags === 1))
  assert.equal(records.pop().type, 'end')
  return records
}

test('live Clos keeps the same links and exposes one measured duplex uplink per leaf', () => {
  const [d] = slice(1)
  assert.equal(d.n_hw, 2072)
  assert.equal(d.n_links, 4352)
  assert.equal(d.n_groups, 96)
  const ports = d.groups.filter(g => g.length === 1).flat()
  assert.equal(ports.length, 32)
  const endpoints = i => [d.lps[d.links[i].sender].hw, d.links[i].to]
  for (let i = 0; i < 16; i++) {
    const spine = i % 8
    const up = 272 * i + 256 + spine
    assert.deepEqual(ports.slice(2 * i, 2 * i + 2), [up, up + 8])
    assert.deepEqual(endpoints(up), [2048 + i, 2064 + spine])
    assert.deepEqual(endpoints(up + 8), [2064 + spine, 2048 + i])
  }
  const route = d.routes[0]
  const path = hops => [endpoints(hops[0])[0], ...hops.map(i => endpoints(i)[1])]
  assert.deepEqual(path(route.forward), [0, 2048, 2064, 2056, 1024])
  assert.deepEqual(path(route.reverse), [1024, 2056, 2064, 2048, 0])
  for (const hops of [route.forward, route.reverse]) {
    assert.ok(hops.slice(1, -1).every(i => ports.includes(i)))
  }
})

test('individual uplinks stay busy with smooth queue cycles and delayed pause reception', () => {
  const [d, ...rounds] = slice(360)
  const ports = d.groups.flatMap((g, i) => (g.length === 1 ? [i] : []))
  assert.ok(new Set(ports.map(i => rounds[0].rows[i].wait)).size > 12)
  for (const i of ports) {
    const series = rounds.map(r => r.rows[i])
    const waits = series.map(s => Number(s.wait))
    assert.equal(Math.min(...waits), 2000)
    assert.equal(Math.max(...waits), 60000)
    assert.ok(series.some(s => s.marks) && series.some(s => s.xoff) && series.some(s => s.xon))
    for (const [j, row] of series.entries()) {
      assert.ok(row.busy * 10n >= 7n * d.lookahead)
      if (!j) continue
      assert.ok(Math.abs(waits[j] - waits[j - 1]) <= 650)
      const prev = series[j - 1]
      assert.equal(!!row.paused, !!prev.xoff || (!!prev.paused && !prev.xon))
    }
  }
})
