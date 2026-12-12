import assert from 'node:assert/strict'
import test from 'node:test'
import { Decoder } from '../decoder.js'
import { generate } from './generate.js'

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
