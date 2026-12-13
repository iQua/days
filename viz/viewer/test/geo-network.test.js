import assert from 'node:assert/strict'
import test from 'node:test'
import { Decoder } from '../decoder.js'
import { generate } from './generate.js'

function read(topology, rounds = 2) {
  const frames = []
  const decoder = new Decoder(r => frames.push(r))
  for (const frame of generate({ topology, rounds, provisional: true })) decoder.message(frame)
  decoder.finish()
  assert.equal(frames.pop().type, 'end')
  assert.equal(frames[0].backend, 0)
  assert.equal(frames[0].placement.system, 1)
  return frames
}

function pairs(d, count) {
  assert.equal(d.n_hw, count * 2)
  for (let i = 0; i < count; i++) {
    assert.deepEqual(d.placement.nodes[i], d.placement.nodes[count + i])
    for (const kind of [0, 1]) {
      const h = d.hardware[count * kind + i]
      assert.equal(h.kind, kind)
      assert.equal(h.id, BigInt(i))
    }
    const link = d.links[i]
    assert.equal(d.lps[link.sender].hw, i)
    assert.equal(link.to, i + count)
    assert.equal(link.propagation, 2000000n)
    assert.equal(link.rate, 100000000n)
  }
}

test('Abilene retains OV endpoints, rates, propagation and a coast-to-coast route', () => {
  const [d, ...rounds] = read('abilene', 360)
  pairs(d, 11)
  assert.equal(d.n_links, 50)
  assert.equal(d.mode, 0)
  assert.equal(d.lookahead, 1317537n)
  assert.deepEqual(d.placement.nodes[11], { name: 'New York', lat: 40.71427, lon: -74.00597 })
  const link = d.links[16]
  assert.equal(link.propagation, 1317536n)
  assert.equal(link.rate, 9953280000n)
  const path = hops => hops.map(i => d.placement.nodes[d.links[i].to].name)
  const sites = ['Seattle', 'Denver', 'Kansas City', 'Indianapolis', 'Chicago', 'New York']
  assert.deepEqual(path(d.routes[0].forward), [...sites, 'New York'])
  assert.deepEqual(path(d.routes[0].reverse), [...sites.toReversed(), 'Seattle'])
  for (const [i, link] of d.links.entries()) {
    const samples = rounds.map(r => r.rows[i])
    assert.ok(samples.every(s => s.busy > 0n && s.wait > 0n))
    assert.ok(new Set(samples.map(s => s.wait)).size > 100)
    assert.equal(
      samples.some(s => s.marks),
      !!d.hardware[d.lps[link.sender].hw].kind,
    )
    assert.equal(
      samples.some(s => s.xoff),
      !!d.hardware[link.to].kind,
    )
    assert.equal(
      samples.some(s => s.xon),
      !!d.hardware[link.to].kind,
    )
  }
})

test('OV globe preserves 512 site pairs, independent of the 2000-router scale extension', () => {
  const [d] = read('globe')
  pairs(d, 512)
  assert.equal(d.n_links, 3754)
  assert.equal(d.lookahead, 1256079n)
  assert.equal(d.links[1869].propagation, 1255999n)
  assert.equal(d.links.filter(l => l.rate === 50000000n).length, 256)
  assert.deepEqual(d.placement.nodes[511], { name: 'Site 511', lat: 67.31576, lon: 72.162503 })
  const [scale] = read('globe2000')
  assert.equal(scale.n_hw, 2000)
  assert.ok(scale.hardware.every(h => h.kind === 1))
  assert.deepEqual(scale.placement.nodes.slice(0, 512), d.placement.nodes.slice(0, 512))
  for (const graph of [d, scale]) {
    assert.ok(graph.n_groups >= 128 && graph.n_groups <= 200)
    assert.ok(graph.groups.filter(g => g.length === 1).length >= 32)
  }
})
