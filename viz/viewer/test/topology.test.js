import assert from 'node:assert/strict'
import test from 'node:test'
import { Decoder } from '../decoder.js'
import { generate } from './generate.js'

function graph(topology, count) {
  const records = []
  const decoder = new Decoder(r => records.push(r))
  for (const b of generate({ topology, rounds: 5 })) decoder.message(b)
  decoder.finish()
  const [dict, round] = records
  assert.equal(dict.n_hw, count)
  assert.equal(dict.backend, 0)
  assert.ok(round.rows.some(row => row.busy > 0n))
  assert.ok(round.rows.some(row => row.wait > 0n))
  const adjacent = dict.hardware.map(() => new Set())
  for (const link of dict.links) {
    const from = dict.lps[link.sender].hw
    assert.notEqual(from, link.to)
    assert.ok(!adjacent[from].has(link.to))
    adjacent[from].add(link.to)
  }
  const connected = new Set([0])
  for (const from of connected) {
    for (const to of adjacent[from]) {
      assert.ok(adjacent[to].has(from))
      connected.add(to)
    }
  }
  assert.equal(connected.size, count)
  return { dict, adjacent }
}

test('Clos fixture selects the original 2048-GPU groups', () => {
  const { dict } = graph('clos', 2072)
  assert.equal(dict.n_links, 4352)
  assert.equal(dict.n_groups, 64)
})

test('5 × 5 × 5 torus wraps along all three axes', () => {
  const { adjacent } = graph('torus', 125)
  assert.ok(adjacent.every(peers => peers.size === 6))
  assert.deepEqual(adjacent[0], new Set([1, 4, 5, 20, 25, 100]))
})

test('dragonfly has nine four-router cliques and one global edge per pair', () => {
  const { adjacent } = graph('dragonfly', 72)
  for (let i = 0; i < 36; i++) {
    assert.deepEqual(adjacent[i], new Set([i + 36]))
    assert.equal(adjacent[i + 36].size, 6)
  }
  for (let i = 36; i < 72; i += 4) {
    const counts = Array(9).fill(0)
    for (const peers of adjacent.slice(i, i + 4)) {
      for (const peer of peers) if (peer >= 36) counts[Math.floor((peer - 36) / 4)]++
    }
    assert.equal(counts[(i - 36) / 4], 12)
    assert.equal(counts.filter(n => n === 1).length, 8)
  }
})

test('2000-router geometric overlay is connected and repeatable, with singleton detail', () => {
  const { dict, adjacent } = graph('overlay', 2000)
  assert.ok(adjacent.every(peers => peers.size >= 4))
  assert.ok(dict.hardware.every(hw => hw.kind === 1 && hw.tier === 0))
  assert.ok(!('placement' in dict))
  assert.ok(dict.groups.some(g => g.length > 1))
  assert.ok(dict.groups.filter(g => g.length === 1).length >= 16)
  const make = () => generate({ topology: 'overlay', rounds: 1 })[0].subarray(32)
  assert.deepEqual(make(), make())
})

test('synthetic WAN has named sites, a transcontinental route and a date-line crossing', () => {
  const { dict } = graph('wan', 40)
  assert.equal(dict.placement.system, 1)
  const { nodes } = dict.placement
  assert.equal(new Set(nodes.map(n => n.name)).size, 40)
  const route = dict.routes[0]
  assert.equal(nodes[dict.lps[route.source].hw].name, 'Los Angeles')
  assert.equal(nodes[dict.lps[route.target].hw].name, 'Sydney')
  assert.ok(route.forward.length > 1)
  assert.ok(dict.links.some(({ sender, to }) => Math.abs(nodes[dict.lps[sender].hw].lon - nodes[to].lon) > 180))
  assert.ok(new Set(dict.links.map(l => l.propagation)).size > 1)
})
