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
  assert.ok(
    dict.links.some(({ sender, to }) => Math.abs(nodes[dict.lps[sender].hw].lon - nodes[to].lon) > 180),
  )
  assert.ok(new Set(dict.links.map(l => l.propagation)).size > 1)
})

test('XYZ placement forms a regular icosahedron with a pole-to-pole path', () => {
  const { dict, adjacent } = graph('xyz', 12)
  assert.equal(dict.placement.system, 2)
  const { nodes } = dict.placement
  assert.equal(new Set(nodes.map(n => n.name)).size, 12)
  assert.ok(adjacent.every(peers => peers.size === 5))
  for (const axis of ['x', 'y', 'z']) assert.ok(new Set(nodes.map(n => n[axis])).size >= 4)
  const lengths = dict.links.map(link => {
    const a = nodes[dict.lps[link.sender].hw]
    const b = nodes[link.to]
    return Math.hypot(a.x - b.x, a.y - b.y, a.z - b.z)
  })
  assert.ok(Math.max(...lengths) - Math.min(...lengths) < 1e-12)
  const route = dict.routes[0]
  assert.equal(route.forward.length, 3)
  assert.equal(nodes[dict.lps[route.source].hw].name, 'Polaris')
  assert.equal(nodes[dict.lps[route.target].hw].name, 'Canopus')
})

test('every named demo repeats its measurements and provides a bidirectional route', () => {
  for (const topology of [
    'clos',
    'fat-tree',
    'torus',
    'dragonfly',
    'wan',
    'overlay',
    'xyz',
    'abilene',
    'globe',
    'globe2000',
  ]) {
    const recorded = generate({ topology, rounds: 2 })
    const live = generate({ topology, rounds: 2, provisional: true })
    const records = []
    const decoder = new Decoder(r => records.push(r))
    for (const [i, bytes] of live.entries()) {
      decoder.message(bytes)
      // Each new run has a fresh ID. Only the transport header changes.
      assert.deepEqual(bytes.subarray(32), recorded[i].subarray(32), topology)
      assert.equal(bytes[7], bytes[6] === 5 ? 0 : 1)
      assert.equal(recorded[i][7], 0)
    }
    decoder.finish()
    const [dict] = records
    assert.equal(dict.n_routes, 1, topology)
    const { forward, reverse } = dict.routes[0]
    assert.ok(forward.length >= 2, topology)
    const endpoints = i => [dict.lps[dict.links[i].sender].hw, dict.links[i].to]
    assert.deepEqual(forward.map(endpoints).flat().reverse(), reverse.map(endpoints).flat(), topology)
  }
})

test('four-port fat tree forces structural layering without any tier hint', async () => {
  const { dict, adjacent } = graph('fat-tree', 36)
  assert.ok(dict.hardware.every(h => !h.tier))
  assert.equal(dict.n_links, 96)
  assert.equal(dict.routes[0].forward.length, 6)
  assert.ok(adjacent.slice(16).every(v => v.size === 4))
  const { layout } = await import('../layout.js')
  const job = layout(dict)
  assert.equal(job.kind, 'tiered')
  assert.equal(new Set(job.positions.map(p => p[1])).size, 4)
})
