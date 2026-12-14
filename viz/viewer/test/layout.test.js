import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { Decoder } from '../decoder.js'
import { arc, layout, project } from '../layout.js'
import { generate } from './generate.js'

function fixture(topology) {
  let dict
  const decoder = new Decoder(r => {
    if (r.type === 'dict') dict = r
  })
  for (const bytes of generate({ topology, rounds: 1 })) decoder.message(bytes)
  decoder.finish()
  return dict
}

function check(points) {
  for (const point of points) {
    assert.equal(point.length, 3)
    assert.ok(point.every(Number.isFinite))
  }
}

function placed(system, nodes) {
  return { hardware: nodes.map(() => ({ kind: 1 })), placement: { version: 1, system, nodes } }
}

test('geographic coordinates take precedence and use north up and east right', () => {
  const d = placed(1, [
    { lat: 0, lon: 0 },
    { lat: 0, lon: 90 },
    { lat: 90, lon: 0 },
    { lat: 0, lon: 0 },
  ])
  const globe = layout(d)
  assert.equal(globe.kind, 'globe')
  assert.deepEqual(
    globe.positions.map(p => p.map(Math.round)),
    [
      [0, 0, 100],
      [100, 0, 0],
      [0, 100, 0],
      [0, 0, 100],
    ],
  )
  const map = layout(d, { map: true })
  assert.equal(map.kind, 'map')
  assert.deepEqual(map.positions, [
    [0, 0, 0],
    [50, 0, 0],
    [0, 50, 0],
    [0, 0, 0],
  ])
})

test('geo golden and WAN links follow actual endpoints and split at the dateline', () => {
  let geo
  const decoder = new Decoder(r => {
    if (r.type === 'dict') geo = r
  })
  decoder.push(readFileSync(new URL('../../golden/geo.bin', import.meta.url)))
  decoder.finish()
  const wan = fixture('wan')
  assert.equal(wan.n_hw, 40)
  for (const dict of [geo, wan]) {
    for (const map of [false, true]) {
      const { positions } = layout(dict, { map })
      if (dict === geo) {
        assert.deepEqual(positions[0], positions[2])
        assert.deepEqual(positions[1], positions[3])
      }
      let wraps = 0
      for (const { sender, to } of dict.links) {
        const a = positions[dict.lps[sender].hw]
        const b = positions[to]
        const paths = arc(a, b, map)
        for (const path of paths) check(path)
        assert.deepEqual(paths[0][0], a)
        assert.deepEqual(paths.at(-1).at(-1), b)
        if (paths.length > 1) wraps++
      }
      assert.equal(wraps > 0, map)
    }
  }
})

test('great circles lift above the surface, split at the seam and handle singular endpoints', () => {
  for (const [start, end] of [
    [
      [60, 170],
      [60, -170],
    ],
    [
      [60, -170],
      [60, 170],
    ],
    [
      [0, 0],
      [0, 180],
    ],
    [
      [35, 2],
      [-35, -178],
    ],
    [
      [15, 16],
      [15, 16],
    ],
    [
      [90, 45],
      [-90, 0],
    ],
    [
      [20, -180],
      [20, 180],
    ],
    [
      [0, 180],
      [20, -172],
    ],
  ]) {
    const [points] = arc(project(...start), project(...end))
    check(points)
    assert.ok(points.slice(1, -1).every(p => Math.hypot(...p) > 100))
    const paths = arc(project(...start, true), project(...end, true), true)
    for (const path of paths) {
      check(path)
      assert.ok(path.length > 1)
      for (let i = 1; i < path.length; i++) assert.ok(Math.abs(path[i][0] - path[i - 1][0]) <= 100 + 1e-8)
    }
  }
  const [west, east] = arc(project(60, 170, true), project(60, -170, true), true)
  assert.equal(west.at(-1)[0], 100)
  assert.equal(east[0][0], -100)
  assert.deepEqual(west.at(-1).slice(1), east[0].slice(1))
  assert.ok(east[0][1] > 60 / 1.8 && east[0][2] > 0)
  const [antipodes] = arc(project(0, 0, true), project(0, 180, true), true)
  for (let i = 1; i < antipodes.length; i++) {
    assert.ok(Math.abs(antipodes[i][0] - antipodes[i - 1][0]) < 1)
  }
})

test('XYZ fits uniformly, including extreme finite values and co-located sites', () => {
  for (const n of [Number.MIN_VALUE, 10, Number.MAX_VALUE]) {
    const d = placed(
      2,
      [
        [-n, 0, n],
        [0, n, n],
        [n, 0, n],
        [n, 0, n],
      ].map(([x, y, z]) => ({ x, y, z })),
    )
    const { kind, positions } = layout(d)
    assert.equal(kind, 'xyz')
    check(positions)
    assert.deepEqual(positions[2], positions[3])
    assert.ok(positions[0][0] < 0 && positions[2][0] > 0)
    assert.equal(positions[2][0], positions[1][1] - positions[0][1])
    assert.ok(positions.every(p => p[2] === 0))
  }
  const tiny = placed(
    2,
    [0, Number.MIN_VALUE].map(y => ({ x: Number.MAX_VALUE, y, z: 0 })),
  )
  assert.deepEqual(layout(tiny).positions, [
    [0, -100, 0],
    [0, 100, 0],
  ])
})

test('Clos layers use tiers or host BFS when only names are supplied', () => {
  const d = fixture('clos')
  const a = layout(d)
  assert.equal(a.kind, 'tiered')
  const unknown = d.hardware.map(hw => ({ ...hw, tier: 0 }))
  const names = { system: 0, nodes: unknown.map((_, i) => ({ name: String(i) })) }
  assert.deepEqual(layout({ ...d, hardware: unknown, placement: names }).positions, a.positions)
  assert.equal(new Set(a.positions.map(p => p[1])).size, 3)
  assert.equal(new Set(a.positions.map(p => p.join(','))).size, 2072)
  check(a.positions)
})

for (const topology of ['torus', 'dragonfly']) {
  test(topology + ' detected by structure even after hardware permutation', () => {
    const d = fixture(topology)
    const index = i => (7 * i + 1) % d.n_hw
    const hardware = []
    d.hardware.forEach((hw, i) => {
      hardware[index(i)] = hw
    })
    const permuted = {
      hardware,
      lps: d.lps.map(lp => ({ hw: index(lp.hw) })),
      links: d.links.map(link => ({ ...link, to: index(link.to) })),
    }
    for (const dict of [d, permuted]) {
      const a = layout(dict)
      assert.equal(a.kind, topology)
      assert.deepEqual(layout(dict).positions, a.positions)
      check(a.positions)
      assert.equal(new Set(a.positions.map(p => p.join(','))).size, d.n_hw)
    }
  })
}

test('2,000-node overlay is progressively refined, deterministic, seeded and spatially coherent', () => {
  const d = fixture('overlay')
  const updates = []
  const a = layout(d, { seed: 42, onUpdate: (points, done) => updates.push({ points, done }) })
  assert.equal(a.kind, 'force')
  assert.ok(updates.length > 1 && updates.at(-1).done)
  for (const { points } of updates) check(points)
  assert.notDeepEqual(updates[0].points, a.positions)
  const cached = layout(d, { seed: 42, onUpdate: () => assert.fail('cached layout recalculated') })
  assert.deepEqual(cached.positions, a.positions)
  assert.deepEqual(layout({ ...d }, { seed: 42 }).positions, a.positions)
  assert.notDeepEqual(layout(d, { seed: 43 }).positions, a.positions)
  const distance = (a, b) => Math.hypot(...a.map((v, i) => v - b[i]))
  const lengths = d.links.map(l => distance(a.positions[d.lps[l.sender].hw], a.positions[l.to]))
  assert.ok(lengths.reduce((a, b) => a + b) / lengths.length < 25)
})
