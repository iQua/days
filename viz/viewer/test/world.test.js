import test from 'node:test'
import assert from 'node:assert/strict'
import { Decoder } from '../decoder.js'
import { layout } from '../layout.js'
import { projection } from '../store.js'
import { generate } from './generate.js'
import { worldPlan, signalSites } from '../world.js'

function build(topology) {
  let d
  new Decoder(r => {
    d = r
  }).push(generate({ topology, rounds: 1 })[0])
  return { d, ...worldPlan(d, projection(d, false), layout(d)) }
}
test('a Clos pod holds actual hosts under its leaf, in independent eight-GPU racks', () => {
  const { positions, d, edges, pods, spines } = build('clos')
  assert.equal(pods.length, 16)
  assert.equal(spines.length, 8)
  assert.equal(positions.length, 2072)
  assert.equal(new Set(positions.map(String)).size, 2072)
  for (const { racks, index } of pods) {
    assert.equal(racks.length, 16)
    for (const rack of racks) {
      assert.equal(rack.length, 8)
      assert.equal(new Set(rack.map(i => d.hardware[i].server)).size, 1)
      for (const i of rack) assert.equal(d.links.find(l => d.lps[l.sender].hw === i).to, index)
    }
  }
  assert.equal(edges.filter(e => e.peak).length, 64)
  assert.ok(
    edges.every(e => e.neutral || e.peak),
    'no inferred individual activity',
  )
  assert.ok(edges.every(e => e.points.flat().every(Number.isFinite)))
  assert.ok(edges.reduce((n, e) => n + e.points.length, 0) < 60000)
})
test('queue, ECN and received mask at sender, PFC emissions at the controlled ingress', () => {
  const edge = {
    points: [
      [1, 0, 0],
      [2, 0, 0],
      [3, 0, 0],
    ],
  }
  assert.deepEqual(signalSites(edge), [
    edge.points[0],
    edge.points[0],
    edge.points[2],
    edge.points[2],
    edge.points[0],
  ])
  assert.deepEqual(signalSites({ ...edge, neutral: true }), [])
})
test('placement takes precedence, including when a hardware tier looks like a Clos', () => {
  const { d } = build('clos')
  d.placement = { system: 2, nodes: d.hardware.map((_, i) => ({ x: i, y: 0, z: 0 })) }
  const l = layout(d)
  assert.deepEqual(worldPlan(d, projection(d, false), l).positions, l.positions)
})
