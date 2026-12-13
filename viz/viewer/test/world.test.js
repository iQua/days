import test from 'node:test'
import assert from 'node:assert/strict'
import { Group, Matrix4 } from 'three'
import { installPlatforms } from '../assets.js'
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
test('a Clos half-row holds the actual hosts of its leaf in independent eight-GPU racks', () => {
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

test('Clos half-rows face across alternating aisles with leaf 01 at the front corner', () => {
  const plan = build('clos')
  const { pods, spines, positions } = plan
  const rows = new Map()
  for (const p of pods) {
    const { x, z } = p
    const xs = p.racks.map(r => positions[r[0]][0])
    assert.ok(xs.every((v, i) => i === 0 || Math.abs(v) < Math.abs(xs[i - 1])))
    assert.ok(xs.every(v => Math.sign(v) === Math.sign(x) && Math.abs(v) < Math.abs(x)))
    assert.ok(p.racks.flat().every(i => positions[i][2] === z))
    if (rows.has(z)) assert.equal(p.angle, rows.get(z))
    rows.set(z, p.angle)
  }
  assert.equal(rows.size, 8)
  assert.equal(positions[pods[0].index][0], Math.min(...positions.map(p => p[0])))
  assert.equal(pods[0].z, Math.max(...rows.keys()))
  const spineZ = spines[0].z
  assert.ok(spines.every(s => s.z === spineZ))
  assert.ok(!rows.has(spineZ) && Math.min(...rows.keys()) < spineZ && spineZ < Math.max(...rows.keys()))
  rows.set(spineZ, spines[0].angle)
  const ordered = [...rows.keys()].sort((a, b) => b - a)
  ordered.forEach((z, i) => assert.equal(rows.get(z), (i % 2) * Math.PI))
})

test('the rectangular hall uses only batched boxes and stays within its scenery budget', () => {
  const layer = new Group()
  const solids = installPlatforms(layer, build('clos'))
  assert.equal(solids.filter(s => s.floor).length, 1)
  assert.ok(layer.children.every(m => m.isInstancedMesh && m.geometry.type === 'BoxGeometry'))
  assert.ok(layer.children.reduce((n, m) => n + m.count, 0) <= 768)
  // A rounding difference here can put a vertical departure inside a rail.
  const rendered = new Set()
  const matrix = new Matrix4()
  for (const mesh of layer.children)
    for (let i = 0; i < mesh.count; i++) {
      mesh.getMatrixAt(i, matrix)
      rendered.add(matrix.elements.join())
    }
  assert.ok(solids.every(s => rendered.has(s.matrix.elements.join())))
})

test('incomplete rack membership and multi-homed hosts retain the structural layout', () => {
  const { d } = build('clos')
  const job = layout(d)
  d.hardware[0].has_server = 0
  assert.equal(worldPlan(d, d.groups, job).positions, job.positions)
  d.hardware[0].has_server = 1
  d.links[0].to++
  assert.equal(worldPlan(d, d.groups, job).positions, job.positions)
})
