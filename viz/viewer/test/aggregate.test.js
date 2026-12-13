import assert from 'node:assert/strict'
import test from 'node:test'
import * as T from 'three'
import { Decoder } from '../decoder.js'
import { layout } from '../layout.js'
import { worldPlan } from '../world.js'
import { network } from '../geometry.js'
import { generate } from './generate.js'
import { retryXYZ, torusGroups } from './aggregate-fixtures.js'

test('a multi-leaf wire group has no physical owner, even if its first link is on a known leaf', () => {
  let d
  new Decoder(r => (d = r)).message(generate({ gpus: 8, rounds: 66 })[0])
  d.mode = 1
  d.groups = [[8, 9, 20, 21], ...d.links.flatMap((_, i) => ([8, 9, 20, 21].includes(i) ? [] : [[i]]))]
  const plan = worldPlan(d, d.groups, layout(d))
  assert.equal(plan.edges.filter(e => e.row === 0 && e.neutral).length, 4)
  assert.equal(plan.edges.filter(e => e.row === 0 && e.peak).length, 0)
})
test('wire-only signals occupy five group slots at the shared strip, no individual events', () => {
  let d
  new Decoder(r => (d = r)).message(generate({ topology: 'clos', slice: true, rounds: 1 })[0])
  const plan = worldPlan(d, d.groups, layout(d))
  const layer = new T.Group()
  const graphic = network(layer, d, plan, {})
  const rows = d.groups.map(() => ({ wait: 0n, busy: 0n, marks: 0, xoff: 0, xon: 0, paused: 0 }))
  Object.assign(rows[0], { wait: 3000n, marks: 1, xoff: 1, xon: 1, paused: 1 })
  graphic.update(rows, 100n, null, 0.016, true)
  assert.equal(layer.children.find(m => m.geometry.type === 'OctahedronGeometry').count, 0)
  const strip = plan.edges.find(e => e.peak && e.row === 0)
  const center = new T.Vector3(...strip.points[0]).lerp(new T.Vector3(...strip.points[1]), 0.5)
  const blocks = layer.children.find(m => m.geometry.type === 'BoxGeometry')
  const slots = new Set()
  for (let i = 0; i < blocks.count; i++) {
    const m = new T.Matrix4()
    blocks.getMatrixAt(i, m)
    const pos = new T.Vector3().setFromMatrixPosition(m)
    if (pos.distanceTo(center) < 1) slots.add(pos.toArray().join())
  }
  assert.equal(slots.size, 5)
})

test('two wire groups on one fan cannot share a meter or a hit target', () => {
  let d
  new Decoder(r => (d = r)).message(generate({ gpus: 8, rounds: 1 })[0])
  d.mode = 1
  d.groups = [[0, 1], [2, 3], ...d.links.slice(4).map((_, i) => [i + 4])]
  const plan = worldPlan(d, d.groups, layout(d))
  const meters = plan.edges.filter(e => e.peak).map(e => String(e.points))
  assert.equal(new Set(meters).size, meters.length)
  assert.equal(plan.edges.filter(e => e.neutral).length, 4)
})

test('an extra spine-to-spine direction does not claim a leaf dial', () => {
  let d
  new Decoder(r => (d = r)).message(generate({ gpus: 8, rounds: 1 })[0])
  const job = layout(d)
  d.links[10].to = 11
  const plan = worldPlan(
    d,
    d.links.map((_, i) => [i]),
    job,
  )
  assert.equal(plan.pods.length, 0)
  assert.ok(plan.edges.every(e => !e.port))
})

function aggregateScene(bytes) {
  const records = []
  const decoder = new Decoder(record => records.push(record))
  decoder.push(bytes)
  decoder.finish()
  const d = records.findLast(r => r.type === 'dict')
  const round = records.find(r => r.type === 'round' && r.attempt === d.attempt)
  const plan = worldPlan(d, d.groups, layout(d))
  const layer = new T.Group()
  network(layer, d, plan, {}).update(round.rows, round.h - round.f, null, 1 / 60, true)
  const blocks = layer.children.find(m => m.geometry.type === 'BoxGeometry')
  const centers = new Set()
  for (let i = 0; i < blocks.count; i++) {
    const m = new T.Matrix4()
    blocks.getMatrixAt(i, m)
    centers.add(
      m.elements
        .slice(12)
        .map(n => Math.round(n * 1e6))
        .join(),
    )
  }
  const stats = {
    strips: plan.edges.filter(e => e.peak).length,
    bars: blocks.count,
    positions: centers.size,
  }
  assert.equal(plan.edges.filter(e => e.neutral).length, d.n_links)
  return { d, round, stats, end: records.at(-1) }
}

test('retry with XYZ placement keeps G0 off the lid of c2 on the winning attempt', () => {
  const bytes = retryXYZ()
  assert.equal(bytes.length, 2240)
  const { d, round, stats } = aggregateScene(bytes)
  assert.equal(d.attempt, 1)
  assert.equal(d.length, 826)
  assert.equal(d.placement.nodes[2].name, 'c2')
  assert.deepEqual(d.groups[0], [0, 1])
  assert.equal(round.round, 0n)
  assert.equal(round.rows[0].wait, 600n)
  assert.equal(round.rows[0].paused, 0x88)
  assert.deepEqual(stats, { strips: 0, bars: 0, positions: 0 })
})

test('six torus groups sharing two centroids have no scene meters or peak hits', () => {
  const bytes = torusGroups()
  assert.equal(bytes.length, 54592)
  const { d, round, end, stats } = aggregateScene(bytes)
  assert.equal(d.n_hw, 125)
  assert.equal(end.digest, 0x702013e3e28ea70bn)
  assert.deepEqual(
    round.rows.map(r => r.marks),
    [0, 2, 2, 0, 0, 2],
  )
  assert.deepEqual(stats, { strips: 0, bars: 0, positions: 0 })
})

test('dedicated Clos strips clear gateway roofs and spine columns on a crowded ring', () => {
  let d
  new Decoder(r => (d = r)).message(generate({ topology: 'clos', rounds: 1 })[0])
  // With 30 spines the unbounded central ring used to reach the leaf pods.
  const job = layout(d)
  while (d.hardware.length < 2048 + 16 + 30) d.hardware.push({ ...d.hardware.at(-1), id: d.hardware.length })
  const plan = worldPlan(d, d.groups, job)
  const trunks = plan.edges.filter(
    e =>
      e.peak &&
      d.groups[e.row].every(
        i => d.hardware[d.lps[d.links[i].sender].hw].kind && d.hardware[d.links[i].to].kind,
      ),
  )
  assert.equal(trunks.length, 32)
  for (const e of trunks) {
    const line = new T.Line3(...e.points.map(p => new T.Vector3(...p)))
    // Portal roof reaches 6.755. A 6.32 × 5.64 column fits inside a
    // 4.24 radius. Leave room for the width of the group glyph as well.
    for (const s of plan.spines) {
      const center = new T.Vector3(...plan.positions[s.index])
      center.y = line.start.y
      assert.ok(line.closestPointToPoint(center, true, new T.Vector3()).distanceTo(center) > 4.4)
    }
    assert.ok(line.start.y > 6.755 && line.end.y > 6.755)
  }
})
