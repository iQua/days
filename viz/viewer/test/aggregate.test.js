import assert from 'node:assert/strict'
import test from 'node:test'
import * as T from 'three'
import { Decoder } from '../decoder.js'
import { layout } from '../layout.js'
import { worldPlan } from '../world.js'
import { network } from '../geometry.js'
import { generate } from './generate.js'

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
