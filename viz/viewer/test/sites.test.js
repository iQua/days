import test from 'node:test'
import assert from 'node:assert/strict'
import { Decoder } from '../decoder.js'
import { projection } from '../store.js'
import { layout, project } from '../layout.js'
import { worldPlan } from '../world.js'
import { basis } from '../sites.js'
import { generate } from './generate.js'
import { Vector3 } from 'three'

test('Abilene uses one tangent frame per distinct location and one measured egress per outgoing link', () => {
  let d
  new Decoder(r => {
    d = r
  }).message(generate({ topology: 'abilene', rounds: 1 })[0])
  const plan = worldPlan(d, projection(d, false), layout(d))
  assert.equal(plan.sites.length, 11)
  for (const site of plan.sites) {
    const { lat, lon } = d.placement.nodes[site.index]
    assert.deepEqual(plan.positions[site.index], project(lat, lon))
    assert.ok(d.hardware[site.index].kind)
    assert.equal(site.ports.length, d.links.filter(l => d.lps[l.sender].hw === site.index).length)
    assert.equal(site.access.length, 1)
    assert.equal(site.access[0].source, site.index - 11)
    assert.ok(site.ports.every(e => !e.neutral && e.source === site.index))
  }
  for (const e of plan.edges) for (const p of e.points) assert.ok(Math.hypot(...p) > 100)
})
test('tangent frames are orthonormal including the poles and date line', () => {
  for (const p of [[0, 100, 0], [0, -100, 0], project(80, 180), project(10, -90)]) {
    const rotation = basis(p)
    assert.ok(Math.abs(rotation.determinant() - 1) < 1e-8)
    assert.ok(new Vector3(0, 1, 0).applyMatrix4(rotation).distanceTo(new Vector3(...p).normalize()) < 1e-8)
  }
})

test('port arcs start at the roof and rise in proportion to great-circle distance', async () => {
  const { arc } = await import('../layout.js')
  const a = project(0, 0)
  for (const degrees of [10, 40, 90]) {
    const [line] = arc(a, project(0, degrees), false, { port: true, maxSteps: 24 })
    assert.ok(line.length <= 25)
    assert.equal(Math.hypot(...line[0]), 100.6)
    const rise = Math.max(...line.map(p => Math.hypot(...p))) - 100.6
    assert.ok(Math.abs(rise / ((degrees * Math.PI) / 180) - 22) < 0.1)
  }
})
