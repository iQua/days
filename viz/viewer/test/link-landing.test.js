import assert from 'node:assert/strict'
import test from 'node:test'
import { Vector3 as V } from 'three'
import { Decoder } from '../decoder.js'
import { readFileSync } from 'node:fs'
import { recording } from '../server.js'
import { generate } from './generate.js'
import { landingRig, onCable } from './landing-rig.js'
import { pulseHost } from './landing-view.js'

function sweep(dict, name, sliced = false) {
  const { plan, firstHit, flight, probe, land } = landingRig(dict)
  const counts = { link: 0, strip: 0, meter: 0, bay: 0 }
  const failures = {}
  const examples = []
  const radius = plan.sites && Math.hypot(...plan.positions[0])
  function visit(e, kind, method) {
    counts[kind]++
    const bay = kind === 'bay'
    function fail(reason, obstruction) {
      failures[reason] = (failures[reason] || 0) + 1
      if (failures[reason] === 1)
        examples.push({ kind, method, link: e.index, row: e.row, reason, obstruction })
    }
    if (bay && !e.bay) return fail('missing bay')
    const item = e.peak
      ? { type: 'row', index: e.row }
      : { type: 'link', index: e.index, panel: bay || kind === 'meter' }
    land(item, method)
    const { eye, target } = flight
    const solid = firstHit(eye, target)
    const anchor = bay ? e.bay : kind === 'meter' && new V(...e.port.point)
    if (anchor ? target.distanceTo(anchor) > 1e-6 : !onCable(e.points, target)) return fail('wrong aim')
    const { inside, visible } = probe(flight, [target])
    if (inside || !visible) return fail(inside ? 'inside' : 'offscreen')
    if (anchor) {
      const frame = plan.devices[bay ? e.source : e.pod.index].matrix
      const front = new V(0, 0, 1).transformDirection(frame)
      if (eye.clone().sub(anchor).dot(front) <= 0) return fail('back of panel')
    }
    if (radius) {
      if (eye.dot(target) <= radius * target.length()) return fail('behind horizon')
      const near = i => eye.dot(new V(...plan.positions[i])) > radius * radius
      if (!bay && !near(e.source) && !near(e.target)) return fail('both owners hidden')
    }
    if (solid && solid.distance < eye.distanceTo(target) - 1e-6) fail('occluded by ' + solid.id, solid)
  }
  for (const method of ['click', 'fly']) {
    for (const edge of plan.edges) {
      visit(edge, edge.peak ? 'strip' : 'link', method)
      if (edge.port) visit(edge, 'meter', method)
    }
    for (const site of plan.sites ?? []) {
      for (const edge of site.ports) if (!edge.neutral) visit(edge, 'bay', method)
    }
  }
  flight.dispose()
  console.log(name, counts, failures)
  assert.equal(counts.link, 2 * dict.n_links)
  if (plan.pods.length) assert.ok(counts.strip > 0)
  if (sliced) assert.equal(counts.meter, 4 * plan.pods.length)
  if (plan.sites) {
    const exposed = plan.edges.filter(e => !e.neutral && e.source === plan.owners[e.source].index)
    assert.equal(counts.bay, 2 * exposed.length)
  }
  assert.equal(examples.length, 0, JSON.stringify(examples))
}

function check(name, options) {
  test(`${name}, clear fly-to and click landings for every link, strip, meter and bay`, () => {
    let dict
    new Decoder(d => (dict = d)).message(generate({ ...options, rounds: 1 })[0])
    sweep(dict, name, options.slice)
  })
}
for (const spines of [8, 29, 30, 64]) check(`Clos 16×${spines}`, { topology: 'clos', slice: true, spines })
check('Clos 64×64', { topology: 'clos', slice: true, leaves: 64, spines: 64 })
for (const topology of [
  'clos',
  'torus',
  'dragonfly',
  'overlay',
  'fat-tree',
  'xyz',
  'wan',
  'abilene',
  'globe',
  'globe2000',
])
  check(topology, { topology })
test('pulse with geographic hosts, including the H0 meter on L0', async () => {
  const records = []
  new Decoder(record => records.push(record)).push(await pulseHost())
  sweep(records[0], 'pulse-host')
})

test('recorded Abilene, every link and panel', { skip: !recording }, () => {
  new Decoder(r => {
    if (r.type === 'dict') sweep(r, 'Scalar Abilene')
  }).push(readFileSync(recording))
})
