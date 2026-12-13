import assert from 'node:assert/strict'
import test from 'node:test'
import { viewOrientation } from '../flight.js'
import { hit, viewFor } from '../navigation.js'
import { projection } from '../store.js'
import { centerPick } from './center-pick.js'
import { landingRig } from './landing-rig.js'
import { exhaustiveLimit, fixtures, pairs, targets } from './pairs.js'

const clearance = 0.005

async function sweep(name, dict, round) {
  const rig = landingRig(dict, 0, clearance)
  const { plan, views, probe, flight } = rig
  const items = targets(plan)
  const groups = projection(dict, false)
  const poses = new Map()
  const pick = await centerPick(dict, rig, round)
  const checks = new Map()
  let misses = 0
  function pose(item) {
    if (!poses.has(item)) {
      const view =
        item.type === 'home'
          ? rig.home
          : item.type === 'region'
            ? views.region()
            : viewFor(item, plan, views, dict, groups)
      assert.ok(view, name + ' no landing for ' + JSON.stringify(item))
      const obstruction = probe.obstacle(view.eye)
      assert.ok(!obstruction, name + ' starts inside ' + obstruction + ' at ' + JSON.stringify(item))
      poses.set(item, { ...view, ...hit(view), orientation: viewOrientation(view) })
    }
    return poses.get(item)
  }
  const problems = {}
  const examples = []
  let flights = 0,
    frames = 0,
    departures = 0,
    blocked = 0
  const radius = plan.sites && Math.hypot(...plan.positions[0])
  const home = { type: 'home' }
  const region = { type: 'region' }
  const controls = views.region ? [home, region] : [home]
  function checkPick(item) {
    if (controls.includes(item)) return
    // Geometry and projection are fixed for this recording. Reuse a centre
    // hit only after verifying the identical pose on each repeat arrival.
    const { eye, target, camera } = flight
    const cached = checks.get(item)
    if (cached) {
      assert.ok(
        eye.equals(cached.eye) && target.equals(cached.target) && camera.quaternion.equals(cached.rotation),
      )
      return
    }
    checks.set(item, { eye: eye.clone(), target: target.clone(), rotation: camera.quaternion.clone() })
    try {
      pick(flight, item)
    } catch (error) {
      if (!(error instanceof assert.AssertionError)) throw error
      if (misses++ < 3) examples.push({ item, actual: error.actual ?? 'no hit' })
    }
  }
  function visit(start, end) {
    const a = pose(start),
      b = pose(end)
    flight.pose(a.eye, a.target)
    if (end === home) flight.reset()
    else if (end === region) flight.travel(b.eye, b.target, 1.85)
    else flight.flyTo(b.point, b.distance, 1.5, b.direction)
    flights++
    if (start.panel && end.type === 'node') departures++
    let failed = false
    const ticks = end === region ? 111 : 90
    for (let i = 1; i <= ticks; i++) {
      flight.update(1 / 60)
      const { eye } = flight
      const obstacle =
        probe.obstacle(eye) || (radius && eye.lengthSq() <= (radius + clearance) ** 2 && 'earth')
      if (obstacle) {
        if (!failed) {
          blocked++
          if (examples.length < 3) examples.push({ start, end, frame: i, obstacle })
          failed = true
        }
        problems[obstacle] = (problems[obstacle] || 0) + 1
      }
    }
    frames += ticks
    assert.equal(flight.path, null)
    assert.ok(flight.eye.distanceToSquared(b.eye) < 1e-16 && flight.target.equals(b.target))
    assert.ok(flight.camera.quaternion.angleTo(b.orientation) < 1e-6)
    checkPick(end)
  }
  try {
    for (const [start, end] of pairs(items)) visit(start, end)
    if (items.length <= exhaustiveLimit) assert.equal(flights, items.length ** 2)
    else assert.ok(flights >= 2000)
    // Exercise the recenter and geographic region controls in both directions.
    for (const item of items) {
      if (items.length > exhaustiveLimit && !item.panel) continue
      for (const control of controls) {
        visit(item, control)
        visit(control, item)
      }
    }
    // Some sampled objects occur as starts only.
    const destinations = checks.size
    for (const [item, view] of poses) {
      if (!checks.has(item) && !controls.includes(item)) {
        flight.pose(view.eye, view.target)
        checkPick(item)
      }
    }
    console.log(
      name,
      'objects',
      items.length,
      'flights',
      flights,
      'frames',
      frames,
      'meter→device',
      departures,
      'blocked flights',
      blocked,
      'destinations',
      destinations,
      'picks',
      checks.size,
      'misses',
      misses,
      problems,
    )
    if (name === 'Scalar Abilene') assert.equal(departures, 858)
    assert.equal(blocked + misses, 0, JSON.stringify(examples))
  } finally {
    flight.dispose()
  }
}

for await (const { name, dict, round } of fixtures()) {
  test(name + ' object pairs keep camera clear at 60 Hz', () => sweep(name, dict, round))
}
