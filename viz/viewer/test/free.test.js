import assert from 'node:assert/strict'
import test from 'node:test'
import { MathUtils, Vector3 as V } from 'three'
import { Decoder } from '../decoder.js'
import { Descent } from '../descent.js'
import { hit, viewFor } from '../navigation.js'
import { projection } from '../store.js'
import { Tour } from '../tour.js'
import { cameraProbe } from './camera-probe.js'
import { clos49, pulseGeo } from './free-fixtures.js'
import { starts } from './free-poses.js'
import { landingRig, models } from './landing-rig.js'
import { fixtures, targets } from './pairs.js'

const margin = 0.005
const samples = 5000
const gaps = 250

async function* worlds() {
  const demos = [
    'Scalar Abilene',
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
  ]
  for await (const world of fixtures()) if (demos.includes(world.name)) yield world
  for (const [name, generate] of Object.entries({ clos49, pulseGeo })) {
    let dict
    const decoder = new Decoder(r => {
      if (r.type === 'dict') dict = r
    })
    decoder.push(await generate())
    decoder.finish()
    yield { name, dict }
  }
}

const bookmarks = {
  'Scalar Abilene': [-85.893, 50.564, -8.666, -85.949, 50.564, -8.069],
  clos: [0, 5, 12, 4, 4, 12],
  clos49: [0, 5, 80, 4, 4, 80],
  pulseGeo: [0.6, 1.04, 100.04, 0, 1.04, 100.04],
}

function witness(name, dict) {
  const { probe, flight, views, home, plan } = landingRig(dict, 0, margin)
  try {
    const camera = bookmarks[name]
    flight.pose(new V().fromArray(camera), new V().fromArray(camera, 3))
    assert.equal(probe.obstacle(flight.eye), undefined)
    const controller = plan.sites ? flight : new Descent(flight, views)
    if (plan.sites) flight.reset()
    else {
      flight.toggle()
      controller.start()
    }
    const blocked = []
    const previous = flight.eye.clone()
    for (let frame = 1; frame <= (plan.sites ? 90 : 240); frame++) {
      previous.copy(flight.eye)
      controller.update(1 / 60)
      const obstacle = probe.segment(previous, flight.eye)
      if (obstacle) blocked.push([frame, obstacle])
    }
    console.log(name, 'blocked', blocked)
    assert.deepEqual(blocked, [])
    assert.ok(flight.eye.distanceTo(home.eye) < 1e-8 && flight.target.distanceTo(home.target) < 1e-8)
  } finally {
    flight.dispose()
  }
}

// Run every applicable command from each start. Rotate destinations, including
// both directions of every route, and reuse their fixed landing geometry.
function commands(dict, { plan, flight, views, home }) {
  const options = new Map()
  const groups = projection(dict, false)
  const cache = new Map()
  function add(type, item) {
    if (!options.has(type)) options.set(type, [])
    options.get(type).push(item)
  }
  for (const item of targets(plan)) add(item.panel ? 'meter' : item.type, item)
  for (const [index, route] of dict.routes.entries()) {
    if (route.forward.length) add('route', { type: 'route', index, links: route.forward })
    if (route.reverse.length) add('reverse', { type: 'reverse', index, links: route.reverse })
  }
  const tour = plan.sites ? new Tour(flight, dict, plan, views.sight) : new Descent(flight, views)
  let itinerary
  if (plan.sites) {
    tour.start()
    itinerary = [tour.legs, tour.intro, tour.outro]
  }
  const actions = ['R', 'T', ...options.keys()]
  if (views.region) actions.push('region')
  function begin(action, index) {
    const choices = options.get(action)
    const item = choices?.[index % choices.length]
    if (action === 'R') {
      flight.reset()
      return { end: home, ticks: 90 }
    }
    if (action === 'region') {
      const end = views.region()
      flight.travel(end.eye, end.target, 1.85)
      return { end, ticks: 111 }
    }
    if (plan.sites && (action === 'T' || item.links)) {
      // Site order is fixed. Reuse it to avoid a quadratic itinerary solve
      // per bookmark. Tour.begin builds a fresh path from the current pose.
      if (item) tour.follow(item.links)
      else tour.begin(itinerary[0], tour.currentPose(), itinerary[1], itinerary[2])
      return { end: tour.frame(0), ticks: Math.round(tour.intro * 60), tour }
    }
    if (action === 'T') {
      tour.start()
      return { end: home, ticks: 240, tour }
    }
    if (!cache.has(item)) cache.set(item, viewFor(item, plan, views, dict, groups))
    const end = cache.get(item)
    const { point, direction, distance } = hit(end)
    flight.flyTo(point, distance, 1.5, direction)
    return { end, ticks: 90 }
  }
  return { actions, begin }
}

function sweep(name, dict) {
  const rig = landingRig(dict, 0, margin)
  const { layer, fleet, plan, flight, probe } = rig
  const raw = cameraProbe(layer, fleet, models, plan.sites)
  const radius = plan.sites ? Math.hypot(...plan.positions[0]) : 0
  const { actions, begin } = commands(dict, rig)
  const previous = new V()
  const counts = { starts: 0, near: 0, under: 0, flights: 0, frames: 0, blocked: 0, missed: 0 }
  const examples = []
  function visit(start, action) {
    counts.flights++
    flight.pose(start.eye, start.target)
    const { tour, end, ticks } = begin(action, start.index)
    let near = start.near
    let pose = flight
    previous.copy(start.eye)
    if (tour && !tour.running) return 'stopped'
    for (let frame = 1; frame <= ticks; frame++) {
      // Use the same normalized intro time as Tour.update. The visibility
      // bookkeeping after entry() only adjusts its ground focus marker.
      if (tour && radius) pose = tour.entry(MathUtils.smoothstep(frame / ticks, 0, 1))
      else (tour ?? flight).update(1 / 60)
      counts.frames++
      const obstacle =
        (near ? raw : probe).segment(previous, pose.eye) ||
        (radius && pose.eye.lengthSq() <= (radius + margin) ** 2 && 'earth')
      if (obstacle) return { frame, obstacle }
      if (near && !probe.obstacle(pose.eye)) near = false
      previous.copy(pose.eye)
    }
    if (!(pose.eye.distanceTo(end.eye) < 1e-7 && pose.target.distanceTo(end.target) < 1e-7)) return 'miss'
  }
  try {
    flight.toggle()
    // The nearest GPU to a GPU is inside the same enclosure. Sample
    // neighbouring rack frames for actual open gaps in the hall.
    const neighbors = plan.hall ? fleet.filter(d => d.id === 'rack') : plan.devices
    for (const start of starts(raw, probe, radius, samples, neighbors, gaps)) {
      counts.starts++
      if (start.under) counts.under++
      if (start.near) counts.near++
      for (const action of actions) {
        const issue = visit(start, action)
        if (!issue) continue
        if (issue.obstacle) counts.blocked++
        else counts.missed++
        if (examples.length < 3 && examples.at(-1)?.start.index !== start.index)
          examples.push({ action, start, issue })
      }
    }
    console.log(name, actions.join(','), JSON.stringify(counts))
    assert.equal(counts.flights, (samples + gaps) * actions.length)
    assert.ok(counts.under >= samples / 4 && counts.near >= samples / 4)
    assert.equal(counts.blocked + counts.missed, 0, JSON.stringify(examples))
  } finally {
    flight.dispose()
  }
}

for await (const { name, dict } of worlds()) {
  if (bookmarks[name]) test('bookmark entry clears hardware for ' + name, () => witness(name, dict))
  test('free flight ' + name, () => sweep(name, dict))
}
