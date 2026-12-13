import test from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { Group, Matrix4, Vector3 as V } from 'three'
import { Decoder } from '../decoder.js'
import { Descent } from '../descent.js'
import { Tour } from '../tour.js'
import { network } from '../geometry.js'
import { focusFor, pointAt } from '../fabric.js'
import { hit } from '../navigation.js'
import { recording } from '../server.js'
import { pulseHost } from './landing-view.js'
import { landingRig, onCable } from './landing-rig.js'
import { generate } from './generate.js'

const tick = 1 / 60
const margin = 0.005

// Read all eight corners of all twenty queue blocks from the actual draw
// instances. Neither a camera aim point nor a zero-radius dial is enough.
function meter(dict, plan, round, edge) {
  const layer = new Group()
  network(layer, dict, plan, {}).update(round.rows, round.h - round.f, null, tick, true)
  const bars = layer.children.find(m => m.geometry.type === 'BoxGeometry')
  const matrix = new Matrix4()
  const corners = []
  for (let i = 0; i < bars.count; i++) {
    bars.getMatrixAt(i, matrix)
    const p = new V().setFromMatrixPosition(matrix)
    const [x, , z] = edge.port.point
    if (Math.hypot(p.x - x, p.z - z) > 0.001) continue
    for (const x of [-0.5, 0.5])
      for (const y of [-0.5, 0.5])
        for (const z of [-0.5, 0.5]) corners.push(new V(x, y, z).applyMatrix4(matrix))
  }
  assert.equal(corners.length, 160)
  return corners
}

function sweep(options, podIndex = 0) {
  const records = []
  const decoder = new Decoder(record => records.push(record))
  decoder.push(options.real ? readFileSync(recording) : Buffer.concat(generate({ ...options, rounds: 1 })))
  decoder.finish()
  const [dict, round] = records
  const { plan, views, flight, probe, home, firstHit } = landingRig(dict, podIndex, margin)
  const { camera } = flight
  const tour = plan.sites ? new Tour(flight, dict, plan, views.sight) : new Descent(flight, views)
  if (options.slice) {
    assert.equal(plan.pods.length, options.leaves ?? 16)
    assert.equal(plan.spines.length, options.spines ?? 8)
    assert.equal(plan.pods[0].x, Math.min(...plan.positions.map(p => p[0])))
    assert.equal(views.port.pod, plan.pods[podIndex])
  }
  const targets = views.port
    ? meter(dict, plan, round, views.port)
    : plan.sites
      ? null
      : views.strip
        ? [new V(...pointAt(views.strip.points, 0.5))]
        : [views.device.bounds.getCenter(new V())]
  let frames = 0
  const lastEye = flight.eye.clone()
  const name = JSON.stringify({ ...options, podIndex })
  function check(points) {
    const { inside, visible } = probe(flight, points)
    if (inside || !visible)
      assert.fail(name + ' frame ' + frames + ' ' + JSON.stringify({ eye: flight.eye, inside, visible }))
    if (plan.sites) assert.ok(flight.eye.length() > tour.globe.radius + margin)
    const crossing = firstHit(lastEye, flight.eye)
    if (crossing) assert.fail(name + ' crossing at frame ' + frames + ' ' + JSON.stringify(crossing))
    lastEye.copy(flight.eye)
    frames++
  }

  const links = new Map(plan.edges.map(edge => [edge.index, edge]))
  function checkArrival(i) {
    const center = plan.devices[i].bounds.getCenter(new V())
    assert.equal(firstHit(flight.eye, center)?.hw, i, name + ' blocked arrival ' + i)
    assert.ok(probe(flight, [center]).visible)
  }

  function play() {
    let nearest = Infinity
    const start = frames
    while (true) {
      assert.ok(tour.focus, name + ' lost the globe at frame ' + frames)
      check(targets ?? [tour.focus])
      if (tour.link != null && (tour.index || tour.time >= tour.intro)) {
        assert.ok(onCable(links.get(tour.link).points, tour.focus), 'lost the selected cable')
      }
      const blocker = firstHit(flight.eye, tour.focus)
      const owner = plan.sites ? tour.focusDevice : views.port || views.strip ? null : views.device.hw
      if (owner == null ? blocker : blocker?.hw !== owner)
        assert.fail(
          name +
            ' frame ' +
            frames +
            ' ' +
            JSON.stringify({
              blocker,
              owner,
              eye: flight.eye,
              point: tour.focus,
              link: tour.link,
              step: tour.step,
            }),
        )
      nearest = Math.min(nearest, flight.eye.distanceTo(tour.focus))
      if (frames - start > Math.ceil(tour.duration * 60) + 2) assert.fail('tour did not finish')
      if (!tour.running) return nearest
      const previous = camera.quaternion.clone()
      const current = tour.current
      const step = tour.step
      tour.update(tick)
      if (plan.sites && (!tour.running || step !== tour.step)) checkArrival(current)
      const degrees = (previous.angleTo(camera.quaternion) * 180) / Math.PI
      if (degrees > 5) assert.fail(name + ' tour turned ' + degrees + '° at frame ' + frames)
    }
  }
  tour.start()
  const nearest = play()
  if (!plan.sites) {
    if (views.port) assert.ok(nearest < 6)
    assert.ok(flight.eye.distanceTo(home.eye) < 1e-8)
    assert.ok(flight.target.distanceTo(home.target) < 1e-8)
  } else {
    for (const route of dict.routes) {
      for (const path of [route.forward, route.reverse]) {
        if (!path.length) continue
        tour.follow(path)
        play()
      }
    }
  }

  function fly(view) {
    const { point, distance, direction } = hit(view)
    flight.flyTo(point, distance, 1.5, direction)
    for (let i = 1; i <= 90; i++) {
      const previous = camera.quaternion.clone()
      flight.update(tick)
      const degrees = (previous.angleTo(camera.quaternion) * 180) / Math.PI
      if (degrees > 8) assert.fail(name + ' fly-to turned ' + degrees + '° at frame ' + i)
      check(i === 90 ? [point] : [])
    }
    assert.ok(flight.eye.distanceTo(view.eye) < 1e-8)
  }
  if (views.port) {
    for (const i of [0, Math.floor(plan.pods.length / 2), plan.pods.length - 1]) {
      const e = plan.edges.find(e => e.port?.tx && e.pod === plan.pods[i])
      fly(views.edge(e, true))
    }
  }
  for (const i of [0, Math.floor(plan.devices.length / 2), plan.devices.length - 1]) fly(views.node(i))
  fly(views.edge(plan.edges[0]))
  if (views.selection) {
    for (const type of ['route', 'reverse']) {
      const route = focusFor(dict, dict.groups, { type, index: 0 })
      fly(views.selection(route.nodes, route.links))
      assert.ok([...route.links].some(i => onCable(links.get(i).points, flight.target)))
      assert.equal(firstHit(flight.eye, flight.target), null)
    }
  }
  if (views.region) fly(views.region())
  fly(home)
  flight.dispose()
  return frames
}

test('60 Hz Clos tours and fly-to stay clear and frame the entire TX meter across rectangular halls', () => {
  const sizes = [8, 29, 30].map(spines => ({ spines }))
  // Pair the two sweeps with a coprime stride so hall width and depth vary independently.
  for (let spines = 4; spines <= 64; spines++)
    sizes.push({ spines, leaves: 8 + (((spines - 4) * 23) % 57), gpusPerLeaf: 8 })
  sizes.push({ spines: 64, leaves: 64 })
  let frames = 0
  for (const dimensions of sizes) frames += sweep({ topology: 'clos', slice: true, ...dimensions })
  console.log(sizes.length, 'Clos layouts,', frames, 'frames')
})

test('the first measured TX can face either way in an interior aisle', () => {
  sweep({ topology: 'clos', slice: true, spines: 29, leaves: 29, gpusPerLeaf: 8 }, 16)
  for (const pod of [3, 5, 7, 11, 15]) sweep({ topology: 'clos', slice: true, spines: 23 }, pod)
})

for (const topology of [
  'clos',
  'torus',
  'dragonfly',
  'xyz',
  'fat-tree',
  'overlay',
  'abilene',
  'wan',
  'globe',
  'globe2000',
])
  test(
    topology + ' tour and fly-to keep the camera outside hardware and the tour focus in frame at 60 Hz',
    () => {
      console.log(topology, sweep({ topology }), 'frames')
    },
  )

test(
  'all recorded Abilene routes keep their actual cable in view in both directions at 60 Hz',
  { skip: !recording },
  () => {
    console.log('real Abilene', sweep({ real: true }), 'frames')
  },
)

test('crowded geographic tour can skip from the first site into a narrow landing', async () => {
  const records = []
  new Decoder(d => records.push(d)).push(await pulseHost([0, 0.1, -0.1, 10]))
  const dict = records[0]
  const { flight, plan, views, firstHit, probe } = landingRig(dict, 0, margin)
  const tour = new Tour(flight, dict, plan, views.sight)
  tour.start()
  while (tour.running) {
    const arrived = tour.current
    tour.skip()
    assert.ok(!probe(flight).inside)
    assert.equal(firstHit(flight.eye, plan.devices[arrived].bounds.getCenter(new V()))?.hw, arrived)
  }
  assert.equal(tour.step, 4)
  flight.dispose()
})
