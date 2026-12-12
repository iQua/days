import test from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { Group, Matrix4, PerspectiveCamera, Vector3 as V } from 'three'
import { Decoder } from '../decoder.js'
import { Descent } from '../descent.js'
import { Flight } from '../flight.js'
import { Tour } from '../tour.js'
import { installPlatforms } from '../assets.js'
import { network } from '../geometry.js'
import { equipment } from '../hardware.js'
import { layout } from '../layout.js'
import { navigation, hit } from '../navigation.js'
import { manifest } from '../server.js'
import { projection } from '../store.js'
import { worldPlan } from '../world.js'
import { cameraProbe } from './camera-probe.js'
import { generate } from './generate.js'

const { models } = JSON.parse(readFileSync(manifest))
const tick = 1 / 60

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
  decoder.push(Buffer.concat(generate({ ...options, rounds: 1 })))
  decoder.finish()
  const [dict, round] = records
  const plan = worldPlan(dict, projection(dict, false), layout(dict))
  const fleet = equipment(plan, dict, models)
  if (podIndex) {
    // The first measured link need not belong to the camera-facing pod.
    const i = plan.edges.findIndex(e => e.port?.tx && e.pod === plan.pods[podIndex])
    assert.ok(i >= 0)
    plan.edges.unshift(...plan.edges.splice(i, 1))
  }
  const layer = new Group()
  const platforms = installPlatforms(layer, plan)
  const probe = cameraProbe(layer, fleet, models)
  const win = new EventTarget()
  win.location = { hash: '' }
  win.history = { replaceState() {} }
  const canvas = new EventTarget()
  canvas.style = {}
  canvas.ownerDocument = { defaultView: win, body: { dataset: {} } }
  const camera = new PerspectiveCamera(44, 1440 / 900, 1e-5, 1e11)
  const flight = new Flight(camera, canvas, {})
  const views = navigation(plan, fleet, platforms, camera)
  const home = views.overview()
  flight.home(home.eye, home.target, views.approach)
  const tour = plan.sites ? new Tour(flight, dict, plan) : new Descent(flight, views)
  if (options.slice) {
    assert.equal(plan.pods.length, options.leaves ?? 16)
    assert.equal(plan.spines.length, options.spines ?? 8)
    assert.ok(views.port)
  }
  const targets = views.port
    ? meter(dict, plan, round, views.port)
    : plan.sites
      ? null
      : [views.device.bounds.getCenter(new V())]
  let frames = 0
  const name = JSON.stringify({ ...options, podIndex })
  function check(points) {
    const { inside, visible } = probe(flight, points)
    if (inside || !visible)
      assert.fail(name + ' frame ' + frames + ' ' + JSON.stringify({ eye: flight.eye, inside, visible }))
    if (plan.sites) assert.ok(flight.eye.length() > tour.globe.radius)
    frames++
  }

  function play() {
    let nearest = Infinity
    const start = frames
    while (true) {
      assert.ok(tour.focus, name + ' lost the globe at frame ' + frames)
      check(targets ?? [tour.focus])
      nearest = Math.min(nearest, flight.eye.distanceTo(tour.focus))
      if (frames - start > Math.ceil(tour.duration * 60) + 2) assert.fail('tour did not finish')
      if (!tour.running) return nearest
      const previous = camera.quaternion.clone()
      tour.update(tick)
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
    for (const path of [dict.routes[0].forward, dict.routes[0].reverse]) {
      tour.follow(path)
      play()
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
      fly(views.edge(e))
    }
  }
  for (const i of [0, Math.floor(plan.devices.length / 2), plan.devices.length - 1]) fly(views.node(i))
  fly(views.edge(plan.edges[0]))
  if (views.selection) fly(views.selection(new Set(dict.routes[0].forward.map(i => dict.links[i].to))))
  if (views.region) fly(views.region())
  fly(home)
  return frames
}

test('60 Hz Clos tours and fly-to stay clear and frame the entire TX meter for every ring size', () => {
  const sizes = [8, 29, 30].map(spines => ({ spines }))
  // Pair the two sweeps with a coprime stride so neither ring always dominates.
  for (let spines = 4; spines <= 64; spines++)
    sizes.push({ spines, leaves: 8 + (((spines - 4) * 23) % 57), gpusPerLeaf: 8 })
  sizes.push({ spines: 64, leaves: 64 })
  let frames = 0
  for (const dimensions of sizes) frames += sweep({ topology: 'clos', slice: true, ...dimensions })
  console.log(sizes.length, 'Clos layouts,', frames, 'frames')
})

test('the measured TX can be on a rotated or opposite gateway', () => {
  sweep({ topology: 'clos', slice: true, spines: 29, leaves: 29, gpusPerLeaf: 8 }, 16)
  for (const pod of [3, 7, 11]) sweep({ topology: 'clos', slice: true, spines: 23 }, pod)
})

for (const topology of [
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
