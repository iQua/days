import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { Box3, Matrix4, Vector3 as V } from 'three'
import { Decoder } from '../decoder.js'
import { Descent } from '../descent.js'
import { Flight } from '../flight.js'
import { hit } from '../navigation.js'
import { recording } from '../server.js'
import { sightlines } from '../sight.js'
import { Tour } from '../tour.js'
import { generate } from './generate.js'
import { landingRig } from './landing-rig.js'

function network() {
  let dict
  const decoder = new Decoder(record => {
    if (record.type === 'dict') dict = record
  })
  decoder.push(readFileSync(recording))
  decoder.finish()
  const rig = landingRig(dict, 0, 0.005)
  const ports = rig.plan.sites.flatMap(site => site.ports.filter(e => !e.neutral))
  return { dict, ports, ...rig }
}

// Check the swept segment as well as the rendered pose. A crossing can
// enter a thin chassis and leave again between two consecutive frames.
function crossings({ flight, probe, firstHit }, controller = flight, seconds = 1.5) {
  const frames = []
  for (let i = 1; i <= seconds * 60; i++) {
    const previous = flight.eye.clone()
    controller.update(1 / 60)
    const solid = firstHit(previous, flight.eye)
    const { inside } = probe(flight)
    if (solid || inside) frames.push({ frame: i, inside, hw: solid?.hw })
  }
  return frames
}

test('Scalar Abilene, every meter to every device at 60 Hz', { skip: !recording }, () => {
  const rig = network()
  const { ports, views, flight, dict } = rig
  const blocked = []
  let flights = 0
  for (const port of ports) {
    const start = views.edge(port, true)
    for (let i = 0; i < dict.n_hw; i++) {
      flight.pose(start.eye, start.target)
      const view = views.node(i)
      const { point, distance, direction } = hit(view)
      flight.flyTo(point, distance, 1.5, direction)
      const frames = crossings(rig)
      if (frames.length) blocked.push({ link: port.index, device: i, frames })
      assert.ok(flight.eye.distanceTo(view.eye) < 1e-8)
      assert.equal(rig.firstHit(flight.eye, flight.target)?.hw, i)
      flights++
    }
  }
  flight.dispose()
  const interior = blocked.filter(b => b.frames.some(f => f.inside)).length
  const sunnyvale = blocked.find(b => b.link === 24 && b.device === 14)
  console.log({ flights, interior, blocked: blocked.length, sunnyvale: sunnyvale?.frames })
  assert.equal(flights, 858)
  assert.equal(blocked.length, 0, JSON.stringify(sunnyvale ?? blocked[0]))
})

test('Houston L39 to Recenter and Los Angeles L28 to Flow 3 reverse entry', { skip: !recording }, () => {
  const rig = network()
  const { ports, views, flight, plan, dict } = rig
  function depart(index) {
    const view = views.edge(
      ports.find(e => e.index === index),
      true,
    )
    flight.pose(view.eye, view.target)
  }
  depart(39)
  flight.reset()
  const reset = crossings(rig)
  assert.deepEqual(flight.eye, rig.home.eye)
  depart(28)
  const tour = new Tour(flight, dict, plan, views.sight)
  tour.follow(dict.routes.find(r => r.flow === 3n).reverse)
  const route = crossings(rig, tour, tour.intro)
  assert.ok(tour.running)
  flight.dispose()
  assert.deepEqual({ reset, route }, { reset: [], route: [] })
})

test('Abilene route entry carries the view smoothly away from each meter', { skip: !recording }, () => {
  const { ports, views, flight, plan, dict, probe, firstHit } = network()
  const tour = new Tour(flight, dict, plan, views.sight)
  for (const port of ports) {
    const view = views.edge(port, true)
    flight.pose(view.eye, view.target)
    const previous = flight.camera.quaternion.clone()
    tour.follow(dict.routes.find(r => r.flow === 3n).reverse)
    for (let frame = 0; frame <= 60 * tour.intro; frame++) {
      if (frame) tour.update(1 / 60)
      const turn = (previous.angleTo(flight.camera.quaternion) * 180) / Math.PI
      assert.ok(turn < 5, `L${port.index} frame ${frame} turned ${turn}°`)
      previous.copy(flight.camera.quaternion)
      const { inside, visible } = probe(flight, [tour.focus])
      assert.ok(!inside && visible, `L${port.index} frame ${frame}`)
      const blocker = firstHit(flight.eye, tour.focus)
      if (tour.focusDevice == null) assert.equal(blocker, null)
      else assert.equal(blocker?.hw, tour.focusDevice)
    }
  }
  flight.dispose()
})

test('starting a guided tour from a meter withdraws from the existing shot', () => {
  for (const topology of ['clos', 'abilene']) {
    let dict
    new Decoder(record => (dict = record)).message(
      generate({ topology, slice: topology === 'clos', rounds: 1 })[0],
    )
    const rig = landingRig(dict, 0, 0.005)
    const { plan, views, flight } = rig
    const port = views.port ?? plan.sites[0].ports[0]
    const start = views.edge(port, true)
    flight.pose(start.eye, start.target)
    const tour = plan.sites ? new Tour(flight, dict, plan, views.sight) : new Descent(flight, views)
    tour.start()
    assert.ok(flight.eye.distanceTo(start.eye) < 1e-8)
    assert.deepEqual(crossings(rig, tour, 10), [])
    flight.dispose()
  }
})

test('recenter from a free-flight bookmark below a switch clears the overhead chassis', () => {
  let dict
  new Decoder(record => (dict = record)).message(generate({ topology: 'torus', rounds: 1 })[0])
  const rig = landingRig(dict, 0, 0.005)
  const { plan, views, home, flight } = rig
  const { bounds } = plan.devices[0]
  const eye = bounds.getCenter(new V()).setY(bounds.min.y - 1)
  const target = eye.clone().add(new V(0, 0, -5))
  flight.pose(eye, target)
  flight.toggle()
  flight.win.history.replaceState = (_, __, hash) => {
    flight.win.location.hash = hash
  }
  flight.remember()
  flight.dispose()
  const copy = new Flight(flight.camera, flight.canvas, {})
  copy.home(home.eye, home.target, views.approach)
  assert.equal(copy.mode, 'Fly')
  assert.deepEqual(copy.eye, eye)
  assert.deepEqual(copy.target, target)
  copy.reset()
  assert.deepEqual(crossings({ ...rig, flight: copy }), [])
  assert.deepEqual(copy.eye, home.eye)
  copy.dispose()
})

test('within the cushion, withdraw from the closest face before turning towards the sky', () => {
  let dict
  new Decoder(record => (dict = record)).message(generate({ topology: 'torus', rounds: 1 })[0])
  const { plan, home, flight, firstHit } = landingRig(dict)
  const { bounds } = plan.devices[0]
  const eye = bounds.getCenter(new V()).setY(bounds.min.y - 0.0005)
  flight.pose(eye, eye.clone().add(new V(0, 0, 1)))
  flight.reset()
  for (let i = 0; i < 90; i++) {
    const prev = flight.eye.clone()
    flight.update(1 / 60)
    if (!i) assert.ok(flight.eye.y < eye.y)
    assert.equal(firstHit(prev, flight.eye), null)
  }
  assert.deepEqual(flight.eye, home.eye)
  flight.dispose()
})

test('an enclosed eye stays at its actual pose when no withdrawal is clear', () => {
  for (const topology of ['torus', 'abilene']) {
    let dict
    new Decoder(record => (dict = record)).message(generate({ topology, rounds: 1 })[0])
    const { plan, views, flight } = landingRig(dict)
    const eye = plan.devices[0].bounds.getCenter(new V())
    const target = eye.clone().add(new V(0, 1, 1))
    flight.pose(eye, target)
    const tour = plan.sites ? new Tour(flight, dict, plan, views.sight) : new Descent(flight, views)
    flight.reset()
    flight.update(2)
    assert.deepEqual(flight.eye, eye)
    tour.start()
    tour.update(12)
    assert.ok(!tour.running)
    assert.deepEqual(flight.eye, eye)
    assert.deepEqual(flight.target, target)
    flight.dispose()
  }
})

function cabinet(x) {
  const localBox = new Box3(new V(-1, -1, -1), new V(1, 1, 1))
  const matrix = new Matrix4().makeTranslation(x, 0, 0)
  return { localBox, matrix, bounds: localBox.clone().applyMatrix4(matrix) }
}

test('a diagonal escape clears all three padded faces at a corner', () => {
  const devices = [cabinet(0)]
  const eye = new V(1.0001, 1.0001, 1.0001)
  const stops = sightlines({ devices }, devices).retreat({ eye, target: new V() }, 10)
  assert.ok(stops)
  assert.ok(stops[0].toArray().every(c => c > 1.005))
})

test('opposing clearance margins allow a tangential escape through the gap', () => {
  const devices = [cabinet(0), cabinet(2.008)]
  const eye = new V(1.003, 0, 0)
  const stops = sightlines({ devices }, devices).retreat({ eye, target: new V() }, 10)
  assert.ok(stops)
  for (const p of stops) assert.ok(p.x > 1 && p.x < 1.008)
  assert.ok(Math.max(Math.abs(stops.at(-1).y), Math.abs(stops.at(-1).z)) > 1.005)
})
