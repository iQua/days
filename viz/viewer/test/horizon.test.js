import assert from 'node:assert/strict'
import { readFile } from 'node:fs/promises'
import test from 'node:test'
import { MathUtils, PerspectiveCamera, Vector3 as V } from 'three'
import { Decoder } from '../decoder.js'
import { Flight } from '../flight.js'
import { equipment } from '../hardware.js'
import { layout } from '../layout.js'
import { navigation } from '../navigation.js'
import { manifest } from '../server.js'
import { projection } from '../store.js'
import { globeApproach } from '../tour.js'
import { worldPlan } from '../world.js'
import { generate } from './generate.js'

const { models } = JSON.parse(await readFile(manifest))

function rig() {
  const win = new EventTarget()
  win.location = { hash: '' }
  win.history = { replaceState() {} }
  const canvas = new EventTarget()
  canvas.style = {}
  canvas.ownerDocument = { defaultView: win, body: { dataset: {} } }
  return new Flight(new PerspectiveCamera(44, 1728 / 1117), canvas, {})
}

test('automatic globe flights and resets stay outside Earth, including antipodes', () => {
  const flight = rig()
  const home = new V(0, 0, 314)
  const destination = new V(0, 0, -100)
  flight.home(home, new V(), globeApproach({ positions: [destination.toArray()] }))
  function arrive(eye, target) {
    for (let i = 0; i < 90; i++) {
      const before = flight.eye.clone()
      const heading = before.clone().sub(flight.target)
      flight.update(1 / 60)
      assert.ok(flight.eye.length() > 100)
      assert.ok(flight.eye.distanceTo(before) < 20)
      assert.ok(heading.angleTo(flight.eye.clone().sub(flight.target)) < 0.1)
    }
    assert.deepEqual(flight.eye, eye)
    assert.deepEqual(flight.target, target)
  }
  flight.flyTo(destination, 1, 1.5, destination)
  arrive(new V(0, 0, -101), destination)
  flight.reset()
  arrive(home, new V())
  // A new layout restores the ordinary camera path.
  flight.home(new V(0, 0, 10), new V())
  flight.flyTo(new V(), 1)
  flight.update(0.75)
  assert.ok(Math.abs(flight.distance - Math.sqrt(10)) < 1e-8)
})

function wan() {
  let dict
  new Decoder(d => (dict = d)).message(generate({ topology: 'wan', rounds: 96 })[0])
  const plan = worldPlan(dict, projection(dict, false), layout(dict))
  const fleet = equipment(plan, dict, models)
  const flight = rig()
  const views = navigation(plan, fleet, [], flight.camera)
  const home = views.overview()
  flight.home(home.eye, home.target, views.approach)
  function search(city) {
    const index = dict.placement.nodes.findIndex(node => node.name === city)
    const { eye, target } = views.node(index)
    flight.flyTo(target, eye.distanceTo(target), 1.5, eye.clone().sub(target))
    return { eye, target }
  }
  return { flight, search }
}

test('WAN Sydney → Cairo carries the full camera smoothly through vertical at 60 Hz', () => {
  const { flight, search } = wan()
  const camera = flight.camera
  const peaks = []
  for (const city of ['Sydney', 'Cairo']) {
    const { eye, target } = search(city)
    const peak = { city, frame: 0, rotation: 0, gazeAtPeak: 0, maxGaze: 0 }
    for (let frame = 1; frame <= 90; frame++) {
      const before = camera.quaternion.clone()
      const gaze = camera.getWorldDirection(new V())
      flight.update(1 / 60)
      const next = camera.getWorldDirection(new V())
      const turn = MathUtils.radToDeg(before.angleTo(camera.quaternion))
      const delta = MathUtils.radToDeg(gaze.angleTo(next))
      assert.ok(next.angleTo(flight.target.clone().sub(flight.eye)) < 1e-6)
      if (turn > peak.rotation) Object.assign(peak, { frame, rotation: turn, gazeAtPeak: delta })
      peak.maxGaze = Math.max(peak.maxGaze, delta)
    }
    assert.ok(flight.eye.distanceTo(eye) < 1e-9)
    assert.deepEqual(flight.target, target)
    const upright = new PerspectiveCamera()
    upright.position.copy(eye)
    upright.lookAt(target)
    assert.ok(camera.quaternion.angleTo(upright.quaternion) < 1e-6)
    peaks.push(peak)
  }
  console.log(peaks)
  for (const { city, frame, rotation, maxGaze } of peaks) {
    assert.ok(rotation < 5, `${city} camera rotated ${rotation}° at frame ${frame}`)
    assert.ok(maxGaze < 5, `${city} gaze rotated ${maxGaze}°`)
  }
})

test('dragging mid-flight through vertical takes over without snapping upright', () => {
  const { flight, search } = wan()
  flight.canvas.getBoundingClientRect = () => ({ width: 1728, height: 1117 })
  flight.canvas.setPointerCapture = () => {}
  search('Sydney')
  flight.update(1.5)
  search('Cairo')
  for (let i = 0; i < 27; i++) flight.update(1 / 60)
  const before = flight.camera.quaternion.clone()
  flight.down({ pointerId: 1, button: 0, clientX: 800, clientY: 500 })
  flight.move({ pointerId: 1, clientX: 810, clientY: 510 })
  flight.update(1 / 60)
  const turn = MathUtils.radToDeg(before.angleTo(flight.camera.quaternion))
  assert.ok(turn > 0 && turn < 5, `camera rotated ${turn}° on takeover`)
  // Screen-space right/down drag still moves the orbit left/up in the
  // previous camera frame, even if world-up is nearly along the gaze.
  const axis = flight.eye.clone().sub(flight.target).normalize().applyQuaternion(before.invert())
  assert.ok(axis.x < -0.02 && axis.y > 0.02, 'drag axes ' + axis.toArray())
  assert.equal(flight.path, null)
  assert.ok(flight.camera.getWorldDirection(new V()).angleTo(flight.target.clone().sub(flight.eye)) < 1e-6)
})

test('a bookmark saved as the Cairo flight crosses vertical restores its roll', () => {
  const { flight, search } = wan()
  search('Sydney')
  flight.update(1.5)
  search('Cairo')
  for (let i = 0; i < 27; i++) flight.update(1 / 60)
  flight.win.history.replaceState = (_, __, url) => {
    flight.win.location.hash = url
  }
  flight.remember()
  const copy = rig()
  copy.win.location.hash = flight.win.location.hash
  copy.home(new V(0, 0, 314), new V(), flight.approach)
  const delta = MathUtils.radToDeg(copy.camera.quaternion.angleTo(flight.camera.quaternion))
  assert.ok(delta < 0.00001, 'restoring the bookmark rotated the view by ' + delta + ' degrees')
  flight.update(1.5)
  flight.remember()
  assert.equal(new URLSearchParams(flight.win.location.hash.slice(1)).has('roll'), false)
})
