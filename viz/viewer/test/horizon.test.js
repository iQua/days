import assert from 'node:assert/strict'
import test from 'node:test'
import { PerspectiveCamera, Vector3 as V } from 'three'
import { Flight } from '../flight.js'
import { approach } from '../tour.js'

test('automatic globe flights and resets stay outside Earth, including antipodes', () => {
  const win = new EventTarget()
  win.location = { hash: '' }
  win.history = { replaceState() {} }
  const canvas = new EventTarget()
  canvas.style = {}
  canvas.ownerDocument = { defaultView: win, body: { dataset: {} } }
  const flight = new Flight(new PerspectiveCamera(), canvas, {})
  const home = new V(0, 0, 314)
  const destination = new V(0, 0, -100)
  flight.home(home, new V(), approach)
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
