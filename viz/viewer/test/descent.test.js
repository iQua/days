import test from 'node:test'
import assert from 'node:assert/strict'
import { Vector3 } from 'three'
import { Descent } from '../descent.js'
test('continuous flight returns home without clipping through GPU cabinets', () => {
  const origin = [new Vector3(40, 98, 119), new Vector3(0, -10, 0)]
  const flight = {
    origin,
    pose(a, b) {
      this.eye = a
      this.target = b
    },
  }
  const path = new Descent(flight)
  path.start()
  let min = Infinity
  for (let i = 0; i < 60 * 46; i++) {
    path.update(1 / 60)
    const { x, y, z } = flight.eye
    assert.ok(y > 4.62 || (z > 47.4 && Math.abs(x) < 2.95))
    min = Math.min(min, flight.eye.distanceTo(new Vector3(1.42, 4.41, 47.28)))
    assert.ok(flight.target.distanceTo(flight.eye) > 1)
  }
  assert.equal(path.running, false)
  assert.ok(min < 6)
  assert.ok(flight.eye.distanceTo(origin[0]) < 1e-8)
})
