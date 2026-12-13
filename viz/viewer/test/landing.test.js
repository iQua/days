import assert from 'node:assert/strict'
import test from 'node:test'
import { Box3, Group, Line3, Matrix4, Vector3 as V } from 'three'
import { Decoder } from '../decoder.js'
import { readFileSync } from 'node:fs'
import { recording } from '../server.js'
import { pulseHost } from './landing-view.js'
import { sightlines } from '../sight.js'
import { basis } from '../sites.js'
import { generate } from './generate.js'
import { landingRig, models } from './landing-rig.js'
import { raycast } from './raycast.js'

test('a full-range alternative wins before a shorter shot through a narrow opening', () => {
  const normal = new V(0, 0, 1)
  const target = new V()
  const box = (min, max) => {
    const bounds = new Box3(new V(...min), new V(...max))
    return { bounds, localBox: bounds, matrix: new Matrix4() }
  }
  const device = box([-0.5, -0.5, -0.5], [0.5, 0.5, 0.5])
  const shot = (...walls) =>
    sightlines({ devices: [device] }, [device, ...walls]).land(target, normal, 8, { device, face: normal })
      .eye
  assert.deepEqual(shot(), new V(0, 0, 8))
  const turn = shot(box([-1, -1, 2], [1, 1, 3]))
  assert.ok(turn.x > 1 && Math.abs(turn.length() - 8) < 1e-6)
  const close = shot(box([-10, -10, 2], [10, 10, 3]))
  assert.ok(close.z > 0.5 && close.z < 2 && close.length() > 2)
})

test('the geographic port console obstructs the hardware behind its sockets', () => {
  const position = [60, 80, 0]
  const frame = basis(position).setPosition(...position)
  const firstHit = raycast(new Group(), [], models, [{ position }])
  const local = z => new V(0.2, 0.2, z).applyMatrix4(frame)
  assert.equal(firstHit(local(2), local(0.721)), null)
  assert.equal(firstHit(local(2), local(0))?.id, 'console')
})

test('the ray oracle sees a rotated rack roof and leaves its open front clear', () => {
  const matrix = new Matrix4()
    .makeRotationY(0.67)
    .setPosition(-10, 2, 20)
    .scale(new V(3.74, 2.22, 3.87))
  const firstHit = raycast(new Group(), [{ id: 'rack', hw: null, matrix }], models)
  const local = (x, y, z) => new V(x, y, z).applyMatrix4(matrix)
  const center = local(0, 0, 0)
  assert.equal(firstHit(local(0, 0, 1), center), null)
  assert.equal(firstHit(local(0, 2, 0), local(0, 1.5, 0)), null)
  assert.equal(firstHit(local(0, 2, 0), center)?.id, 'rack')
  assert.equal(firstHit(local(0.27, 0, 1), local(0.27, 0, 0))?.id, 'rack')
})

function landings(options, witness, bytes = generate({ ...options, rounds: 1 })[0]) {
  let dict
  new Decoder(r => {
    if (r.type === 'dict') dict = r
  }).push(bytes)
  const { plan, firstHit, flight, probe, land } = landingRig(dict)
  const failures = []
  const origin = new V()
  const radius = plan.sites && Math.hypot(...plan.positions[0])
  for (let i = 0; i < dict.n_hw; i++) {
    for (const method of ['fly', 'click']) {
      land({ type: 'node', index: i }, method)
      const { eye, target } = flight
      const { inside, visible } = probe(flight, [target])
      const first = firstHit(eye, target)
      if (radius) {
        const sight = new Line3(eye, target)
        assert.ok(sight.closestPointToPoint(origin, true, new V()).length() > radius, 'globe blocks ' + i)
      }
      if (inside || !visible || first?.hw !== i) failures.push({ i, method, inside, visible, first })
      if (!radius) {
        // Reaching a blank underside still hides the front of the device.
        const { matrix, localBox } = plan.devices[i]
        const face = localBox.getCenter(new V()).setZ(localBox.max.z).applyMatrix4(matrix)
        const front = firstHit(eye, face)
        if (front?.hw !== i || front.distance < eye.distanceTo(face) - 1e-6 || !probe(flight, [face]).visible)
          failures.push({ i, method, front })
      }
    }
  }
  flight.dispose()
  const example = failures.find(f => f.i === witness) ?? failures[0]
  console.log(options, dict.n_hw * 2, 'landings,', failures.length, 'failures', example ?? '')
  assert.equal(failures.length, 0, JSON.stringify(failures.slice(0, 3)))
}

for (const spines of [8, 29, 30, 64]) {
  test(`Clos ${spines} spines, every device is visible after fly-to and click from home`, () =>
    landings({ topology: 'clos', slice: true, spines }, 0))
}

test('Clos 64 leaves and 64 spines, every device remains visible across the full ring', () =>
  landings({ topology: 'clos', slice: true, leaves: 64, spines: 64 }, 0))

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
]) {
  test(`${topology}, every device is visible after fly-to and click from home`, () =>
    landings({ topology }, { torus: 38, dragonfly: 64, overlay: 3 }[topology]))
}

test('recorded Abilene, every hardware landing', { skip: !recording }, () =>
  landings('Scalar Abilene', 0, readFileSync(recording)),
)
test('pulse-host, every hardware landing', async () => landings('pulse-host', 0, await pulseHost()))
