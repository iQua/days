import assert from 'node:assert/strict'
import test from 'node:test'
import { PerspectiveCamera, Vector3 as V } from 'three'
import { Flight } from '../flight.js'

function rig(hash = '', hit = null) {
  const win = new EventTarget()
  win.location = new URL('https://example.test/?source=live' + hash)
  win.history = {
    replaceState(_, __, url) {
      win.location = new URL(url, win.location)
    },
  }
  const canvas = new EventTarget()
  canvas.ownerDocument = { defaultView: win, body: { dataset: {} } }
  canvas.style = {}
  canvas.setPointerCapture = () => {}
  canvas.getBoundingClientRect = () => ({ left: 0, top: 0, width: 1000, height: 500 })
  const camera = new PerspectiveCamera(90, 2, 1e-7, 1e10)
  const selection = []
  const flight = new Flight(camera, canvas, { pick: () => hit, change: h => selection.push(h) })
  flight.home(new V(0, 0, 10), new V())
  const send = (type, fields) => {
    const event = Object.assign(new Event(type, { cancelable: true }), fields)
    const target = type.startsWith('key') || type === 'blur' ? win : canvas
    target.dispatchEvent(event)
    return event.defaultPrevented
  }
  function pointer(type, clientX, clientY, pointerId = 1, button = 0) {
    send('pointer' + type, { pointerId, clientX, clientY, button })
  }
  function step(count = 1) {
    for (let i = 0; i < count; i++) flight.update(1 / 60)
  }
  return { win, canvas, camera, flight, selection, send, pointer, step }
}

function near(a, b, tolerance = 1e-9) {
  assert.ok(Math.abs(a - b) < tolerance, a + ' ≠ ' + b)
}

test('a floating camera eases exponentially across six decades and resets to home', () => {
  const { flight, camera, step } = rig()
  const far = new V(1e7, -1e7, 1e7)
  flight.pose(far.clone().add(new V(0, 0, 1000)), far)
  flight.flyTo(far, 0.001, 2)
  step(60)
  near(flight.distance, 1, 1e-8)
  step(61)
  near(flight.distance, 0.001, 1e-9)
  assert.deepEqual(camera.position, new V())
  assert.deepEqual(flight.target, far)
  flight.reset()
  step(100)
  near(flight.eye.distanceTo(new V(0, 0, 10)), 0)
  near(flight.target.length(), 0)
})

test('off-axis flights pull back between distant sites and finish looking at the selection', () => {
  const hit = { point: new V(100, 0, 0), distance: 2, direction: new V(1, 0, 0) }
  const { flight, camera, selection, pointer, step } = rig('', hit)
  pointer('down', 500, 250)
  pointer('up', 500, 250)
  assert.deepEqual(selection, [hit])
  step(45)
  assert.ok(flight.target.x > 0 && flight.target.x < 100)
  assert.ok(flight.distance > 10)
  step(46)
  near(flight.eye.distanceTo(new V(102, 0, 0)), 0)
  near(camera.getWorldDirection(new V()).distanceTo(new V(-1, 0, 0)), 0)
  assert.deepEqual(hit.point, new V(100, 0, 0))
})

test('orbit rotates the eye, pan translates the rig and mouse-look turns in place', () => {
  const { flight, pointer, selection, step } = rig()
  assert.equal(flight.mode, 'Orbit')
  function drag(button) {
    pointer('down', 200, 100, 1, button)
    pointer('move', 270, 130, 1, button)
    pointer('up', 270, 130, 1, button)
    step(60)
  }
  drag(0)
  assert.ok(flight.eye.x < 0 && flight.eye.y > 0)
  near(flight.distance, 10)
  near(flight.target.length(), 0)
  drag(2)
  assert.ok(flight.target.length() > 0)
  const eye = flight.eye.clone()
  const target = flight.target.clone()
  flight.toggle()
  assert.equal(flight.mode, 'Fly')
  drag(0)
  near(flight.eye.distanceTo(eye), 0)
  assert.ok(flight.target.distanceTo(target) > 0)
  assert.deepEqual(selection, [])
})

test('wheel and trackpad dolly keep the point under the cursor fixed even at a different depth', () => {
  const { flight, send, step } = rig('', { point: new V(2, 0, 5), distance: 0.1 })
  assert.ok(send('wheel', { clientX: 625, clientY: 250, deltaY: -150, deltaMode: 0 }))
  step(10)
  const z = flight.eye.z
  assert.ok(z > 5 && z < 10)
  near((2.5 - flight.eye.x) / (z - 5), 0.5)
  step(90)
  assert.ok(flight.eye.z < z)
  near((2.5 - flight.eye.x) / (flight.eye.z - 5), 0.5)
})

test('a two-finger spread combines pan and zoom without firing a click', () => {
  const { flight, pointer, step, selection } = rig()
  pointer('down', 400, 250, 1)
  pointer('down', 600, 250, 2)
  pointer('move', 800, 250, 2)
  pointer('up', 400, 250, 1)
  pointer('up', 800, 250, 2)
  step(100)
  near(flight.distance, 5, 1e-6)
  near(flight.eye.x, -2, 1e-6)
  assert.deepEqual(selection, [])
})

test('dolly stops at representable separation and can still return home', () => {
  const { flight, send, step } = rig()
  const anchor = new V(0, 0, 10000000)
  flight.pose(anchor.clone().add(new V(0, 0, 0.01)), anchor)
  for (let i = 0; i < 150; i++) {
    send('wheel', { clientX: 500, clientY: 250, deltaY: -500, deltaMode: 0 })
    step()
    assert.ok(flight.distance > 0 && Number.isFinite(flight.distance))
  }
  flight.reset()
  for (let i = 0; i < 100; i++) {
    step()
    assert.ok(flight.distance > 0 && Number.isFinite(flight.distance))
  }
  near(flight.distance, 10)
})

test('a drag interrupts a flight and a cancelled touch never activates a selection', () => {
  const { flight, selection, pointer, step } = rig()
  flight.flyTo(new V(20, 30, 40), 0.002)
  step(20)
  const at = flight.target.clone()
  pointer('down', 100, 100)
  pointer('move', 150, 100)
  pointer('up', 150, 100)
  step(90)
  assert.deepEqual(flight.target, at)
  pointer('down', 100, 100)
  pointer('cancel', 100, 100)
  pointer('up', 100, 100)
  assert.deepEqual(selection, [])
})

test('a press immediately interrupts travel and releases as one click on empty space', () => {
  const { flight, selection, pointer, step } = rig()
  flight.flyTo(new V(20, 0, 0), 2)
  step(88)
  pointer('down', 500, 250)
  const eye = flight.eye.clone()
  step(5)
  pointer('up', 500, 250)
  assert.deepEqual(flight.eye, eye)
  assert.deepEqual(selection, [null])
})

test('keyboard flight is damped, frame-rate independent and respects Shift, focus, blur and overlays', () => {
  const fly = (boost, fps) => {
    const r = rig()
    r.flight.toggle()
    if (boost) r.send('keydown', { code: 'ShiftLeft' })
    r.send('keydown', { code: 'KeyW' })
    for (let i = 0; i < fps / 2; i++) r.flight.update(1 / fps)
    return r
  }
  const { flight, canvas, send, step } = fly(false, 60)
  const z = flight.eye.z
  assert.ok(z < 10 && z > 0)
  near(fly(false, 120).flight.eye.z, z)
  assert.ok(10 - fly(true, 60).flight.eye.z > 2 * (10 - z))
  send('keyup', { code: 'KeyW' })
  step()
  assert.ok(flight.eye.z < z)
  send('blur', {})
  const stopped = flight.eye.clone()
  step(30)
  assert.deepEqual(flight.eye, stopped)
  const doc = canvas.ownerDocument
  doc.activeElement = { closest: () => true }
  send('keydown', { code: 'ArrowRight' })
  step(10)
  doc.activeElement = null
  doc.body.dataset.blocked = 'true'
  send('keydown', { code: 'KeyD' })
  step(10)
  doc.body.dataset.blocked = 'false'
  step(10)
  assert.deepEqual(flight.eye, stopped)
  send('keydown', { code: 'ArrowRight' })
  step(10)
  assert.ok(flight.eye.x > 0)
  doc.body.dataset.blocked = 'true'
  const paused = flight.eye.clone()
  step(10)
  doc.body.dataset.blocked = 'false'
  step(10)
  assert.deepEqual(flight.eye, paused)
  flight.dispose()
  send('keydown', { code: 'ArrowLeft' })
  const last = flight.eye.clone()
  step(10)
  assert.deepEqual(flight.eye, last)
})

test('bookmarks round-trip the exact pose and mode once, preserving the source query and hash', () => {
  const { flight, win, step } = rig('#map=1')
  const eye = new V(1.000000000001, 1e-7, 3)
  const target = new V(1, 2e-7, 3)
  flight.pose(eye, target)
  flight.toggle()
  step(60)
  assert.equal(win.location.search, '?source=live')
  assert.equal(new URLSearchParams(win.location.hash.slice(1)).get('map'), '1')
  const restored = rig(win.location.hash).flight
  assert.equal(restored.mode, 'Fly')
  assert.deepEqual(restored.eye, eye)
  assert.deepEqual(restored.target, target)
  restored.home(new V(0, 0, 15), new V())
  assert.equal(restored.distance, 15)
  for (const bad of ['0,0,0,0,0,0', '1,2,3,0,0,NaN', ',2,3,4,5,6', '1,2,3', '1e308,0,0,-1e308,0,0']) {
    assert.equal(rig('#camera=' + bad).flight.distance, 10)
  }
})
