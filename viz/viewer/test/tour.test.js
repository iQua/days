import assert from 'node:assert/strict'
import test from 'node:test'
import { Vector3 as V } from 'three'
import { Decoder } from '../decoder.js'
import { layout, project } from '../layout.js'
import { Tour, sitePose } from '../tour.js'
import { generate } from './generate.js'

function sample(topology) {
  let d
  const decoder = new Decoder(r => {
    if (r.type === 'dict') d = r
  })
  for (const frame of generate({ topology, rounds: 1 })) decoder.message(frame)
  decoder.finish()
  return d
}

function setup(d) {
  const { positions } = layout(d)
  const camera = {
    eye: new V(0, 0, 314),
    target: new V(),
    pose(eye, target) {
      assert.ok(eye.length() > 100)
      assert.ok(eye.distanceTo(target) > 0)
      assert.ok([...eye, ...target].every(Number.isFinite))
      this.eye.copy(eye)
      this.target.copy(target)
    },
  }
  return { camera, positions, tour: new Tour(camera, d, positions) }
}

test('Abilene guided flight visits all 11 switches and settles on one router', () => {
  const d = sample('abilene')
  const { tour, camera, positions } = setup(d)
  tour.start()
  assert.equal(tour.count, 11)
  assert.equal(tour.step, 1)
  assert.equal(tour.link, undefined)
  assert.ok(tour.duration >= 58 && tour.duration <= 65)
  assert.ok(Math.abs(camera.eye.length() - 314) < 1e-6)
  const visited = new Set()
  let frames = 0
  while (tour.running) {
    assert.ok(frames++ < 4000)
    const prev = camera.eye.clone()
    const direction = camera.target.clone().sub(prev)
    tour.update(1 / 60)
    assert.ok(prev.distanceTo(camera.eye) < 2)
    assert.ok(direction.angleTo(camera.target.clone().sub(camera.eye)) < 0.03)
    const expected = sitePose(positions[tour.current]).target
    if (camera.target.distanceTo(expected) < 0.01) visited.add(tour.current)
  }
  assert.equal(tour.step, 11)
  assert.deepEqual(visited, new Set(Array.from({ length: 11 }, (_, i) => i + 11)))
  const end = sitePose(positions[tour.current])
  assert.ok(camera.eye.distanceTo(end.eye) < 1e-7)
  assert.ok(camera.target.distanceTo(end.target) < 1e-7)
  assert.ok(Math.abs(frames / 60 - tour.duration) <= 1 / 60)
})

test('site camera is above and south of a router and remains finite at either pole', () => {
  const p = sitePose([0, 0, 100])
  assert.deepEqual(p.target, new V(0, 0, 100.28))
  assert.ok(p.eye.distanceTo(new V(0.5, -2.18, 101.31)) < 1e-8)
  for (const y of [-100, 100]) assert.ok(sitePose([0, y, 0]).eye.length() > 101)
})

test('the same itinerary visits every site on the full globe and its scale extension', () => {
  for (const [name, count] of [
    ['globe', 512],
    ['globe2000', 2000],
  ]) {
    const d = sample(name)
    const { tour } = setup(d)
    const visited = new Set()
    tour.start()
    while (tour.running) {
      assert.equal(d.hardware[tour.current].kind, 1)
      assert.ok(!visited.has(tour.current))
      visited.add(tour.current)
      tour.skip()
    }
    assert.equal(visited.size, count)
  }
})

test('follow names each directed Abilene hop in order, including co-located access links', () => {
  const d = sample('abilene')
  const { tour, camera, positions } = setup(d)
  for (const hops of [d.routes[0].forward, d.routes[0].reverse]) {
    const seen = new Set()
    tour.follow(hops)
    assert.equal(tour.count, hops.length)
    let frames = 0
    while (tour.running) {
      assert.ok(frames++ < 6000)
      assert.equal(tour.link, hops[tour.step - 1])
      assert.equal(tour.current, d.links[tour.link].to)
      const link = d.links[tour.link]
      const local = positions[d.lps[link.sender].hw].every((x, i) => x === positions[link.to][i])
      if (local && (tour.index || tour.time >= tour.intro)) {
        const r = camera.target.length()
        assert.ok(r >= 100.079 && r <= 100.411, 'Co-located access stays on its fibre')
        seen.add(tour.link)
      } else if (!local && camera.target.length() > 101) seen.add(tour.link)
      tour.update(1 / 60)
    }
    assert.deepEqual([...seen], hops)
    assert.ok(camera.target.distanceTo(sitePose(positions[d.links[hops.at(-1)].to]).target) < 1e-6)
  }
})

test('pause, skip and stop remain deterministic across frame rates and long updates', () => {
  const d = sample('abilene')
  const a = setup(d),
    b = setup(d)
  a.tour.start()
  b.tour.start()
  a.tour.paused = true
  a.tour.update(12)
  assert.deepEqual(a.camera.eye, b.camera.eye)
  a.tour.paused = false
  a.tour.update(26)
  for (let i = 0; i < 26 * 60; i++) b.tour.update(1 / 60)
  assert.ok(a.camera.eye.distanceTo(b.camera.eye) < 1e-7)
  const index = a.tour.step
  a.tour.paused = true
  a.tour.skip()
  assert.equal(a.tour.step, index + 1)
  assert.ok(a.tour.paused)
  a.tour.stop()
  const prev = a.camera.eye.clone()
  a.tour.update(25)
  assert.deepEqual(a.camera.eye, prev)
  a.tour.follow([])
  assert.equal(a.tour.running, false)
})

test('a route crossing the poles and dateline stays above the surface without abrupt yaw', () => {
  const positions = [
    [82, -90],
    [82, 90],
    [40, 179],
    [41, -179],
    [0, 0],
    [0, 180],
    [-78, -90],
    [89, 90],
    [55, -90],
    [-60, 90],
  ].map(p => project(...p))
  const d = {
    links: positions.slice(1).map((_, i) => ({ sender: i, to: i + 1 })),
    lps: positions.map((_, hw) => ({ hw })),
  }
  const camera = {
    eye: new V(0, 0, 314),
    target: new V(),
    pose(eye, target) {
      this.eye = eye
      this.target = target
    },
  }
  const tour = new Tour(camera, d, positions)
  tour.follow(d.links.map((_, i) => i))
  let heading
  for (let i = 0; i <= Math.ceil(tour.duration * 60); i++) {
    tour.update(1 / 60)
    const v = camera.eye.clone().sub(camera.target)
    v.y = 0
    if (heading) assert.ok(v.angleTo(heading) < 0.1)
    assert.ok(camera.eye.length() > 100)
    heading = v
  }
})

test('route camera crosses the actual access cable between two offset sockets', () => {
  const d = sample('abilene')
  const { camera, positions } = setup(d)
  const index = d.routes[0].forward[0],
    to = d.links[index].to
  const p = new V(...positions[to]).setLength(100.3)
  const a = p.clone().add(new V(-0.25, 0, 0)),
    b = p.clone().add(new V(0.25, 0, 0))
  const middle = p.clone().add(new V(0, 0.23, 0))
  const tour = new Tour(camera, d, positions, [{ index, points: [a, middle, b].map(v => v.toArray()) }])
  tour.follow([index])
  tour.update(4 + 1.1)
  assert.ok(camera.target.distanceTo(middle) < 1e-6)
})
