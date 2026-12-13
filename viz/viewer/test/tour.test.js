import assert from 'node:assert/strict'
import { readFile } from 'node:fs/promises'
import test from 'node:test'
import { Box3, Line3, Matrix4, PerspectiveCamera, Ray, Vector3 as V } from 'three'
import { Decoder } from '../decoder.js'
import { equipment } from '../hardware.js'
import { layout, project } from '../layout.js'
import { manifest } from '../server.js'
import { projection } from '../store.js'
import { globeApproach, Tour, sitePose } from '../tour.js'
import { worldPlan } from '../world.js'
import { generate } from './generate.js'

const { models } = JSON.parse(await readFile(manifest))

test('a site shot frames its hardware bounds across layouts, device sizes and viewports', () => {
  for (const scale of [0.25, 1, 4]) {
    for (const aspect of [0.55, 1.6]) {
      const camera = new PerspectiveCamera(44, aspect, 1e-5, 1e5)
      const size = new V(3, 1, 2).multiplyScalar(scale)
      const xyz = [0, 0, 250]
      const center = new V(...xyz).add(new V(0, 0, size.y))
      const bounds = new Box3().setFromCenterAndSize(center, new V(size.x, size.z, size.y))
      const matrix = new Matrix4().makeRotationX(Math.PI / 2).setPosition(center)
      const { eye, target } = sitePose(xyz, { dimensions: size, bounds, matrix }, camera)
      assert.ok(center.distanceTo(target) < 1e-8)
      assert.ok(eye.z > center.z && eye.y < center.y)
      camera.position.copy(eye)
      camera.lookAt(target)
      camera.updateMatrixWorld()
      for (const x of [bounds.min.x, bounds.max.x])
        for (const y of [bounds.min.y, bounds.max.y])
          for (const z of [bounds.min.z, bounds.max.z]) {
            const p = new V(x, y, z).project(camera)
            assert.ok(Math.max(Math.abs(p.x), Math.abs(p.y), Math.abs(p.z)) < 1)
          }
    }
  }
})

test('globe approach follows the layout radius at every step through landing', () => {
  const start = { eye: new V(0, 0, 314), target: new V() }
  const end = { eye: new V(103, 0, 0), target: new V(100, 0, 0) }
  const scale = ({ eye, target }) => ({
    eye: eye.clone().multiplyScalar(5),
    target: target.clone().multiplyScalar(5),
  })
  const normal = globeApproach({ positions: [[100, 0, 0]] })(start, end)
  const enlarged = globeApproach({ positions: [[500, 0, 0]] })(scale(start), scale(end))
  for (let i = 0; i <= 90; i++) {
    const a = scale(normal(i / 90))
    const b = enlarged(i / 90)
    assert.ok(b.eye.length() > 500)
    assert.ok(a.eye.distanceTo(b.eye) < 1e-6)
    assert.ok(a.target.distanceTo(b.target) < 1e-6)
  }
})

function sample(topology) {
  let d
  const decoder = new Decoder(r => {
    if (r.type === 'dict') d = r
  })
  for (const frame of generate({ topology, rounds: 1 })) decoder.message(frame)
  decoder.finish()
  return d
}

function setup(d, job = layout(d)) {
  const plan = worldPlan(d, projection(d, false), job)
  equipment(plan, d, models)
  const camera = {
    camera: new PerspectiveCamera(44, 1728 / 1117, 1e-5, 1e5),
    eye: new V(0, 0, 314),
    target: new V(),
    pose(eye, target, orientation) {
      assert.ok(eye.length() > 100)
      assert.ok(eye.distanceTo(target) > 0)
      assert.ok([...eye, ...target].every(Number.isFinite))
      this.eye.copy(eye)
      this.target.copy(target)
      this.camera.position.copy(eye)
      if (orientation) this.camera.quaternion.copy(orientation)
      else this.camera.lookAt(target)
      this.camera.updateMatrixWorld()
      const p = tour.focus.clone().project(this.camera)
      assert.ok(Math.max(Math.abs(p.x), Math.abs(p.y), Math.abs(p.z)) < 1, 'lost ' + tour.focus.toArray())
    },
  }
  const tour = new Tour(camera, d, plan)
  const site = i => sitePose(plan.positions[i], plan.devices[i], camera.camera)
  return { camera, positions: plan.positions, plan, tour, site }
}

test('Abilene guided flight visits all 11 switches and settles on one router', () => {
  const d = sample('abilene')
  const { tour, camera, site } = setup(d)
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
    const expected = site(tour.current).target
    if (camera.target.distanceTo(expected) < 0.01) visited.add(tour.current)
  }
  assert.equal(tour.step, 11)
  assert.deepEqual(visited, new Set(Array.from({ length: 11 }, (_, i) => i + 11)))
  const end = site(tour.current)
  assert.ok(camera.eye.distanceTo(end.eye) < 1e-7)
  assert.ok(camera.target.distanceTo(end.target) < 1e-7)
  assert.ok(Math.abs(frames / 60 - tour.duration) <= 1 / 60)
})

test('site camera is above and south of a router and remains finite at either pole', () => {
  const d = sample('wan')
  const job = layout(d)
  job.positions.splice(0, 3, [0, 0, 100], [0, 100, 0], [0, -100, 0])
  const { site, plan } = setup(d, job)
  const p = site(0)
  assert.deepEqual(p.target, plan.devices[0].bounds.getCenter(new V()))
  assert.ok(p.eye.y < 0 && p.eye.z > p.target.z)
  for (const i of [1, 2]) assert.ok(site(i).eye.length() > 101)
})

test('the host shelf is viewed from its open side, clear of the co-located router', () => {
  const { plan, site } = setup(sample('abilene'))
  for (const { members, index } of plan.sites) {
    const router = plan.devices[index]
    const box = new Box3()
    for (const { bounds } of models[router.id].lods) {
      box.expandByPoint(new V(...bounds.min))
      box.expandByPoint(new V(...bounds.max))
    }
    const host = members.find(i => i !== index)
    const { eye, target } = site(host)
    const inverse = router.matrix.clone().invert()
    const sight = new Line3(eye.applyMatrix4(inverse), target.applyMatrix4(inverse))
    const hit = new Ray(sight.start, sight.delta(new V()).normalize()).intersectBox(box, new V())
    assert.ok(!hit || hit.distanceTo(sight.start) > sight.distance(), 'router occluded host ' + host)
  }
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
  const { tour, camera, positions, plan, site } = setup(d)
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
        const fibre = plan.edges.find(e => e.index === tour.link).points.map(p => new V(...p))
        assert.ok(new Box3().setFromPoints(fibre).expandByScalar(1e-8).containsPoint(tour.focus))
        seen.add(tour.link)
      } else if (!local && camera.target.length() > 101) seen.add(tour.link)
      tour.update(1 / 60)
    }
    assert.deepEqual([...seen], hops)
    assert.ok(camera.target.distanceTo(site(d.links[hops.at(-1)].to).target) < 1e-6)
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
    hardware: positions.map(() => ({ kind: 1 })),
    n_links: positions.length - 1,
  }
  const { camera, tour } = setup(d, { kind: 'globe', positions })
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
  const { camera, positions, tour, plan } = setup(d)
  const index = d.routes[0].forward[0],
    to = d.links[index].to
  const p = new V(...positions[to]).setLength(100.3)
  const a = p.clone().add(new V(-0.25, 0, 0)),
    b = p.clone().add(new V(0.25, 0, 0))
  const middle = p.clone().add(new V(0, 0.23, 0))
  plan.edges.find(e => e.index === index).points = [a, middle, b].map(v => v.toArray())
  tour.follow([index])
  tour.update(4 + 1.1)
  assert.ok(camera.target.distanceTo(middle) < 1e-6)
})
