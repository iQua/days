import assert from 'node:assert/strict'
import test from 'node:test'
import { Group, Mesh, MeshBasicMaterial, PerspectiveCamera, PlaneGeometry, Vector2, Vector3 } from 'three'
import { Decoder } from '../decoder.js'
import { locators } from '../models.js'
import { pickMesh } from './triangles.js'
import { screenPick } from './center-pick.js'
import { generate } from './generate.js'
import { pulseXYZ, stacked } from './free-fixtures.js'
import { landingRig } from './landing-rig.js'

async function setup(bytes) {
  const records = []
  const decoder = new Decoder(record => records.push(record))
  decoder.push(bytes)
  decoder.finish()
  const [dict, round] = records
  const rig = landingRig(dict)
  return { rig, pick: await screenPick(dict, rig, round), end: records.at(-1) }
}

async function check(bytes, index, cable, x, y, eye) {
  const { rig, pick } = await setup(bytes)
  if (eye) rig.flight.pose(eye, new Vector3())
  const at = () => pick(rig.flight, null, x, y, 2)
  assert.deepEqual(at(), { type: 'node', index })
  const markers = rig.layer.children.find(mesh => mesh.userData.locators)
  markers.visible = false
  const below = at()
  assert.equal(below.type, 'link')
  assert.equal(below.index, cable)
  markers.visible = true
  assert.deepEqual(at(), { type: 'node', index })
  rig.flight.dispose()
}

test('dragonfly home at DPR 2, GPU 2 locator at (956,467) covers L74', async () => {
  await check(Buffer.concat(generate({ topology: 'dragonfly', rounds: 96 })), 2, 74, 956, 467)
})

test('pulse XYZ at DPR 2, H0 locator at (717,447) covers L1', async () => {
  await check(await pulseXYZ(), 0, 1, 717, 447, new Vector3(0, 0, 500))
})

test('stacked XYZ, an invisible R0 marker never captures the visible H0', async () => {
  const bytes = await stacked()
  assert.equal(bytes.length, 2254)
  const { rig, pick, end } = await setup(bytes)
  assert.equal(end.digest, 0x623272bdb5dd355fn)
  let misses = 0
  for (const height of [69, 68]) {
    rig.flight.pose(new Vector3(0, height, 11), new Vector3(0, -1, 0))
    for (const dpr of [1, 2]) {
      const owners = {}
      for (let y = 447; y <= 453; y++)
        for (let x = 717; x <= 723; x++) {
          const item = pick(rig.flight, null, x, y, dpr)
          const key = item?.type + '/' + item?.index
          owners[key] = (owners[key] ?? 0) + 1
          if (item?.type !== 'node' || item.index !== 0) misses++
        }
      console.log({ height, dpr, owners })
    }
  }
  rig.flight.dispose()
  assert.equal(misses, 0)
})

function markers(depths) {
  const layer = new Group()
  const plan = { positions: depths.map(z => [0, 0, -z]) }
  locators(layer, plan, { n_hw: depths.length, hardware: depths.map(() => ({ kind: 1 })) })
  // At this field of view and height, a unit shader radius spans 8 CSS pixels.
  const camera = new PerspectiveCamera(90, 2, 0.1, 300)
  const viewport = new Vector2(4480, 2240)
  function at(x = 0, y = 0, dpr = 1) {
    layer.updateMatrixWorld()
    camera.updateProjectionMatrix()
    const ndc = new Vector2((2 * x) / viewport.x, (-2 * y) / viewport.y)
    return pickMesh(layer, camera, ndc, viewport, plan, dpr)?.index
  }
  return { layer, camera, at }
}

test('the fragment footprint includes the coloured ring and opaque backing but leaves the corners clear', () => {
  const { camera, at } = markers([120])
  assert.equal(at(0), 0)
  assert.equal(at(3), 0)
  assert.equal(at(4), 0)
  assert.equal(at(6, 6), undefined)
  // At 4x this edge fragment falls just inside the disc but its
  // effective alpha is below one 8-bit step.
  assert.equal(at(7, 0, 1), undefined)
  assert.equal(at(7, 0, 4), undefined)
  camera.zoom = 1.04
  assert.equal(at(7, 0, 1), undefined)
  assert.equal(at(7, 0, 2), 0)
  camera.zoom = 2
  assert.equal(at(9), 0)
})

test('the product of radial opacity and distance fade must reach one 8-bit step', () => {
  assert.equal(markers([69]).at(), undefined)
  assert.equal(markers([70.859]).at(), undefined)
  assert.equal(markers([71.5]).at(), undefined)
  assert.equal(markers([71.7]).at(), 0)
  const { at } = markers([72.5])
  assert.equal(at(), 0)
  assert.equal(at(6), undefined)
  assert.equal(markers([120]).at(6), 0)
})

test('overlapping markers respect actual depth, instance order, near fade and clipping', () => {
  const { layer, at } = markers([120, 180, 69, 310, -200])
  assert.equal(at(), 1)
  const wall = new Mesh(new PlaneGeometry(20, 20), new MeshBasicMaterial())
  wall.userData.item = { type: 'node', index: 12 }
  layer.add(wall)
  wall.position.z = -181
  assert.equal(at(), 1)
  wall.position.z = -177
  assert.equal(at(), 0)
  wall.position.z = -172
  assert.equal(at(), 0)
  wall.position.z = -110
  assert.equal(at(), 12)
  delete wall.userData.item
  assert.equal(at(), undefined)
})
