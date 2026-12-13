import assert from 'node:assert/strict'
import test from 'node:test'
import { Group, Mesh, MeshBasicMaterial, PerspectiveCamera, PlaneGeometry, Vector2, Vector3 } from 'three'
import { Decoder } from '../decoder.js'
import { locators } from '../models.js'
import { pickMesh } from '../picking.js'
import { screenPick } from './center-pick.js'
import { generate } from './generate.js'
import { pulseXYZ } from './free-fixtures.js'
import { landingRig } from './landing-rig.js'

async function check(bytes, index, cable, x, y, eye) {
  const records = []
  const decoder = new Decoder(record => records.push(record))
  decoder.push(bytes)
  decoder.finish()
  const [dict, round] = records
  const rig = landingRig(dict)
  if (eye) rig.flight.pose(eye, new Vector3())
  const pick = await screenPick(dict, rig, round)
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
  // The alpha cutoff is at 7.2 CSS pixels. The same cursor can land
  // on different fragment centres at the edge of the disc.
  assert.equal(at(7, 0, 1), undefined)
  assert.equal(at(7, 0, 4), 0)
  camera.zoom = 2
  assert.equal(at(9), 0)
})

test('overlapping markers respect depth bias, instance order, near fade and clipping', () => {
  const { layer, at } = markers([120, 180, 69, 310, -200])
  assert.equal(at(), 1)
  const wall = new Mesh(new PlaneGeometry(20, 20), new MeshBasicMaterial())
  wall.userData.item = { type: 'node', index: 12 }
  layer.add(wall)
  wall.position.z = -177
  assert.equal(at(), 1)
  wall.position.z = -172
  assert.equal(at(), 0)
  wall.position.z = -110
  assert.equal(at(), 12)
  delete wall.userData.item
  assert.equal(at(), undefined)
})
