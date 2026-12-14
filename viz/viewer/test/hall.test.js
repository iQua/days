import assert from 'node:assert/strict'
import test from 'node:test'
import { Group, Matrix4, Vector3 } from 'three'
import { hallInterior } from '../assets.js'
import { Decoder } from '../decoder.js'
import { trayHeight } from '../world.js'
import { generate } from './generate.js'
import { landingRig } from './landing-rig.js'

let dict
new Decoder(record => (dict = record)).push(generate({ topology: 'clos', rounds: 1 })[0])
const { plan, layer } = landingRig(dict)

test('the containment glass leaves devices pickable and all tray bundles sit below live links', () => {
  const panes = layer.children.find(m => m.material.transparent)
  assert.equal(panes.count, (plan.hall.rows.length - 1) * 4)
  assert.equal(panes.material.depthWrite, false)
  assert.ok(panes.renderOrder < 0, 'glass must contribute to the picker backdrop')
  assert.equal(panes.userData.items, undefined)
  const bundles = layer.getObjectByName('Cable bundles')
  const matrix = new Matrix4()
  assert.ok(bundles.count >= 3 * plan.hall.rows.length)
  for (let i = 0; i < bundles.count; i++) {
    bundles.getMatrixAt(i, matrix)
    assert.ok(bundles.geometry.boundingBox.clone().applyMatrix4(matrix).max.y < trayHeight)
  }
})

test('the interior recedes on exit, with spine patch cords still visible in the cutaway', () => {
  const group = new Group()
  const update = hallInterior(group, plan)
  const room = group.getObjectByName('Hall shell')
  const ceiling = room.getObjectByName('Ceiling')
  const fibre = group.getObjectByName('Spine fibre')
  update(new Vector3(0, 6, 12))
  assert.ok(room.visible && ceiling.visible)
  update(new Vector3(0, 14, 12))
  assert.ok(room.visible && !ceiling.visible)
  update(new Vector3(0, 26, 12))
  assert.ok(!room.visible)
  assert.ok(fibre.visible)
  update(new Vector3(plan.hall.width, 6, 12))
  assert.ok(!room.visible)
  update(new Vector3(0, 6, 12))
  assert.ok(room.visible)
  assert.ok(fibre.geometry.attributes.position.array.every(Number.isFinite))
})
