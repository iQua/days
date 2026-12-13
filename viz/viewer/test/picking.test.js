import assert from 'node:assert/strict'
import test from 'node:test'
import * as T from 'three'
import { foreground } from '../picking.js'
import { pickMesh } from './triangles.js'
import { centerPick } from './center-pick.js'
import { network } from '../geometry.js'
import { generate } from './generate.js'
import { Decoder } from '../decoder.js'
import { landingRig } from './landing-rig.js'

test('overlay 252 and 1052 pick the visible switch at centre, not a neighbour behind the camera', async () => {
  let dict
  new Decoder(d => (dict = d)).message(generate({ topology: 'overlay', rounds: 1 })[0])
  const rig = landingRig(dict)
  const check = await centerPick(dict, rig)
  for (const index of [252, 1052]) {
    const item = { type: 'node', index }
    rig.land(item, 'fly')
    check(rig.flight, item)
  }
  rig.flight.dispose()
})

test('only visible triangles between the clip planes win, including unselectable occluders', () => {
  const camera = new T.PerspectiveCamera(44, 1, 0.1, 100)
  const layer = new T.Group()
  const material = new T.MeshBasicMaterial()
  const mesh = new T.InstancedMesh(new T.BoxGeometry(0.1, 0.1, 0.01), material, 5)
  const items = (mesh.userData.items = [])
  const place = (i, z) => {
    mesh.setMatrixAt(i, new T.Matrix4().makeTranslation(0, 0, z))
    mesh.instanceMatrix.needsUpdate = true
    items[i] = { type: 'node', index: i }
  }
  for (const [i, z] of [1, -0.01, -8, -2, -105].entries()) place(i, z)
  layer.add(mesh)
  const wall = new T.Mesh(new T.BoxGeometry(), material)
  wall.position.z = -1
  layer.add(wall)
  const cast = () => {
    layer.updateMatrixWorld()
    return pickMesh(layer, camera, new T.Vector2(), new T.Vector2(900, 900), {})
  }
  assert.equal(cast(), undefined)
  wall.visible = false
  assert.deepEqual(cast(), items[3])
  place(3, 2)
  assert.deepEqual(cast(), items[2])
  mesh.count = 2
  assert.equal(cast(), undefined)
  place(0, -4)
  assert.deepEqual(cast(), items[0])
  mesh.visible = false
  assert.equal(cast(), undefined)
})

test('the planet and the LOD coverage mask reject hidden instance triangles', () => {
  const camera = new T.PerspectiveCamera(44, 1, 0.1, 1000)
  const layer = new T.Group()
  layer.position.z = -300
  const mesh = new T.InstancedMesh(new T.BoxGeometry(), new T.MeshBasicMaterial(), 3)
  mesh.userData.shared = true
  mesh.userData.items = [0, 1, 2].map(index => ({ type: 'node', index }))
  for (const [i, z] of [104, 102, -102].entries()) {
    mesh.setMatrixAt(i, new T.Matrix4().makeTranslation(0, 0, z))
    mesh.setColorAt(i, new T.Color(0, i === 0 ? 0 : 1, 0))
  }
  layer.add(mesh)
  layer.updateMatrixWorld()
  const cast = () => pickMesh(layer, camera, new T.Vector2(), new T.Vector2(900, 900), { sites: [] })
  assert.equal(cast()?.index, 1)
  mesh.setColorAt(1, new T.Color(0, 0, 0))
  assert.equal(cast(), undefined)
  mesh.setColorAt(0, new T.Color(0, 1, 0))
  assert.equal(cast()?.index, 0)
})

test('a ribbon ray must hit the projected, clipped filament in front of any solid', () => {
  const camera = new T.PerspectiveCamera(44, 1, 0.1, 100)
  const layer = new T.Group()
  const viewport = new T.Vector2(900, 900)
  const edge = {
    points: [
      [-1, 0, -2],
      [1, 0, -2],
    ],
    lane: 1,
    index: 5,
    row: 0,
    source: 0,
    target: 1,
  }
  const plan = { edges: [edge], kind: 'layered' }
  const graphic = network(layer, { links: [] }, plan, { viewport: { value: viewport } })
  graphic.update(null, 1n, null, 1 / 60, false)
  const cast = y => {
    layer.updateMatrixWorld()
    return pickMesh(layer, camera, new T.Vector2(0, (2 * y) / 900), viewport, plan)
  }
  assert.equal(cast(0), undefined)
  assert.equal(cast(2.1)?.index, 5)
  const wall = new T.Mesh(new T.BoxGeometry(), new T.MeshBasicMaterial())
  layer.add(wall)
  wall.position.z = -1
  assert.equal(cast(2.1), undefined)
  wall.position.z = -4
  assert.equal(cast(2.1)?.index, 5)
  layer.position.z = 3
  assert.equal(cast(2.1), undefined)
})

test('highlighted cable triangles are pickable in free space and masked at the chassis', () => {
  const camera = new T.PerspectiveCamera(44, 1, 0.1, 100)
  const layer = new T.Group()
  const viewport = new T.Vector2(900, 900)
  const edge = {
    points: [
      [-1, 0, -2],
      [1, 0, -2],
    ],
    lane: 1,
    index: 5,
    row: 0,
    source: 0,
    target: 1,
  }
  const plan = { edges: [edge], kind: 'layered' }
  const graphic = network(layer, { links: [] }, plan, { viewport: { value: viewport } })
  const active = { links: new Set([5]) }
  graphic.highlight(active, { type: 'node', index: 0 })
  graphic.update(null, 1n, active, 1 / 60, false)
  const cast = () => {
    layer.updateMatrixWorld()
    return pickMesh(layer, camera, new T.Vector2(), viewport, plan)
  }
  assert.equal(cast()?.index, 5)
  const body = new T.Mesh(new T.BoxGeometry(), foreground(new T.MeshBasicMaterial()))
  body.userData.item = { type: 'node', index: 0 }
  body.position.z = -5
  layer.add(body)
  assert.equal(cast()?.index, 0)
})
