import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import * as T from 'three'
import { buildAtlas } from '../earth-atlas.js'
import { geography } from '../earth-surface.js'
import { project } from '../layout.js'

function atlas(scale) {
  const path = new URL('../node_modules/world-atlas/countries-' + scale + 'm.json', import.meta.url)
  return buildAtlas(JSON.parse(readFileSync(path)), scale === 10)
}

function contains(tiles, lat, lon) {
  const p = new T.Vector3(...project(lat, lon)).multiplyScalar(2)
  const ray = new T.Ray(p, p.clone().normalize().negate())
  const a = new T.Vector3(),
    b = new T.Vector3(),
    c = new T.Vector3(),
    hit = new T.Vector3()
  for (const { land } of tiles) {
    const { xyz, indices } = land
    for (let i = 0; i < indices.length; i += 3) {
      a.fromArray(xyz, 3 * indices[i])
      b.fromArray(xyz, 3 * indices[i + 1])
      c.fromArray(xyz, 3 * indices[i + 2])
      if (ray.intersectTriangle(a, b, c, true, hit)) return true
    }
  }
  return false
}

test('Natural Earth triangulation preserves islands, interior water, the south pole and the date line', () => {
  const tiles = atlas(110)
  assert.equal(tiles.length, 1)
  const { land, coast, border } = tiles[0]
  assert.ok(land.indices.length > 30000 && land.xyz.length / 3 < 130000)
  assert.ok(coast.indices.length > 10000)
  assert.ok(border.indices.length > 2000)
  for (const { xyz, indices } of [land, coast, border]) {
    for (const i of indices) assert.ok(i * 3 < xyz.length)
    for (let i = 0; i < xyz.length; i += 3) {
      assert.ok(Math.abs(Math.hypot(xyz[i], xyz[i + 1], xyz[i + 2]) - 100) < 0.0001)
    }
  }
  for (const [lat, lon] of [
    [39.42, -99.6],
    [-24.5, 134.12],
    [-89.2, -147.8],
    [66.6, 179.77],
    [66.6, -179.77],
    [64.9, -18.3],
  ]) {
    assert.ok(contains(tiles, lat, lon), 'expected land at ' + [lat, lon])
  }
  for (const [lat, lon] of [
    [-8.8, -129.2],
    [42.1, 51.4],
    [0.1, -25.32],
    [13.1, 179.9],
  ]) {
    assert.ok(!contains(tiles, lat, lon), 'expected water at ' + [lat, lon])
  }
})

test('10m land and coastlines are partitioned into regional batches', () => {
  const tiles = atlas(10)
  assert.ok(tiles.length > 20 && tiles.length < 200)
  assert.ok(tiles.every(t => t.land.xyz.length < 300000))
  assert.ok(tiles.reduce((n, t) => n + t.coast.indices.length, 0) > 700000)
  assert.ok(contains(tiles, 21.3, -157.82)) // Oahu
  assert.ok(!contains(tiles, 21.3, -157.35))
  const eye = { value: new T.Vector3(...project(40, -90)).multiplyScalar(1.1) }
  const detail = geography(tiles, eye)
  detail.update(0, 0)
  assert.ok(!detail.group.visible)
  detail.update(0.5, 0.25)
  const regions = detail.group.children
  assert.ok(regions.some(r => r.visible) && regions.some(r => !r.visible))
  // Culling cannot clip peninsulas or long borders crossing a tile edge.
  const p = new T.Vector3()
  for (const region of regions) {
    for (const { geometry, material } of region.children) {
      if (material.isShaderMaterial) assert.equal(material.uniforms.alpha.value, 0.5)
      const pos = geometry.attributes.position
      for (let i = 0; i < pos.count; i++) {
        assert.ok(geometry.boundingSphere.containsPoint(p.fromBufferAttribute(pos, i)))
      }
    }
  }
})
