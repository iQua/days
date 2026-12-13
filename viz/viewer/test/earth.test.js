import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import * as topojson from 'topojson-client'
import { earth } from '../earth.js'
import { project } from '../layout.js'

test('vector geography uses wrapped coastlines, land-only dots and the same projections as the network', async t => {
  globalThis.topojson = topojson
  t.after(() => {
    delete globalThis.topojson
  })
  t.mock.method(globalThis, 'fetch', path => {
    assert.equal(path, '/node_modules/world-atlas/land-110m.json')
    return new Response(readFileSync(new URL('..' + path, import.meta.url)))
  })
  for (const map of [false, true]) {
    const { group, dots, lines, dotColor } = await earth(map)
    assert.ok(group.isGroup)
    assert.ok(group.children.some(mesh => mesh.isInstancedMesh && mesh.count === dots.length))
    assert.equal(dotColor, '#487e9e')
    assert.ok(dots.length > 10000 && dots.length < 60000)
    assert.ok(lines.length > 100)
    for (const { points } of lines) {
      assert.ok(points.length >= 2)
      for (let i = 1; i < points.length; i++) {
        const [x, y, z] = points[i]
        if (map) assert.ok(Math.abs(x - points[i - 1][0]) <= 100)
        else assert.ok(Math.abs(Math.hypot(x, y, z) - 100) < 1e-7)
      }
    }
    const contains = (lat, lon) => {
      const [a, b, c] = project(lat, lon, map)
      return dots.some(([x, y, z]) => Math.hypot(a - x, b - y, c - z) < 1)
    }
    assert.ok(contains(40, -100) && contains(-25, 135) && contains(-88, 0))
    assert.ok(!contains(0, -25) && !contains(0, 160) && !contains(-50, -90))
  }
})
