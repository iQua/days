import assert from 'node:assert/strict'
import { resolve } from 'node:path'
import { recording } from '../server.js'
import { clos49, pulseGeo, pulseXYZ } from './free-fixtures.js'

// Record rendered positions from the floating origin. Snapshot the real
// platform instances now, before the globe retires its near-detail panels.
async function observe({ tour, fixed }) {
  const T = await import('three')
  const { layer } = window
  const platforms = []
  const inverse = layer.matrixWorld.clone().invert()
  layer.traverseVisible(m => {
    if (!m.isMesh || !m.frustumCulled || m.userData.shared || m.isTroikaText || m.material.isShaderMaterial)
      return
    const frame = inverse.clone().multiply(m.matrixWorld)
    const geometry = m.geometry
    if (!geometry.boundingBox) geometry.computeBoundingBox()
    for (let i = 0; i < (m.count ?? 1); i++) {
      const matrix = new T.Matrix4()
      if (m.isInstancedMesh) m.getMatrixAt(i, matrix)
      platforms.push({ geometry, matrix: matrix.premultiply(frame) })
    }
  })
  window.platforms = platforms
  const controller = tour ? (await import('/descent.js')).Descent : (await import('/flight.js')).Flight
  const update = controller.prototype.update
  const positions = (window.positions = [layer.position.clone().negate()])
  controller.prototype.update = function (dt) {
    if (window.done || !dt || !(tour ? this.running : this.path)) return update.call(this, dt)
    update.call(this, fixed ? 1 / 60 : dt)
    const home = (tour ? this.flight : this).origin[0]
    const done = tour ? this.time >= this.intro - 1e-8 : !this.path
    window.onVizGpuEnd = () => {
      const eye = layer.position.clone().negate()
      positions.push(eye)
      window.remaining = eye.distanceTo(home)
      window.done = done
      window.onVizGpuEnd = null
    }
  }
}

// Test finite segments against the actual triangles on both sides. Test the
// eye against local envelopes too, without filling the corners of a plinth.
async function crossings() {
  const T = await import('three')
  const { positions, platforms, devices, remaining } = window
  const sweep = new T.Box3().setFromPoints(positions)
  const spans = positions.map((p, i) => new T.Box3().setFromPoints([positions[i - 1] ?? p, p]))
  const material = new T.MeshBasicMaterial({ side: T.DoubleSide })
  const ray = new T.Raycaster()
  const inside = {},
    hits = {}
  function check(name, matrix, box, parts) {
    const bounds = box.clone().applyMatrix4(matrix)
    if (!bounds.intersectsBox(sweep)) return
    const inv = matrix.clone().invert()
    let meshes
    for (const [i, span] of spans.entries()) {
      if (!bounds.intersectsBox(span)) continue
      const p = positions[i].clone().applyMatrix4(inv)
      if (box.containsPoint(p) && (name !== 'CylinderGeometry' || Math.hypot(p.x, p.z) <= box.max.x))
        (inside[name] ??= []).push(i)
      if (!i) continue
      const prev = positions[i - 1].clone().applyMatrix4(inv)
      ray.set(prev, p.clone().sub(prev).normalize())
      ray.far = prev.distanceTo(p)
      meshes ??= parts.map(({ geometry }) => new T.Mesh(geometry, material))
      const n = ray.intersectObjects(meshes, false).length
      if (n) hits[name] = (hits[name] || 0) + n
    }
  }
  for (const d of devices) check(d.id + ' ' + d.hw, d.matrix, d.localBox, d.levels[0].meshes)
  for (const part of platforms) {
    const { geometry, matrix } = part
    check(geometry.type, matrix, geometry.boundingBox, [part])
  }
  return {
    start: positions[0].toArray(),
    frames: positions.length - 1,
    remaining,
    parts: platforms.length,
    inside,
    hits,
  }
}

// Read all four physical pixels of one CSS pixel after the draw and before
// the browser clears the buffer. Change only one submitted layer at a time.
async function coverage([x, y]) {
  const gl = document.querySelector('#diagram canvas').getContext('webgl2')
  if (gl.drawingBufferWidth !== 2880 || gl.drawingBufferHeight !== 1800) throw Error('Expected DPR 2')
  const wires = window.layer.children.find(m => m.userData.edges)
  const markers = window.layer.children.find(m => m.material?.uniforms?.fade && m.material.uniforms.radius)
  const sample = () =>
    new Promise(resolve => {
      window.onVizGpuEnd = () => {
        const pixels = new Uint8Array(16)
        gl.readPixels(x * 2, gl.drawingBufferHeight - 2 * y - 2, 2, 2, gl.RGBA, gl.UNSIGNED_BYTE, pixels)
        window.onVizGpuEnd = null
        resolve(new Uint32Array(pixels.buffer))
      }
    })
  const normal = await sample()
  const changed = pixels => normal.filter((value, i) => value !== pixels[i]).length
  wires.visible = false
  const noWires = changed(await sample())
  wires.visible = true
  markers.visible = false
  const noMarkers = changed(await sample())
  markers.visible = true
  return { noWires, noMarkers, restored: changed(await sample()) }
}

export async function freeView(browser, base, out) {
  const errors = []
  const open = async (query, bytes, deviceScaleFactor, fn) => {
    const page = await browser.newPage({ viewport: { width: 1440, height: 900 }, deviceScaleFactor })
    page.on('pageerror', e => errors.push(e.message))
    page.setDefaultTimeout(15000)
    try {
      await page.addInitScript(() => {
        window.onVizLayout = plan => {
          window.devices = plan.devices
          window.layer = plan.devices[0].levels[0].meshes[0].parent
        }
      })
      if (bytes)
        await page.route('http://' + base + '/free.dvz', route =>
          route.fulfill({ body: bytes, contentType: 'application/octet-stream' }),
        )
      await page.goto('http://' + base + '/?' + query)
      await page.waitForSelector('#diagram[data-settled=true][data-ready=true]')
      await fn(page)
    } finally {
      await page.close()
    }
  }
  for (const [name, query, bytes, pixel] of [
    ['GPU 2', 'source=/examples/dragonfly.bin', null, [956, 467]],
    ['H0', 'source=/free.dvz#camera=0,0,500,0,0,0', await pulseXYZ(), [717, 447]],
  ]) {
    await open(query, bytes, 2, async page => {
      const changed = await page.evaluate(coverage, pixel)
      await page.mouse.move(...pixel)
      await page.locator('#tooltip').waitFor()
      const hover = await page.innerText('#tooltip')
      await page.screenshot({ path: resolve(out, 'locator-' + name.replace(' ', '') + '.png') })
      await page.mouse.click(...pixel)
      const selected = await page.innerText('#selection')
      const result = { name, pixel, changed, hover, selected }
      console.log('marker_over_cable', result)
      if (
        changed.noWires ||
        changed.noMarkers !== 4 ||
        changed.restored ||
        hover !== name ||
        selected !== name
      )
        errors.push(result)
    })
  }
  for (const [name, query, bytes, bookmark, key] of [
    ['houston', 'demo=abilene', null, '-85.893,50.564,-8.666,-85.949,50.564,-8.069', 'r'],
    ['clos', 'source=/examples/clos.bin', null, '0,5,12,4,4,12&mode=Fly', 't'],
    ['clos49', 'source=/free.dvz', clos49(), '0,5,80,4,4,80&mode=Fly', 't'],
    ['pulse', 'source=/free.dvz', await pulseGeo(), '0.6,1.04,100.04,0,1.04,100.04', 'r'],
  ]) {
    if (name === 'houston' && !recording) continue
    for (const fixed of bytes ? [true] : [true, false]) {
      await open(query + '#camera=' + bookmark, bytes, 1, async page => {
        if (fixed) await page.screenshot({ path: resolve(out, 'bookmark-' + name + '.png') })
        await page.evaluate(observe, { tour: key === 't', fixed })
        await page.keyboard.press(key)
        await page.waitForFunction(() => window.done)
        const result = await page.evaluate(crossings)
        console.log('bookmark_clearance', { name, fixed, ...result })
        assert.deepEqual(result.start, bookmark.split(',').slice(0, 3).map(Number))
        // Natural timing can land just into the first tour leg.
        assert.ok(result.parts && result.remaining < (key === 't' && !fixed ? 1 : 1e-8))
        if (fixed) assert.equal(result.frames, key === 't' ? 240 : 90)
        if (Object.keys(result.hits).length || Object.keys(result.inside).length)
          errors.push({ name, fixed, ...result })
      })
    }
  }
  assert.deepEqual(errors, [])
}
