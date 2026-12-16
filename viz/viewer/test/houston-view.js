import assert from 'node:assert/strict'
import { resolve } from 'node:path'
import { recording } from '../server.js'
import { pulseHost } from './landing-view.js'

// Freeze only the comparison by submitting all five draws in one task.
// Read the entire CSS pixel from the displayed framebuffer before picking.
function layers([x, y]) {
  const { renderer, draw: compose, layer, pick } = window.picker
  const gl = renderer.getContext()
  const d = renderer.getPixelRatio()
  if (gl.drawingBufferWidth !== 1440 * d || gl.drawingBufferHeight !== 900 * d)
    throw Error('Unexpected drawing buffer size')
  const wires = layer.children.find(m => m.userData.edges)
  const markers = layer.children.find(
    m => m.isInstancedMesh && m.material.isShaderMaterial && m.userData.items,
  )
  function draw(showWires, showMarkers) {
    wires.visible = showWires
    markers.visible = showMarkers
    compose()
    const bytes = new Uint8Array(4 * d * d)
    gl.readPixels(x * d, gl.drawingBufferHeight - (y + 1) * d, d, d, gl.RGBA, gl.UNSIGNED_BYTE, bytes)
    const item = pick(x, y)
    return { rgb: [...bytes].filter((_, i) => i % 4 !== 3), pick: item ? item.type + '/' + item.index : null }
  }
  return {
    original: draw(true, true),
    noWires: draw(false, true),
    noMarkers: draw(true, false),
    neither: draw(false, false),
    restored: draw(true, true),
  }
}

// Capture only the controller of the real click, then wait for landing.
async function observe() {
  const { Flight } = await import('/flight.js')
  const travel = Flight.prototype.travel
  Flight.prototype.travel = function (...args) {
    window.trip = this
    return travel.apply(this, args)
  }
}

export async function houstonView(browser, base, out) {
  const errors = []
  const results = []
  const body = await pulseHost([0, 23, 0, 23])
  const origin = 'http://' + base
  for (const [name, dpr, pixel] of [
    ['Houston', 1, [726, 432]],
    ['R0', 1, [718, 432]],
    ['R0', 2, [720, 434]],
  ]) {
    const scalar = name === 'Houston'
    if (scalar && !recording) continue
    const page = await browser.newPage({ viewport: { width: 1440, height: 900 }, deviceScaleFactor: dpr })
    page.setDefaultTimeout(10000)
    page.on('pageerror', error => errors.push(error.message))
    try {
      await page.addInitScript(() => {
        window.onVizLayout = plan => (window.plan = plan)
        window.onVizPicker = context => (window.picker = context)
      })
      if (!scalar)
        await page.route(origin + '/pulse23.dvz', route =>
          route.fulfill({ body, contentType: 'application/octet-stream' }),
        )
      const query = scalar
        ? 'demo=abilene#camera=-101.9228,22.8305,-9.5686,-86.9575,49.1152,-8.1637'
        : 'source=/pulse23.dvz#camera=0,-31,100.2,0,-.721,100.2'
      await page.goto(origin + '/?' + query)
      await page.waitForSelector('#diagram[data-ready=true][data-settled=true]')
      assert.equal(await page.innerText('#round'), scalar ? '62' : '0')
      const draws = await page.evaluate(layers, pixel)
      await page.evaluate(observe)
      await page.mouse.move(...pixel)
      await page.locator('#tooltip').waitFor()
      const hover = await page.innerText('#tooltip')
      await page.screenshot({ path: resolve(out, 'marker-over-hidden-link-' + name + '-' + dpr + 'x.png') })
      await page.mouse.click(...pixel)
      await page.waitForFunction(() => window.trip && !window.trip.path)
      const selected = await page.innerText('#selection')
      const landed = await page.evaluate(() => {
        const target = window.trip.target
        return window.plan.devices.findIndex(
          d => d.bounds.getCenter(target.clone()).distanceTo(target) < 1e-8,
        )
      })
      const result = { name, dpr, pixel, draws, hover, selected, landed }
      console.log('marker_over_hidden_link', JSON.stringify(result))
      results.push(result)
    } finally {
      await page.close()
    }
  }
  assert.deepEqual(errors, [])
  for (const { name, dpr, draws, hover, selected, landed } of results) {
    const id = name === 'Houston' ? 19 : 2
    const { original, noWires, noMarkers, neither, restored } = draws
    assert.equal(original.rgb.length, 3 * dpr * dpr)
    assert.deepEqual(original.rgb, noWires.rgb)
    assert.deepEqual(restored, original)
    assert.equal(neither.pick, null)
    for (let i = 0; i < original.rgb.length; i += 3) {
      const contrast = original.rgb.slice(i, i + 3).map((v, j) => Math.abs(v - noMarkers.rgb[i + j]))
      assert.ok(Math.max(...contrast) >= 4)
    }
    assert.equal(noWires.pick, 'node/' + id)
    assert.notEqual(noMarkers.pick, noWires.pick)
    assert.equal(original.pick, noWires.pick)
    assert.deepEqual({ hover, selected, landed }, { hover: name, selected: name, landed: id })
  }
}
