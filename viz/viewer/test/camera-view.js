import assert from 'node:assert/strict'
import { resolve } from 'node:path'
import { generate } from './generate.js'

async function observeTour() {
  const T = await import('three')
  const { Descent } = await import('/descent.js')
  const update = Descent.prototype.update
  Descent.prototype.update = function () {
    // Advance the real tour in fixed ticks. Leave a paint between batches
    // so the scene crosses the normal selection and signage thresholds.
    for (let i = 0; i < 60 && this.time < 20.46; i++) {
      update.call(this, Math.min(1 / 60, 20.46 - this.time))
    }
    if (this.time === 20.46 && !this.paused) {
      document.getElementById('tourPause').click()
      window.descent = this
    }
  }
  const after = T.Scene.prototype.onAfterRender
  T.Scene.prototype.onAfterRender = function (renderer, scene, camera, ...rest) {
    if (window.descent && !window.portView) {
      const label = this.getObjectByProperty('text', 'TX / L256')
      if (label) window.portView = { T, camera, layer: label.parent, label }
    }
    return after.call(this, renderer, scene, camera, ...rest)
  }
}

function measure() {
  const { T, layer, camera, label } = window.portView
  const { time, flight } = window.descent
  const boxes = layer.children.find(
    m =>
      m.isInstancedMesh && m.geometry?.type === 'BoxGeometry' && !m.material.toneMapped && !m.frustumCulled,
  )
  const matrix = new T.Matrix4()
  const color = new T.Color()
  const inside = p => {
    p.applyMatrix4(camera.matrixWorldInverse)
    if (p.z > -camera.near || p.z < -camera.far) return false
    p.applyMatrix4(camera.projectionMatrix)
    return Math.abs(p.x) <= 1 && Math.abs(p.y) <= 1
  }
  let blocks = 0,
    amber = 0,
    corners = 0
  for (let i = 0; i < boxes.count; i++) {
    boxes.getMatrixAt(i, matrix)
    const [x, , z] = matrix.elements.slice(12)
    // The TX caption and its bars share a column in the pod's local frame.
    if (Math.abs(x - label.position.x) > 0.01 || Math.abs(z - label.position.z) > 0.1) continue
    blocks++
    boxes.getColorAt(i, color)
    if (color.getHexString() === 'ffde7c') amber++
    // Include the floating-origin translation used for this actual draw.
    matrix.premultiply(boxes.matrixWorld)
    for (const x of [-0.5, 0.5])
      for (const y of [-0.5, 0.5])
        for (const z of [-0.5, 0.5]) if (inside(new T.Vector3(x, y, z).applyMatrix4(matrix))) corners++
  }
  const [left, bottom, right, top] = label.textRenderInfo.blockBounds
  const caption =
    label.visible &&
    [left, right].every(x =>
      [bottom, top].every(y => inside(new T.Vector3(x, y, 0).applyMatrix4(label.matrixWorld))),
    )
  return {
    time,
    eyeZ: flight.eye.z,
    targetZ: flight.target.z,
    labelZ: label.position.z,
    caption,
    blocks,
    amber,
    corners,
  }
}

export async function cameraView(browser, base, out) {
  const errors = []
  for (const spines of [29, 30]) {
    const page = await browser.newPage({ viewport: { width: 1440, height: 900 } })
    page.on('pageerror', e => errors.push(e.message))
    page.setDefaultTimeout(8000)
    try {
      await page.goto('http://' + base + '/?demo=single')
      await page.waitForSelector('#diagram[data-ready=true]')
      await page.evaluate(observeTour)
      const name = 'clos-' + spines
      const buffer = Buffer.concat(generate({ topology: 'clos', slice: true, rounds: 1, spines }))
      await page.click('#menu')
      await page.setInputFiles('#file', { name: name + '.dvz', mimeType: 'application/octet-stream', buffer })
      await page.waitForSelector('#diagram[data-layout=tiered][data-settled=true]')
      await page.click('#closeTools')
      await page.keyboard.press('t')
      await page.waitForFunction(() => !!window.portView?.label.textRenderInfo)
      await page.locator('#telemetry').filter({ hasText: '38,872 B waiting' }).waitFor()
      const selection = await page.innerText('#selection')
      const view = await page.evaluate(measure)
      console.log(name, selection, await page.innerText('#telemetry'), view)
      await page.screenshot({ path: resolve(out, name + '.png') })
      assert.match(selection, /^Link 256 .*2048 → .*2064/)
      assert.equal(view.time, 20.46)
      assert.equal(view.blocks, 20)
      assert.equal(view.amber, 8)
      if (!view.caption || view.corners !== 160) errors.push(name + ' TX / L256 outside camera view')
    } finally {
      await page.close()
    }
  }
  assert.deepEqual(errors, [])
}
