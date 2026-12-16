import assert from 'node:assert/strict'
import { resolve } from 'node:path'

export async function horizon(browser, base, out) {
  const page = await browser.newPage({ viewport: { width: 1728, height: 1117 } })
  await page.addInitScript(() => {
    window.onVizLayout = plan => (window.plan = plan)
  })
  const open = async name => {
    await page.goto('http://' + base + '/?source=/examples/' + name + '.bin')
    await page.locator('#diagram[data-layout="globe"][data-ready="true"]').waitFor()
  }
  try {
    await open('globe')
    await page.evaluate(async () => {
      const { Scene } = await import('three')
      const { positions, edges } = window.plan
      const edge = edges.find(e => e.index === 3742)
      const stats = (window.hop = { frames: 0, bothHidden: 0, missing: 0, stray: 0 })
      // Read the actual cable attribute and highlight mesh after each draw.
      const render = Scene.prototype.onAfterRender
      Scene.prototype.onAfterRender = function (...args) {
        render.apply(this, args)
        if (document.querySelector('#tourStatus').textContent !== 'Hop 4 / 6') return
        const layer = this.children.find(o => o.children.some(c => c.geometry?.attributes.state))
        if (!layer) return
        const eye = layer.position.clone().negate()
        const hidden = ([x, y, z]) => eye.x * x + eye.y * y + eye.z * z <= 10000
        const beyond = e => hidden(positions[e.source]) && hidden(positions[e.target])
        const state = layer.children.find(c => c.geometry?.attributes.state).geometry.attributes.state
        const tube = layer.children.flatMap(g => g.children).find(m => m.userData.edge === edge)
        stats.frames++
        if (beyond(edge)) stats.bothHidden++
        if (!edge.visible || state.getY(edge.offset) <= 0 || !tube?.visible) stats.missing++
        if (edges.some(e => e !== edge && e.visible && beyond(e))) stats.stray++
      }
    })
    await page.keyboard.press('3')
    for (let i = 0; i < 3; i++) await page.keyboard.press('n')
    await page.waitForFunction(() => window.hop.bothHidden > 0)
    await page.screenshot({ path: resolve(out, 'visible-route-hop.png') })
    await page.waitForFunction(() => document.querySelector('#tourStatus').textContent === 'Hop 5 / 6')
    const hop = await page.evaluate(() => window.hop)
    console.log('visible_route L3742', hop)

    await open('wan')
    await page.evaluate(async () => {
      const { Flight } = await import('/flight.js')
      const update = Flight.prototype.update
      const stats = (window.searchFlight = { frames: 0, minRadius: Infinity, maxRadPerSec: 0, blank: 0 })
      Flight.prototype.update = function (dt) {
        const before = this.eye.clone().sub(this.target)
        const moving = !!this.path
        update.call(this, dt)
        if (!moving) return
        const turn = before.angleTo(this.eye.clone().sub(this.target))
        if (dt > 0) stats.maxRadPerSec = Math.max(stats.maxRadPerSec, turn / dt)
        stats.frames++
        stats.minRadius = Math.min(stats.minRadius, this.eye.length())
        if (!this.path) stats.arrived = this.eye.length()
      }
      window.onVizGpuEnd = () => {
        if (stats.frames && !window.plan.edges.some(e => e.visible)) stats.blank++
      }
    })
    await page.locator('#menu').click()
    await page.locator('#query').fill('Nouméa')
    await page.locator('#query').press('Enter')
    await page.waitForFunction(() => window.searchFlight.arrived)
    const search = await page.evaluate(() => window.searchFlight)
    console.log('above_globe_search Nouméa', search)
    assert.match(await page.locator('#selection').innerText(), /Nouméa/)
    assert.ok(hop.frames > hop.bothHidden && hop.bothHidden > 0)
    assert.ok(search.frames > 1 && search.arrived < 102)
    assert.deepEqual(
      { missing: hop.missing, stray: hop.stray, exterior: search.minRadius >= 100, blank: search.blank },
      { missing: 0, stray: 0, exterior: true, blank: 0 },
    )
    assert.ok(search.maxRadPerSec < 6, 'arrival should not whip the camera around')
  } finally {
    await page.close()
  }
}

// A nearly vertical sightline can hide a roll discontinuity. Measure the
// actual orientation submitted to WebGL, including the last landing frame.
export async function searchRoll(browser, base) {
  const page = await browser.newPage({ viewport: { width: 1728, height: 1117 } })
  try {
    await page.goto('http://' + base + '/?source=/examples/wan.bin')
    await page.locator('#diagram[data-settled=true]').waitFor()
    await page.evaluate(async () => {
      const { Flight } = await import('/flight.js')
      const { Scene } = await import('three')
      const update = Flight.prototype.update
      const render = Scene.prototype.onAfterRender
      let previous, moving
      Flight.prototype.update = function (dt) {
        moving = !!this.path
        update.call(this, moving ? 1 / 60 : dt)
      }
      Scene.prototype.onAfterRender = function (renderer, scene, camera, ...rest) {
        render.call(this, renderer, scene, camera, ...rest)
        if (moving && previous) {
          window.turns.push((previous.angleTo(camera.quaternion) * 180) / Math.PI)
        }
        previous = camera.quaternion.clone()
      }
    })
    const peaks = []
    for (const city of ['Sydney', 'Cairo']) {
      await page.evaluate(() => {
        window.turns = []
      })
      await page.locator('#menu').click()
      await page.locator('#query').fill(city)
      await page.locator('#query').press('Enter')
      await page.waitForFunction(() => window.turns.length >= 90, null, { timeout: 8000 })
      assert.equal(await page.locator('#selection').innerText(), city)
      const turns = await page.evaluate(() => window.turns)
      const max = Math.max(...turns)
      console.log('camera_orientation', city, { frames: turns.length, maxDegrees: max, frame: turns.indexOf(max) + 1 })
      peaks.push(max)
    }
    assert.ok(
      peaks.every(n => n < 5),
      'camera rotation per frame in degrees ' + peaks,
    )
  } finally {
    await page.close()
  }
}
