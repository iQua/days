import assert from 'node:assert/strict'
import { resolve } from 'node:path'
import { recording } from '../server.js'

// Observe actual rendered poses. Only the fixed-step witnesses replace the
// clock, never the picker, endpoints or route interpolator.
async function observe(fixed) {
  const { Flight } = await import('/flight.js')
  const { Tour } = await import('/tour.js')
  for (const controller of [Flight, Tour]) {
    const update = controller.prototype.update
    controller.prototype.update = function (dt) {
      const route = controller === Tour
      if (route ? !dt || !this.running || this.time >= this.intro : !this.path) return update.call(this, dt)
      const flight = route ? this.flight : this
      const steps = window.steps
      if (!steps.length) steps.push(flight.eye.clone())
      update.call(this, fixed ? 1 / 60 : dt)
      const done = route ? this.time >= this.intro - 1e-8 : !this.path
      window.onVizGpuEnd = () => {
        steps.push(flight.eye.clone())
        window.trip = flight
        window.done = done
        window.onVizGpuEnd = null
      }
    }
  }
}

// Test both faces of every triangle, including crossings entirely between
// samples. Transform the eye back to the uninstanced LOD0 model's coordinates.
async function crossings(link) {
  const T = await import('three')
  const edge = window.plan.edges.find(e => e.index === link)
  const device = window.plan.devices[edge.source]
  const inverse = device.matrix.clone().invert()
  const points = window.steps.map(eye => eye.clone().applyMatrix4(inverse))
  const material = new T.MeshBasicMaterial({ side: T.DoubleSide })
  const meshes = device.levels[0].meshes.map(m => new T.Mesh(m.geometry, material))
  const ray = new T.Raycaster()
  const inside = []
  let hits = 0
  for (const [i, p] of points.entries()) {
    if (device.localBox.containsPoint(p)) inside.push(i)
    if (!i) continue
    const prev = points[i - 1]
    ray.set(prev, p.clone().sub(prev).normalize())
    ray.far = p.distanceTo(prev)
    hits += ray.intersectObjects(meshes, false).length
  }
  return { router: device.hw, frames: points.length - 1, at15: points[15]?.toArray(), inside, hits }
}

async function centerSwitch() {
  const T = await import('three')
  const devices = window.plan.devices
  const layer = devices[0].levels[0].meshes[0].parent
  const meshes = layer.children.filter(m => m.userData.shared && m.count)
  for (const m of meshes) m.computeBoundingSphere()
  const ray = new T.Raycaster()
  ray.setFromCamera(new T.Vector2(), window.trip.camera)
  const hit = ray.intersectObjects(meshes, false)[0]
  if (!hit) return null
  const matrix = new T.Matrix4()
  hit.object.getMatrixAt(hit.instanceId, matrix)
  const origin = new T.Vector3().setFromMatrixPosition(matrix)
  return devices.find(d => d.point.distanceTo(origin) < 0.001)?.hw
}

export async function departureView(browser, base, out) {
  const page = await browser.newPage({ viewport: { width: 1440, height: 900 } })
  page.setDefaultTimeout(10000)
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  const open = async (query, fixed) => {
    await page.goto('http://' + base + '/?' + query)
    await page.waitForSelector('#diagram[data-settled=true][data-ready=true]')
    await page.evaluate(observe, fixed)
  }
  const move = async action => {
    await page.evaluate(() => {
      window.steps = []
      window.done = false
    })
    await action()
    await page.waitForFunction(() => window.done)
  }
  const search = async name => {
    await page.click('#menu')
    await page.fill('#query', name)
    await page.press('#query', 'Enter')
  }
  const select = async (menu, value) => {
    await page.click('#menu')
    await page.selectOption(menu, value)
    await page.click('#closeTools')
  }
  try {
    await page.addInitScript(() => {
      window.onVizLayout = plan => (window.plan = plan)
    })
    for (const id of [252, 1052]) {
      await open('source=/examples/overlay.bin', false)
      await move(() => select('#node', String(id)))
      await page.mouse.move(720, 450)
      await page.locator('#tooltip').waitFor()
      const hover = await page.innerText('#tooltip')
      const first = await page.evaluate(centerSwitch)
      await page.screenshot({ path: resolve(out, 'overlay-' + id + '.png') })
      await move(() => page.mouse.click(720, 450))
      const selected = await page.innerText('#selection')
      console.log('visible_switch_selection', { id, first, hover, selected })
      if (first !== id || hover !== 'Switch ' + id || selected !== hover)
        errors.push({ id, first, hover, selected })
    }

    if (recording) {
      for (const [name, link, pixel, fixed, next] of [
        ['Sunnyvale', 24, [600, 785], true, () => search('Seattle')],
        ['Sunnyvale', 24, [600, 785], false, () => search('Seattle')],
        ['Houston', 39, [612, 789], true, () => page.keyboard.press('r')],
        ['Los Angeles', 28, [698, 782], true, () => select('#route', { label: 'Flow 3 ←' })],
      ]) {
        await open('demo=abilene', fixed)
        assert.equal(await page.innerText('#round'), '62')
        await move(() => search(name))
        await move(() => page.mouse.click(...pixel))
        assert.match(await page.innerText('#selection'), new RegExp('^Link ' + link + ' .*' + name))
        await move(next)
        if (link === 24) assert.match(await page.innerText('#selection'), /Seattle/)
        if (link === 39) assert.ok(await page.evaluate(() => window.trip.eye.equals(window.trip.origin[0])))
        if (link === 28) assert.match(await page.innerText('#tourStatus'), /^Hop 1 /)
        const result = await page.evaluate(crossings, link)
        console.log('router_departure_clearance', { name, link, fixed, pixel, ...result })
        if (fixed) assert.equal(result.frames, link === 28 ? 240 : 90)
        else assert.ok(result.frames > 1)
        if (result.hits || result.inside.length) errors.push({ name, link, fixed, ...result })
      }
    }
    assert.deepEqual(errors, [])
  } finally {
    await page.close()
  }
}
