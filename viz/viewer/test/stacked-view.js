import assert from 'node:assert/strict'
import { resolve } from 'node:path'
import { stacked } from './free-fixtures.js'

// The flight controller is captured only to check the camera and final
// destination. All selections come from real pointer events.
async function observe() {
  const { Flight } = await import('/flight.js')
  const update = Flight.prototype.update
  Flight.prototype.update = function (dt) {
    window.trip = this
    if (this.path) window.moved = true
    update.call(this, dt)
  }
}

// Each batch here contains one visible instance. Hide only that instance's
// hardware, or one other layer, after the viewer updates visibility for the
// current frame. Restore it before the next frame or pointer event.
async function coverage() {
  const T = await import('three')
  const layer = window.plan.devices[0].levels[0].meshes[0].parent
  const shown = layer.children.filter(m => m.visible)
  const models = shown.filter(m => m.userData.shared && m.count)
  if (models.some(m => m.count !== 1)) throw Error('Expected isolated hardware instances')
  for (const m of models) m.computeBoundingSphere()
  const ray = new T.Raycaster()
  ray.setFromCamera(new T.Vector2(), window.trip.camera)
  const hit = ray.intersectObjects(models, false)[0]
  const first = hit.object.userData.items[hit.instanceId].index
  const groups = {
    H0: models.filter(m => m.userData.items[0].index === 0),
    R0: models.filter(m => m.userData.items[0].index === 2),
    markers: shown.filter(m => m.material?.uniforms?.fade && m.material.uniforms.radius),
    labels: shown.filter(m => typeof m.text === 'string'),
    wires: shown.filter(m => m.userData.edges),
    restored: [],
  }
  const gl = document.querySelector('#diagram canvas').getContext('webgl2')
  const dpr = devicePixelRatio
  if (gl.drawingBufferWidth !== 1440 * dpr || gl.drawingBufferHeight !== 900 * dpr)
    throw Error('Unexpected DPR')
  const size = 7 * dpr
  const sample = (hidden = []) =>
    new Promise(resolve => {
      window.onVizGpuBegin = () => {
        for (const m of hidden) m.visible = false
      }
      window.onVizGpuEnd = () => {
        const bytes = new Uint8Array(size * size * 4)
        gl.readPixels(717 * dpr, (900 - 454) * dpr, size, size, gl.RGBA, gl.UNSIGNED_BYTE, bytes)
        for (const m of hidden) m.visible = true
        window.onVizGpuBegin = window.onVizGpuEnd = null
        resolve(new Uint32Array(bytes.buffer))
      }
    })
  const normal = await sample()
  const changed = {}
  for (const [name, hidden] of Object.entries(groups)) {
    if (name !== 'restored' && !hidden.length) throw Error('Missing ' + name)
    const pixels = await sample(hidden)
    changed[name] = pixels.filter((pixel, i) => pixel !== normal[i]).length
  }
  return { first, changed }
}

// Separately check the alpha threshold with no solid in front, and
// coincident opaque faces inserted in reverse material order.
async function controls() {
  const T = await import('three')
  const { layer, camera, renderer, pick } = window.context
  const shown = layer.children.filter(m => m.visible)
  const markers = shown.find(m => m.userData.locators)
  for (const m of shown) m.visible = m === markers
  const faded = pick(720, 450)
  const fade = markers.material.uniforms.fade
  const normal = fade.value
  fade.value = 50
  const lit = pick(720, 450)
  fade.value = normal
  markers.visible = false
  const geometry = new T.PlaneGeometry(2, 2)
  const faces = [0xff0000, 0x0000ff].map((color, index) => {
    const m = new T.Mesh(geometry, new T.MeshBasicMaterial({ color, toneMapped: false }))
    m.position.copy(layer.position).negate().addScaledVector(camera.getWorldDirection(new T.Vector3()), 4)
    m.quaternion.copy(camera.quaternion)
    m.userData.item = { type: 'node', index }
    return m
  })
  layer.add(faces[1], faces[0])
  renderer.render(layer, camera)
  const gl = renderer.getContext(),
    sample = new Uint8Array(4)
  gl.readPixels(720 * devicePixelRatio, 450 * devicePixelRatio - 1, 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, sample)
  const coincident = pick(720, 450)
  // An additive blue light over solid blue changes no display channel.
  // Move the same light over red and it owns the new blue contribution.
  const light = faces[1].clone()
  light.material = new T.MeshBasicMaterial({
    color: 0x0000ff,
    toneMapped: false,
    transparent: true,
    depthWrite: false,
    blending: T.AdditiveBlending,
  })
  light.position.addScaledVector(camera.getWorldDirection(new T.Vector3()), -1)
  light.userData.item = { type: 'node', index: 2 }
  layer.add(light)
  const exposed = []
  for (const showBlue of [true, false]) {
    faces[1].visible = showBlue
    renderer.render(layer, camera)
    const pixel = new Uint8Array(4)
    gl.readPixels(720 * devicePixelRatio, 450 * devicePixelRatio - 1, 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, pixel)
    exposed.push([...pixel.slice(0, 3), pick(720, 450)?.index])
  }
  light.removeFromParent()
  light.material.dispose()
  for (const face of faces) {
    face.removeFromParent()
    face.material.dispose()
  }
  geometry.dispose()
  for (const m of shown) m.visible = true
  return {
    faded: faded ?? null,
    lit: lit?.index,
    rgb: Array.from(sample.slice(0, 3)),
    coincident: coincident?.index,
    exposed,
  }
}

export async function stackedView(browser, base, out) {
  const errors = []
  const results = []
  const body = await stacked()
  for (const [height, dpr] of [
    [69, 1],
    [68, 1],
    [69, 2],
    [68, 2],
  ]) {
    const page = await browser.newPage({ viewport: { width: 1440, height: 900 }, deviceScaleFactor: dpr })
    page.setDefaultTimeout(8000)
    page.on('pageerror', e => errors.push(e.message))
    try {
      await page.addInitScript(() => {
        window.onVizPicker = context => (window.context = context)
        window.onVizLayout = plan => (window.plan = plan)
      })
      const origin = 'http://' + base
      await page.route(origin + '/stacked.dvz', route =>
        route.fulfill({ body, contentType: 'application/octet-stream' }),
      )

      await page.goto(origin + '/?source=/stacked.dvz#camera=0,' + height + ',11,0,-1,0')
      await page.waitForSelector('#diagram[data-settled=true][data-ready=true]')
      assert.equal(await page.innerText('#round'), '0')
      await page.evaluate(observe)
      await page.waitForFunction(() => window.trip)
      assert.deepEqual(await page.evaluate(() => window.trip.eye.toArray()), [0, height, 11])
      const { first, changed } = await page.evaluate(coverage)
      const controlsResult = await page.evaluate(controls)
      console.log('GPU controls', controlsResult)
      assert.deepEqual(controlsResult, {
        faded: null,
        lit: 2,
        rgb: [0, 0, 255],
        coincident: 1,
        exposed: [
          [0, 0, 255, 1],
          [255, 0, 255, 2],
        ],
      })
      async function hoverAt(x, y) {
        await page.mouse.move(x, y)
        return page.evaluate(async () => {
          await new Promise(requestAnimationFrame)
          const tip = document.getElementById('tooltip')
          return tip.hidden ? 'none' : tip.textContent
        })
      }
      const counts = {}
      for (let y = 447; y <= 453; y++) {
        for (let x = 717; x <= 723; x++) {
          const title = await hoverAt(x, y)
          counts[title] = (counts[title] || 0) + 1
        }
      }
      const hover = await hoverAt(720, 450)
      await page.screenshot({ path: resolve(out, 'stacked-' + height + '-' + dpr + 'x.png') })
      await page.mouse.click(720, 450)
      await page.waitForFunction(() => window.moved && !window.trip.path)
      const selected = await page.innerText('#selection')
      const landed = await page.evaluate(() => {
        const target = window.trip.target
        return window.plan.devices.findIndex(
          d => d.bounds.getCenter(target.clone()).distanceTo(target) < 1e-8,
        )
      })
      const result = { height, dpr, first, changed, counts, hover, selected, landed }
      console.log('host_over_hidden_router', result)
      results.push(result)
    } finally {
      await page.close()
    }
  }
  assert.deepEqual(errors, [])
  for (const { dpr, changed, first, counts, hover, selected, landed } of results) {
    assert.deepEqual(changed, { H0: 49 * dpr * dpr, R0: 0, markers: 0, labels: 0, wires: 0, restored: 0 })
    assert.deepEqual(
      { first, counts, hover, selected, landed },
      { first: 0, counts: { H0: 49 }, hover: 'H0', selected: 'H0', landed: 0 },
    )
  }
}
