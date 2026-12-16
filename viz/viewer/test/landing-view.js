import assert from 'node:assert/strict'
import { readFile, writeFile } from 'node:fs/promises'
import { resolve } from 'node:path'
import { Decoder } from '../decoder.js'
import { encodePlacement } from './generate.js'

export async function pulseHost(longitudes = [0, 10, 20, 30]) {
  const pulse = await readFile(new URL('../../golden/pulse.bin', import.meta.url))
  const nodes = ['H0', 'H1', 'R0', 'R1'].map((name, i) => ({ name, lat: 0, lon: longitudes[i] }))
  const geo = encodePlacement({ system: 1, nodes })
  assert.equal(pulse.readUInt32LE(8), 648)
  const bytes = Buffer.concat([pulse.subarray(0, 648), geo, pulse.subarray(648)])
  bytes.writeUInt32LE(648 + geo.length, 8)
  assert.equal(bytes.readUInt32LE(8), 726)
  assert.equal(bytes.length, 2222)
  let end
  const decoder = new Decoder(r => (end = r))
  decoder.push(bytes)
  decoder.finish()
  assert.equal(end.digest, 0x623272bdb5dd355fn)
  return bytes
}

// Observe the normal flight and its final camera, without altering its path.
async function observe() {
  const { Flight } = await import('/flight.js')
  const travel = Flight.prototype.travel
  Flight.prototype.travel = function (...args) {
    window.trip = this
    return travel.apply(this, args)
  }
}

async function sightlines() {
  const T = await import('three')
  const { camera } = window.trip
  const devices = window.plan.devices
  const layer = devices[0].levels[0].meshes[0].parent
  // Use the complete rendered set of solid primitives, including all other
  // instances, the console housing and the backing plates behind each dial.
  const solids = []
  layer.traverseVisible(m => {
    if (!m.isMesh || m.isTroikaText || m.material.isShaderMaterial || !m.material.depthWrite) return
    // LOD batches were compacted during flight. Stale bounds can make
    // InstancedMesh.raycast skip the nearer device entirely.
    if (m.isInstancedMesh) m.computeBoundingSphere()
    solids.push(m)
  })
  const ray = new T.Raycaster()
  const matrix = new T.Matrix4()
  const first = ndc => {
    ray.setFromCamera(ndc, camera)
    return ray.intersectObjects(solids, false)[0]
  }
  if (!window.plan.sites) {
    const hit = first(new T.Vector2(0, 0))
    if (!hit?.object.userData.shared) return { first: hit?.object.geometry.type ?? 'empty' }
    hit.object.getMatrixAt(hit.instanceId, matrix)
    const origin = new T.Vector3().setFromMatrixPosition(matrix)
    const device = devices.find(d => d.point.distanceTo(origin) < 0.001)
    return { first: device?.hw }
  }
  const label = layer.getObjectByProperty('text', 'L0')
  const bars = label.parent.children.find(m => m.isInstancedMesh && !m.frustumCulled)
  const clear = (point, index) => {
    const ndc = point.clone().project(camera)
    if (Math.max(Math.abs(ndc.x), Math.abs(ndc.y), Math.abs(ndc.z)) > 1) return false
    const hit = first(ndc)
    if (index == null) return !hit || hit.distance > point.distanceTo(ray.ray.origin)
    return hit?.object === bars && hit.instanceId === index
  }
  let visible = 0
  for (let i = 0; i < bars.count; i++) {
    bars.getMatrixAt(i, matrix)
    const center = new T.Vector3().setFromMatrixPosition(matrix).applyMatrix4(bars.matrixWorld)
    if (clear(center, i)) visible++
  }
  const caption = label.visible && clear(label.getWorldPosition(new T.Vector3()))
  return { bars: bars.count, visible, caption }
}

export async function landingView(browser, base, out) {
  const page = await browser.newPage({ viewport: { width: 1440, height: 900 } })
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  page.setDefaultTimeout(8000)
  const open = async path => {
    await page.goto('http://' + base + '/?source=' + path)
    await page.waitForSelector('#diagram[data-settled=true][data-ready=true]')
    await page.evaluate(observe)
  }
  const landed = () => page.waitForFunction(() => window.trip && !window.trip.path)
  try {
    await page.addInitScript(() => {
      window.onVizLayout = plan => (window.plan = plan)
    })
    await open('/examples/torus.bin')
    await page.click('#menu')
    await page.selectOption('#node', '38')
    await page.click('#closeTools')
    await landed()
    await page.mouse.move(720, 450)
    await page.locator('#tooltip').waitFor()
    const hover = await page.innerText('#tooltip')
    const torus = await page.evaluate(sightlines)
    console.log('switch_landing Switch 38', { hover, ...torus })
    await page.screenshot({ path: resolve(out, 'torus-38.png') })
    assert.equal(await page.innerText('#selection'), 'Switch 38')

    const body = await pulseHost()
    await writeFile(resolve(out, 'pulse-host.dvz'), body)
    await page.route('http://' + base + '/pulse-host.dvz', route =>
      route.fulfill({ body, contentType: 'application/octet-stream' }),
    )
    await page.setViewportSize({ width: 1728, height: 1117 })
    await open('/pulse-host.dvz#camera=0,-3,101,0,-0.721,100.2')
    assert.equal(await page.innerText('#round'), '0')
    assert.equal(await page.textContent('#status'), 'Complete')
    await page.mouse.click(864, 558)
    await landed()
    const host = await page.evaluate(sightlines)
    const selected = await page.innerText('#selection')
    const telemetry = await page.innerText('#telemetry')
    console.log('host_meter_visibility pulse-host', body.length, 'B', selected, telemetry, host)
    await page.screenshot({ path: resolve(out, 'pulse-host.png') })
    assert.match(selected, /^Link 0 .*H0 → R0/)
    assert.match(telemetry, /^100% busy · 1,000 B waiting/)
    assert.deepEqual(errors, [])
    assert.deepEqual(
      { hover, ...torus, ...host },
      {
        hover: 'Switch 38',
        first: 38,
        bars: 12,
        visible: 12,
        caption: true,
      },
    )
  } finally {
    await page.close()
  }
}
