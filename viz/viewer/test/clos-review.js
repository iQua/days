import assert from 'node:assert/strict'
import { once } from 'node:events'
import { resolve } from 'node:path'
import { generate } from './generate.js'

const viewport = { width: 1440, height: 900 }
const round = (page, n) =>
  page.waitForFunction(n => document.getElementById('round').textContent === String(n), n)

// Read the meshes actually submitted by the viewer. No duplicate implementation
// of the signal, grouping or link selection rules in the browser test.
async function meters(page) {
  return page.evaluate(() => {
    const { layer, T } = window.probe
    const mesh = type =>
      layer.children.find(
        m =>
          m.geometry?.type === type &&
          !m.material.toneMapped &&
          m.isInstancedMesh &&
          m.frustumCulled === false,
      )
    function instances(type) {
      const m = mesh(type)
      return Array.from({ length: m.count }, (_, i) => {
        const matrix = new T.Matrix4(),
          color = new T.Color()
        m.getMatrixAt(i, matrix)
        m.getColorAt(i, color)
        const [x, y, z] = matrix.elements.slice(12)
        return {
          x,
          y,
          z,
          link: m.userData.items[i].index,
          color: color.getHexString(),
          height: matrix.elements[5],
        }
      })
    }
    const bars = instances('BoxGeometry')
    const labels = layer.children.filter(
      m => typeof m.text === 'string' && /^(TX|RX)/.test(m.text) && m.position.x < 0,
    )
    const displays = labels.map(m => {
      const { x, z } = m.position
      const blocks = bars.filter(b => Math.abs(b.x - x) < 0.09 && Math.abs(b.z - z) < 0.1)
      const [px, py] = new T.Vector3(x, blocks[10].y, z)
        .add(layer.position)
        .project(window.probe.camera)
        .toArray()
      return {
        text: m.text.replace(/\s/g, ''),
        x,
        pixels: [((px + 1) * innerWidth) / 2, ((1 - py) * innerHeight) / 2],
        bars: blocks.length,
        lit: blocks.filter(b => b.color === '38ffd5' || b.color === 'ffde7c').length,
      }
    })
    return {
      events: instances('OctahedronGeometry'),
      bars,
      displays,
      eventMesh: mesh('OctahedronGeometry').id,
    }
  })
}

export async function closPorts(browser, base, out, grouped) {
  const page = await browser.newPage({ viewport })
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  try {
    await page.goto('http://' + base + '/?demo=single')
    await page.waitForSelector('#diagram[data-ready=true]')
    await page.evaluate(async () => {
      const T = await import('three')
      const rendered = T.Scene.prototype.onAfterRender
      T.Scene.prototype.onAfterRender = function (renderer, scene, camera, ...rest) {
        const layer = this.children.find(o => o.children.some(m => m.geometry?.type === 'OctahedronGeometry'))
        if (layer) window.probe = { T, layer, camera }
        return rendered.call(this, renderer, scene, camera, ...rest)
      }
    })
    const buffer = Buffer.concat(generate({ gpus: 8, rounds: 66 }))
    await page.click('#menu')
    await page.setInputFiles('#file', { name: 'clos8.dvz', mimeType: 'application/octet-stream', buffer })
    await page.waitForFunction(() => document.getElementById('head').textContent === '65')
    const n = grouped ? 32 : 65
    await page.fill('#seek', String(n))
    await round(page, n)
    if (grouped) {
      const before = await meters(page)
      await page.click('#tableToggle')
      await page.selectOption('#detail', 'groups')
      await page.waitForFunction(() =>
        document.querySelector('#rows tr:nth-child(3) th')?.textContent.startsWith('G8'),
      )
      const after = await meters(page)
      console.log('Tier grouping at 32, before and after', before.events, after.events)
      assert.equal(before.events.filter(e => e.color === 'cc88ff' && e.link === 21).length, 1)
      assert.equal(before.events.filter(e => e.color === '94ff85' && e.link === 12).length, 1)
      assert.deepEqual(after.events, before.events)
      assert.deepEqual(after.bars, before.bars)
      assert.equal(
        after.eventMesh,
        before.eventMesh,
        'inspector-only grouping must leave the physical scene in place',
      )
      await page.click('#rows tr:nth-child(3)')
      await page.getByText(/Link IDs 8, 9, 20, 21/).waitFor()
      await page.screenshot({ path: resolve(out, 'clos-tier.png') })
      // L8 and L21 are both in G8. The direct readout must not use
      // L21's ECN or wait when the user dives to the L8 meter.
      await page.click('#closeTools')
      await page.keyboard.press('1')
      await page
        .locator('#telemetry')
        .filter({ hasText: '16% busy  ·  0 B waiting  ·  0 ECN' })
        .waitFor({ timeout: 1500 })
      await page.click('#menu')
      await page.selectOption('#detail', 'links')
      await page.click('#closeTools')
      await page.keyboard.press('1')
      await page
        .locator('#telemetry')
        .filter({ hasText: '16% busy  ·  0 B waiting  ·  0 ECN' })
        .waitFor({ timeout: 1500 })
    } else {
      await page.click('#closeTools')
      await page.keyboard.press('1')
      await page.waitForTimeout(1850)
      await page.screenshot({ path: resolve(out, 'clos-ports.png') })
      const { displays } = await meters(page)
      console.log('Link dials at 65', displays)
      assert.match(await page.textContent('#selection'), /^Link 8 /)
      assert.match(await page.textContent('#telemetry'), / 0 B waiting/)
      assert.deepEqual(displays.map(d => d.text).sort(), ['RX/L10', 'RX/L11', 'TX/L8', 'TX/L9'])
      assert.ok(displays.every(d => d.bars === 20))
      const lit = id => displays.find(d => d.text.endsWith('/L' + id)).lit
      assert.equal(lit(8), 0)
      assert.ok(lit(9) > 0)
      assert.equal(lit(10), 14)
      assert.equal(lit(11), 8)
      for (const d of displays) {
        await page.mouse.move(...d.pixels)
        const id = d.text.split('/L')[1]
        await page.waitForFunction(
          id => document.getElementById('tooltip').textContent.startsWith('Link ' + id + ' '),
          id,
          { timeout: 1200 },
        )
      }
      const nine = displays.find(d => d.text === 'TX/L9')
      await page.mouse.click(...nine.pixels)
      await page.waitForFunction(() => document.getElementById('selection').textContent.startsWith('Link 9 '))
      await page.locator('#telemetry').filter({ hasText: '12,000 B waiting' }).waitFor({ timeout: 1500 })
      await page.screenshot({ path: resolve(out, 'clos-L9.png') })
    }
    assert.deepEqual(errors, [])
  } finally {
    await page.close()
  }
}

export async function peakHover(browser, base, ws, out, live) {
  const page = await browser.newPage({ viewport })
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  let socket
  try {
    await page.addInitScript(() => {
      window.onVizPicker = info => (window.rig = info)
      window.paints = 0
      window.onVizGpuEnd = () => window.paints++
    })
    const records = generate({ topology: 'clos', slice: true, rounds: 20, provisional: true })
    const connection = live && once(ws, 'connection', { signal: AbortSignal.timeout(5000) })
    await page.goto('http://' + base + (live ? '/?demo=clos' : '/?source=/examples/clos.bin'))
    if (live) {
      ;[socket] = await connection
      socket.send(Buffer.concat(records.slice(0, 11)))
    }
    await round(page, live ? 9 : 0)
    await page.waitForSelector('#diagram[data-settled=true]')
    const pixel = await page.evaluate(async () => {
      const { Vector3 } = await import('three')
      const { camera, layer, plan } = window.rig
      const { points } = plan.edges.find(e => e.peak)
      const p = new Vector3(...points[0]).lerp(new Vector3(...points[1]), 0.5)
      p.y += 0.19
      p.add(layer.position).project(camera)
      return [((p.x + 1) * innerWidth) / 2, ((1 - p.y) * innerHeight) / 2]
    })
    await page.mouse.move(...pixel)
    await page.waitForTimeout(160)
    const start = await page.evaluate(() => window.paints)
    if (live) {
      for (const record of records.slice(11, 20)) {
        socket.send(record)
        await page.waitForTimeout(20)
      }
      await round(page, 18)
    }
    await page.waitForTimeout(160)
    const end = await page.evaluate(() => window.paints)
    const tip = await page.textContent('#tooltip')
    console.log(live ? 'Live' : 'File', 'peak hover', pixel, { start, end, tip, error: errors[0] })
    assert.deepEqual(errors.slice(0, 1), [])
    assert.ok(end > start + 1)
    assert.match(tip, /Peak.*128 links.*%.*B/)
    if (live) {
      await page.screenshot({ path: resolve(out, 'clos-peak.png') })
      await page.keyboard.press('1')
      await page.waitForTimeout(200)
      assert.ok(await page.isHidden('#tooltip'), 'stale group tooltip during camera flight')
    }
    await page.mouse.move(5, 5)
    await page.keyboard.press('v')
    await page.waitForFunction(() => document.getElementById('pilot').textContent === 'Fly')
    await page.waitForFunction(end => window.paints > end + 2, end, { timeout: 1500 })
    if (!live) {
      await page.click('#menu')
      await page.click('#tableToggle')
      await page.locator('#rows tr').first().waitFor()
      const glyphs = await page.locator('#rows tr').evaluateAll(rows =>
        rows.map(tr => {
          const actual = [...tr.querySelectorAll('th .aggregate i')].map(el => el.classList.contains('lit'))
          const expected = [...tr.cells].slice(2).map(td => !['0', '—'].includes(td.textContent))
          return { actual, expected }
        }),
      )
      assert.equal(glyphs.length, 64)
      for (const { actual, expected } of glyphs) assert.deepEqual(actual, expected)
      await page.screenshot({ path: resolve(out, 'clos-aggregate.png') })
    }
    assert.deepEqual(errors, [])
  } finally {
    socket?.terminate()
    await page.close()
  }
}

// A broken overlay must remain observable without interrupting WebGL, even
// if it throws on every animation frame of a paused recording.
export async function overlayFault(browser, base) {
  const page = await browser.newPage({ viewport })
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  try {
    await page.addInitScript(() => {
      window.paints = 0
      window.onVizGpuEnd = () => window.paints++
    })
    await page.goto('http://' + base + '/?source=/examples/clos.bin')
    await page.waitForSelector('#diagram[data-settled=true]')
    const start = await page.evaluate(() => {
      Object.defineProperty(document.getElementById('tooltip'), 'hidden', {
        set() {
          throw Error('test overlay failure')
        },
      })
      return window.paints
    })
    await page.waitForTimeout(360)
    const end = await page.evaluate(() => window.paints)
    console.log('Draws with a faulty overlay', end - start)
    assert.ok(errors.length && errors.every(msg => msg === 'test overlay failure'))
    assert.ok(end >= start + 3)
  } finally {
    await page.close()
  }
}
