import assert from 'node:assert/strict'
import { chromium } from 'playwright-core'
import { serve } from '../server.js'
import { panel } from './timing.js'

const server = await serve()
const browser = await chromium.launch({ channel: 'chrome', headless: false })
try {
  const page = await browser.newPage({ viewport: panel, deviceScaleFactor: 2 })
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  page.on('console', e => {
    if (e.type() === 'error') errors.push(e.text())
  })
  for (const name of ['clos', 'overlay', 'globe2000']) {
    await page.goto('http://127.0.0.1:' + server.address().port + '/?source=/examples/' + name + '.bin')
    await page.waitForSelector('#diagram[data-ready=true][data-settled=true]')
    const results = await page.evaluate(async () => {
      const canvas = document.querySelector('#diagram canvas')
      const gl = canvas.getContext('webgl2')
      const read = gl.readPixels.bind(gl)
      let elapsed = []
      let reads = 0,
        area = 0,
        draws = 0
      gl.readPixels = (x, y, w, h, ...args) => {
        area = Math.max(area, w * h)
        reads++
        const start = performance.now()
        const result = read(x, y, w, h, ...args)
        elapsed.push(performance.now() - start)
        return result
      }
      window.onVizGpuEnd = () => draws++
      const frame = () => new Promise(r => requestAnimationFrame(r))
      async function run(count, move) {
        const dt = []
        let prev = await frame()
        const start = prev
        elapsed = []
        area = reads = draws = 0
        for (let i = 0; i < count; i++) {
          if (move)
            canvas.dispatchEvent(
              new PointerEvent('pointermove', {
                pointerType: 'mouse',
                clientX: canvas.clientWidth * (0.5 + 0.28 * Math.sin(i * 0.063)),
                clientY: canvas.clientHeight * (0.5 + 0.21 * Math.cos(i * 0.13)),
              }),
            )
          const now = await frame()
          dt.push(now - prev)
          prev = now
        }
        dt.sort((a, b) => a - b)
        elapsed.sort((a, b) => a - b)
        return {
          readP95: elapsed[Math.floor(0.95 * elapsed.length)],
          fps: (1000 * draws) / (prev - start),
          p95: dt[Math.floor(0.95 * count)],
          draws,
          reads,
          area,
        }
      }
      await run(30, true)
      const idle = await run(120, false)
      return { idle, hover: await run(240, true) }
    })
    console.log(name, JSON.stringify(results))
    assert.deepEqual(errors, [])
    assert.ok(results.hover.fps >= 60)
    assert.equal(results.idle.reads, 0)
    assert.equal(results.hover.reads, 240)
    assert.equal(results.hover.area, 1)
  }
} finally {
  await browser.close()
  server.close()
}
