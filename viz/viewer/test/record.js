// Capture the actual WebGL canvas and DOM in Chrome's compositor, with a
// paced binary WebSocket. Screen capture is independent of the FPS trial.
import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdir, stat } from 'node:fs/promises'
import { resolve } from 'node:path'
import { setTimeout as wait } from 'node:timers/promises'
import { chromium } from 'playwright-core'
import { WebSocketServer } from 'ws'
import { serve } from '../server.js'
import { recordStream } from './generate.js'
import { panel } from './timing.js'

const out = resolve(process.argv[2] || 'screenshots')
await mkdir(out, { recursive: true })
async function capture(topology, video) {
  const clos = topology === 'clos'
  const viewport = video ? { width: 1920, height: 1200 } : panel
  const deviceScaleFactor = video ? 1 : 2
  const size = { width: viewport.width * deviceScaleFactor, height: viewport.height * deviceScaleFactor }
  const path = resolve(out, topology + '.webm')
  const browser = await chromium.launch({
    channel: 'chrome',
    args: [
      '--enable-gpu',
      '--window-size=' + viewport.width + ',' + viewport.height,
      '--force-device-scale-factor=' + deviceScaleFactor,
    ],
  })
  const server = await serve()
  const ws = new WebSocketServer({ server })
  let timer
  try {
    const page = await browser.newPage({ viewport, screen: viewport, deviceScaleFactor })
    const errors = []
    page.on('pageerror', e => {
      console.log(e)
      errors.push(e.message)
    })
    page.on('console', e => {
      if (e.type() === 'error') errors.push(e.text())
    })
    const records = recordStream({ topology, slice: clos, rounds: 6000, provisional: true })
    const host = '127.0.0.1:' + server.address().port
    const connected = once(ws, 'connection', { signal: AbortSignal.timeout(10000) })
    await page.goto('http://' + host + '/?source=ws://' + host)
    const [socket] = await connected
    await page.locator('#diagram canvas').waitFor()
    await page.keyboard.press('f')
    socket.send(records.next().value)
    timer = setInterval(() => {
      const { done, value } = records.next()
      if (done) clearInterval(timer)
      else socket.send(value)
    }, 20)
    await page.waitForFunction(
      () =>
        document.fullscreenElement &&
        document.querySelector('#diagram').dataset.ready === 'true' &&
        document.querySelector('#status').textContent === 'Tentative',
    )
    assert.deepEqual(
      await page.locator('#diagram canvas').evaluate(c => ({ width: c.width, height: c.height })),
      size,
    )
    await wait(2200)
    const read = () =>
      page.evaluate(() => ({
        round: document.querySelector('#round').textContent,
        pose: location.hash,
        view: document.querySelector('#tourStatus').textContent,
        status: document.querySelector('#status').textContent,
      }))
    if (video) {
      const start = await read()
      console.log('start', topology, start)
      await page.evaluate(() => {
        window.visits = []
        const el = document.getElementById('diagram')
        new MutationObserver(() => window.visits.push(el.dataset.visiting)).observe(el, {
          attributes: true,
          attributeFilter: ['data-visiting'],
        })
      })
      await page.screencast.start({ path, size, fps: 30 })
      await page.keyboard.press('t')
      await page.waitForSelector('#diagram[data-touring=true]')
      await page.waitForSelector('#diagram[data-touring=false]', { timeout: 89000 })
      await wait(700)
      const finish = await read()
      assert.equal(finish.status, 'Tentative')
      assert.notEqual(finish.round, start.round)
      if (!clos) {
        const visits = await page.evaluate(() => window.visits)
        console.log('Visited', visits)
        assert.equal(new Set(visits).size, 11)
      }
      clearInterval(timer)
      await page.screencast.stop()
      console.log('finish', finish, (await stat(path)).size, 'bytes')
    } else {
      const shot = async name => {
        console.log(name, await read())
        await page.screenshot({ path: resolve(out, name + '.png') })
      }
      if (topology === 'globe' || topology === 'globe2000') {
        await shot(topology + '-orbit')
        assert.deepEqual(errors, [])
        return
      }
      await shot(clos ? 'far' : 'globe')
      if (clos) {
        await page.keyboard.press('2')
        await wait(2450)
        await shot('mid')
        await page.keyboard.press('1')
        await wait(1900)
        await page.waitForFunction(() => document.querySelector('#telemetry').textContent.includes('95%'))
        await shot('close')
      } else {
        await page.keyboard.press('2')
        await wait(2550)
        await shot('region')
        await page.keyboard.press('1')
        await wait(2700)
        await shot('site')
      }
    }
    assert.equal((await read()).status, 'Tentative')
    assert.deepEqual(errors, [])
  } finally {
    clearInterval(timer)
    await browser.close()
    ws.close()
    server.close()
  }
}
for (const topology of process.argv[3] ? [process.argv[3]] : ['clos', 'abilene']) {
  if (!['clos', 'abilene'].includes(topology)) {
    await capture(topology, false)
    continue
  }
  if (!process.env.VIDEO_ONLY) await capture(topology, false)
  if (!process.env.SHOTS_ONLY) await capture(topology, true)
}
