// Exercise the file picker and the real recorder's committed replay socket.
import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { createHash } from 'node:crypto'
import { once } from 'node:events'
import { mkdir, readFile, stat } from 'node:fs/promises'
import { resolve } from 'node:path'
import { createInterface } from 'node:readline'
import { setTimeout as wait } from 'node:timers/promises'
import { chromium } from 'playwright-core'
import { Decoder } from '../decoder.js'
import { serve } from '../server.js'
import { panel } from './timing.js'

const [out, file, binary] = process.argv.slice(2)
if (!out || !file || !binary) throw Error('Usage: node test/real.js OUTPUT_DIR ABILENE.dvz DAYS_VIZ')

// Pin the supplied Scalar recording, including its run ID. The WebSocket
// must reproduce all of these bytes, including headers, in stream order.
const sha = 'f1af817573a39c801cbcc27ac71d3b64b9ced58f827097095689712a2d4d51a5'
const bytes = await readFile(file)
assert.equal(createHash('sha256').update(bytes).digest('hex'), sha)
const rounds = []
const decoder = new Decoder(r => rounds.push(r))
decoder.push(bytes)
decoder.finish()
const dict = rounds.shift()
const end = rounds.pop()
assert.equal(dict.backend, 1)
assert.equal(dict.flags, 0)
assert.equal(rounds.length, 421)
assert.equal(end.rounds, 421n)
assert.equal(end.result_fnv, 0xcebdabe93ce318d4n)
console.log('Abilene Scalar', sha, bytes.length, 'B', dict.run_id, end)

const size = { width: 2 * panel.width, height: 2 * panel.height }
const errors = []
const text = (page, id) => page.locator('#' + id).textContent()
const fmt = x => x.toLocaleString('en-US')

async function ready(page, address) {
  page.on('pageerror', error => errors.push(error.message))
  page.on('console', msg => {
    if (msg.type() === 'error') errors.push(msg.text())
  })
  await page.goto(origin + (address ? '?source=' + encodeURIComponent(address) : '?demo=single'))
  await page.locator('#diagram canvas').waitFor()
  await page.keyboard.press('f')
  if (!address) await page.locator('#file').setInputFiles(file)
  await page.waitForSelector('#diagram[data-layout=globe][data-ready=true]')
  await page.waitForFunction(() => !!document.fullscreenElement)
  assert.deepEqual(
    await page.locator('#diagram canvas').evaluate(c => ({ width: c.width, height: c.height })),
    size,
  )
  assert.match(await text(page, 'sourceName'), /Scalar/i)
  assert.equal(await page.locator('#siteList option').count(), 11)
}

async function checkRound(page, number) {
  await page.waitForFunction(n => document.getElementById('round').textContent === String(n), number)
  const r = rounds[number]
  for (const id of ['f', 'h', 'events', 'messages']) assert.equal(await text(page, id), fmt(r[id]))
  assert.equal(await text(page, 'lookahead'), fmt(dict.lookahead) + ' ns')
}

async function endpoint(page, state) {
  await page.waitForFunction(s => document.getElementById('status').textContent === s, state)
  const fields = ['image', 'result', 'digest', 'total', 'head']
  const values = await Promise.all(fields.map(id => text(page, id)))
  assert.deepEqual(values, [
    '0x' + dict.image_fnv.toString(16),
    '0x' + end.result_fnv.toString(16),
    '0x' + end.digest.toString(16),
    fmt(end.events_total) + ' events · ' + fmt(end.messages_total) + ' messages',
    '420',
  ])
  console.log(state, ...values)
}

async function shot(page, name) {
  await page.mouse.move(2, 2)
  const data = await page.screenshot({ path: resolve(out, 'real-' + name + '.png') })
  assert.equal(data.readUInt32BE(16), size.width)
  assert.equal(data.readUInt32BE(20), size.height)
  console.log(
    name,
    await text(page, 'mode'),
    await text(page, 'round'),
    await text(page, 'selection'),
    await text(page, 'telemetry'),
  )
}

async function recording(page) {
  await ready(page)
  assert.equal(await text(page, 'mode'), 'Recorded replay')
  await endpoint(page, 'Complete')
  async function seek(number) {
    await page.locator('#menu').click()
    await page.locator('#seek').fill(String(number))
    await checkRound(page, number)
  }

  // Thirty of the fifty directions are busy in round 62.
  await seek(62)
  await page.locator('#closeTools').click()
  await page.keyboard.press('2')
  await wait(2550)
  await shot(page, 'region')

  // Flow 28 traverses Denver to Kansas City on L33, the busiest WAN
  // direction in round 96. The observation covers all traffic on L33.
  await seek(96)
  await page.locator('#route').selectOption('route:28')
  await page.locator('#closeTools').click()
  await page.locator('#skip').click()
  await page.locator('#skip').click()
  await page.waitForFunction(() => document.getElementById('tourStatus').textContent === 'Hop 3 / 7')
  await wait(2000)
  await page.locator('#tourPause').click()
  assert.match(await text(page, 'selection'), /Denver → Kansas City/)
  await shot(page, 'route')
  await page.locator('#stopTour').click()

  // Chicago's router-to-host egress is fully occupied with 14,400 B waiting.
  await seek(149)
  await page.locator('#query').fill('Chicago')
  await page.locator('#query').press('Enter')
  await wait(2200)
  assert.equal(await text(page, 'selection'), 'Chicago')
  assert.match(await text(page, 'telemetry'), /14,400 B queued/)
  await shot(page, 'site')
  await seek(420)
}

async function socketReplay(page, address) {
  const hash = createHash('sha256')
  page.on('websocket', socket => {
    if (socket.url() === address) socket.on('framereceived', ({ payload }) => hash.update(payload))
  })
  await ready(page, address)
  assert.equal(await text(page, 'mode'), 'Buffered')
  await page.evaluate(() => {
    const diagram = document.getElementById('diagram')
    window.visits = []
    new MutationObserver(() => window.visits.push(Number(diagram.dataset.visiting))).observe(diagram, {
      attributes: true,
      attributeFilter: ['data-visiting'],
    })
  })
  const path = resolve(out, 'real-abilene.webm')
  await page.screencast.start({ path, size: { width: 1920, height: 1242 }, fps: 30 })
  await page.keyboard.press('t')
  await page.waitForSelector('#diagram[data-touring=true]')
  await page.waitForFunction(() => window.visits.length >= 2)
  await shot(page, 'ws')
  await page.waitForSelector('#diagram[data-touring=false]', { timeout: 85000 })
  await endpoint(page, 'Confirmed')
  await checkRound(page, 420)
  await wait(600)
  await page.screencast.stop()
  assert.equal(hash.digest('hex'), sha)
  const visits = await page.evaluate(() => window.visits)
  const routers = dict.hardware.flatMap((h, i) => (h.kind ? [i] : []))
  assert.deepEqual(new Set(visits), new Set(routers))
  console.log(
    'Visited',
    visits.map(i => dict.placement.nodes[i].name),
    (await stat(path)).size,
    'video bytes',
  )
}

async function replay(page) {
  // Let the OS allocate an unused port, then read the exact bound address.
  const child = spawn(resolve(binary), ['serve', '--port', '0', '--pace', '6', resolve(file)], {
    stdio: ['ignore', 'ignore', 'pipe'],
  })
  try {
    await once(child, 'spawn')
    const lines = createInterface({ input: child.stderr })
    const [line] = await once(lines, 'line', { signal: AbortSignal.timeout(10000) })
    assert.match(line, /^Serving ws:\/\/127\.0\.0\.1:\d+$/)
    await socketReplay(page, new URL(line.slice('Serving '.length)).href)
  } finally {
    if (child.pid && child.exitCode == null && child.signalCode == null) {
      const exited = once(child, 'exit')
      process.kill(child.pid, 'SIGTERM')
      await exited
    }
  }
}

await mkdir(out, { recursive: true })
const browser = await chromium.launch({
  channel: 'chrome',
  args: [
    '--enable-gpu',
    '--window-size=' + panel.width + ',' + panel.height,
    '--force-device-scale-factor=2',
  ],
})
const server = await serve()
const origin = 'http://127.0.0.1:' + server.address().port
const page = () => browser.newPage({ viewport: panel, screen: panel, deviceScaleFactor: 2 })
try {
  const filePage = await page()
  await recording(filePage)
  await filePage.close()
  if (!process.env.SHOTS_ONLY) await replay(await page())
  assert.deepEqual(errors, [])
} finally {
  await browser.close()
  server.close()
}
