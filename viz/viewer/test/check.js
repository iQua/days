import assert from 'node:assert/strict'
import { mkdir, readFile } from 'node:fs/promises'
import { resolve } from 'node:path'
import { chromium } from 'playwright-core'
import { WebSocketServer } from 'ws'
import { landingView } from './landing-view.js'
import { departureView } from './departure-view.js'
import { freeView } from './free-view.js'
import { houstonView } from './houston-view.js'
import { randomView } from './random-view.js'
import { pixelView } from './pixel-view.js'
import { stackedView } from './stacked-view.js'
import { cameraView } from './camera-view.js'
import { gallery } from './gallery.js'
import { closPorts, peakHover, overlayFault } from './clos-review.js'
import { reviewHud } from './review-hud.js'
import { horizon, searchRoll } from './horizon.js'
import { aggregateView } from './aggregate-view.js'
import { serve } from '../server.js'
import { generate, encodePlacement } from './generate.js'
import { windowStream, wide } from './window-fixture.js'

const out = resolve(process.argv[2] || 'screenshots')
await mkdir(out, { recursive: true })
const server = await serve()
const base = '127.0.0.1:' + server.address().port
const ws = new WebSocketServer({ server })
const browser = await chromium.launch({ channel: 'chrome', args: ['--enable-gpu'] })
try {
  const page = await browser.newPage({ viewport: { width: 1440, height: 900 }, deviceScaleFactor: 1.5 })
  const errors = []
  const external = []
  await page.route(/^https?:\/\//, route => {
    const url = new URL(route.request().url())
    if (url.host === base) return route.continue()
    external.push(url.href)
    return route.abort()
  })
  page.on('pageerror', e => {
    console.error(e)
    errors.push(e.message)
  })
  page.on('console', msg => {
    if (msg.type() === 'error') errors.push(msg.text())
  })
  page.setDefaultTimeout(5000)
  const el = id => page.locator('#' + id)
  const shot = name => page.screenshot({ path: resolve(out, name + '.png'), fullPage: true })
  async function wait(id, value) {
    await page.waitForFunction(
      ([id, value]) => document.getElementById(id)?.textContent === value,
      [id, String(value)],
    )
  }
  const value = async id => (await el(id).textContent()).replaceAll(',', '')
  await page.goto('http://' + base + '/?demo=single')
  assert.deepEqual(errors, [])
  const canvas = page.locator('#diagram canvas')
  await canvas.waitFor()
  assert.deepEqual(await canvas.boundingBox(), { x: 0, y: 0, width: 1440, height: 900 })
  await page.keyboard.press('f')
  await page.waitForFunction(() => !!document.fullscreenElement)
  await page.keyboard.press('h')
  assert.equal(await el('play').isVisible(), false)
  assert.equal(await canvas.isVisible(), true)
  await page.keyboard.press('h')
  await page.keyboard.press('f')
  await page.waitForFunction(() => !document.fullscreenElement)
  await page.keyboard.press('?')
  await el('help').waitFor()
  await page.keyboard.press('Escape')
  await el('help').waitFor({ state: 'hidden' })
  await page.keyboard.press('v')
  await wait('pilot', 'Fly')
  await page.keyboard.down('w')
  await page.waitForTimeout(150)
  await page.keyboard.up('w')
  await page.keyboard.press('v')
  await wait('pilot', 'Orbit')
  await el('menu').click()
  await el('tableToggle').click()
  for (const [name, capture] of Object.entries({
    single: 1,
    pulse: 3,
    recovery: 4,
    retry: 0,
    sentinel: 0,
    geo: 1,
  })) {
    const records = JSON.parse(await readFile(new URL('../../golden/' + name + '.json', import.meta.url)))
    const end = records.at(-1)
    const dict = records.findLast(r => r.type === 'dict')
    await el('example').selectOption(name)
    await el('endpoint').waitFor()
    await wait('result', end.result_fnv)
    await wait('mode', name === 'retry' ? 'Protocol trace' : 'Recorded replay')
    assert.equal(await value('head'), String(Number(end.rounds) - 1))
    if (name === 'retry') assert.match(await value('notice'), /Attempt 0 invalidated/)
    if (name === 'recovery') assert.match(await el('notice').textContent(), /\[1, 4\)/)
    for (const r of records.filter(r => r.attempt === end.attempt && ['gap', 'round'].includes(r.type))) {
      if (r.type === 'gap') {
        await el('next').click()
        await wait('round', 'Unknown')
        assert.equal(await value('f'), '—')
        assert.equal(await page.locator('#rows tr').count(), 0)
        await shot('gap')
        continue
      }
      if (r.round !== '0') await el('next').click()
      await wait('round', r.round)
      for (const key of ['f', 'h', 'events', 'messages']) assert.equal(await value(key), r[key])
      assert.equal(await value('width'), String(BigInt(r.h) - BigInt(r.f)))
      const owners = await page.locator('#rows tr th').evaluateAll(heads => heads.map(h => h.firstChild.data))
      assert.deepEqual(
        owners,
        dict.mode ? dict.groups.map(g => 'G' + dict.links[g[0]].id) : dict.links.map(link => 'L' + link.id),
      )
      const indicators = await page
        .locator('#rows tr')
        .evaluateAll(rows =>
          rows.map(row => [...row.cells].slice(1).map(cell => cell.textContent.replaceAll(',', ''))),
        )
      assert.deepEqual(
        indicators,
        r.rows.map(row => [
          Math.round((Number(row.busy) * 100) / Number(BigInt(r.h) - BigInt(r.f))) + '%',
          row.wait,
          String(row.marks),
          String(row.xoff),
          String(row.xon),
          row.paused ? '0x' + row.paused.toString(16).padStart(2, '0') : '—',
        ]),
      )
      if (name === 'pulse' && r.round === '1') assert.match(await value('break'), /886/)
      if (name === 'recovery' && r.round === '4') assert.doesNotMatch(await value('break'), /50 ns/)
      if (Number(r.round) === capture) await shot(name)
    }
    assert.ok(await page.locator('#diagram canvas').isVisible())
    assert.equal(await page.evaluate(() => document.body.scrollWidth > innerWidth), false)
    console.log(name, 'verified in Chrome', browser.version())
  }

  // Co-located peers, non-Latin labels and an extremely large coordinate
  // range must all survive projection without a remote font request.
  const original = await readFile(new URL('../../golden/geo.bin', import.meta.url))
  const nodes = ['東京', 'Vela', '東京', 'Vela', 'Motu', 'Luna'].map((name, i) => ({
    name,
    x: (i % 2 ? 1 : -1) * Number.MAX_VALUE,
    y: i === 4 ? Number.MAX_VALUE : 0,
    z: 0,
  }))
  const block = encodePlacement({ system: 2, nodes })
  const xyz = Buffer.concat([original.subarray(0, 1208), block, original.subarray(1342)])
  xyz.writeUInt32LE(1208 + block.length, 8)
  await el('file').setInputFiles({ name: 'xyz.bin', mimeType: 'application/octet-stream', buffer: xyz })
  await page.locator('#diagram[data-layout="xyz"][data-ready="true"]').waitFor()
  await el('node').selectOption('0')
  await wait('selection', '東京')
  await page.keyboard.press('r')
  await shot('xyz')
  assert.deepEqual(external, [])
  await el('example').selectOption('pulse')
  await el('endpoint').waitFor()
  await el('detail').selectOption('groups')
  await wait('rowCount', '3 rows')
  await page.locator('#rows tr').first().click()
  await page.getByText(/Link IDs 0, 1/).waitFor()
  await el('detail').selectOption('links')
  await wait('rowCount', '6 rows')

  await el('file').setInputFiles({
    name: 'windows.dvz',
    mimeType: 'application/octet-stream',
    buffer: Buffer.concat(windowStream()),
  })
  await wait('round', '[0, 1)')
  await el('next').click()
  await wait('round', '[1, 5)')
  await wait('head', 4)
  assert.match(await value('notice'), /2 sample cuts coalesced/)
  assert.match(await el('sampleLegend').innerText(), /busy time, ecn, xoff and xon unavailable/i)
  for (const key of ['.keys', '.scale', '#exactHeader', '#decisions'])
    assert.equal(await page.locator(key).isVisible(), false)
  const first = page.locator('#rows tr').first()
  const completed = wide.toLocaleString('en-US')
  assert.deepEqual(await first.locator('td').allTextContents(), [completed, '1,000', '1', 'Yes', '0x08'])
  await wait('completed', completed + ' B completed')
  await first.click()
  await wait('telemetry', completed + ' B completed · 1,000 B waiting · 1 queued · In service at cut')
  await shot('windows')

  const upload = (options, name) =>
    el('file').setInputFiles({
      name,
      mimeType: 'application/octet-stream',
      buffer: Buffer.concat(generate(options)),
    })
  await upload({ gpus: 2048, rounds: 80 }, 'scale.bin')
  await wait('head', 79)
  assert.equal(await el('sampleLegend').isVisible(), false)
  assert.equal(await el('exactHeader').isVisible(), true)
  await shot('scale')
  await el('speed').selectOption('4')
  await el('play').click()
  await page.waitForFunction(() => +document.querySelector('#round').textContent >= 3)
  await el('play').click()
  await el('seek').fill('2')
  await wait('round', 2)
  await el('prev').click()
  await wait('round', 1)
  await upload({ gpus: 32, rounds: 2 }, 'directions.bin')
  await wait('head', 1)
  await el('more').click()
  await page.locator('#rows th').filter({ hasText: /^L64/ }).waitFor()
  assert.equal(await page.locator('#rows tr').count(), 8)
  await el('less').click()
  await page.locator('#rows th').filter({ hasText: /^L0/ }).waitFor()
  await upload({ rounds: 0 }, 'empty.bin')
  await wait('round', '—')
  await el('endpoint').waitFor()
  assert.equal(await el('play').isDisabled(), true)

  // Exercise publication and invalidation across real paint boundaries.
  const [dict, round, invalidate, winner, ...rest] = generate({ retry: true, provisional: true })
  for (const provisional of [true, false]) {
    const connection = new Promise(resolve => ws.once('connection', resolve))
    await page.goto('http://' + base + '/?source=ws://' + base + (provisional ? '' : '&provisional=0'))
    const client = await connection
    await el('menu').click()
    await el('tableToggle').click()
    client.send(Buffer.concat([dict, round]))
    await wait('round', provisional ? '0' : '—')
    await page.getByText(provisional ? 'Tentative' : 'Awaiting commitment', { exact: true }).waitFor()
    assert.equal(await el('endpoint').isVisible(), false)
    assert.equal(await value('head'), provisional ? '0' : '—')
    if (provisional) {
      await wait('mode', 'Live')
      await wait('headLabel', 'Tentative head')
      assert.ok((await value('metadata')).includes('Run ' + dict.readBigUInt64LE(16) + ' · Attempt 0'))
      await shot('tentative')
      await page.getByRole('button', { name: 'Pause' }).click()
      await wait('mode', 'Buffered')
    }
    client.send(invalidate)
    await page.getByText(/Attempt 0 invalidated/).waitFor()
    assert.equal(await el('diagram').getAttribute('data-ready'), 'false')
    await wait('round', '—')
    assert.equal(await page.locator('#rows tr').count(), 0)
    await wait('head', '—')
    await wait('metadata', '')
    if (provisional) await shot('invalidated')
    client.send(winner)
    client.send(Buffer.concat(rest.slice(0, 4)))
    if (provisional) {
      await wait('round', 3)
      await page.keyboard.press('v')
      await wait('pilot', 'Fly')
      await page.keyboard.press('ArrowLeft')
      await page.waitForTimeout(100)
      assert.equal(await value('round'), '3')
      assert.equal(await value('mode'), 'Live')
      await page.keyboard.press('v')
      await wait('status', 'Tentative')
      assert.match(await value('metadata'), /Attempt 1/)
      await el('prev').click()
      await wait('round', 2)
    } else {
      await page.getByText('Awaiting commitment', { exact: true }).waitFor()
      assert.equal(await el('prev').isDisabled(), true)
    }
    client.send(Buffer.concat(rest.slice(4)))
    await wait('status', 'Confirmed')
    await wait('headLabel', 'Final round')
    await wait('head', 19)
    await wait('round', provisional ? 2 : 19)
    await el('endpoint').waitFor()
    if (provisional) await shot('confirmed')
    client.close()
  }
  // A paced recording can travel over the same socket. It supplies no
  // evidence of a simulation still running when the viewer paints.
  const replay = new Promise(resolve => ws.once('connection', resolve))
  await page.goto('http://' + base + '/?source=ws://' + base)
  const playback = await replay
  const recorded = generate({ rounds: 2 })
  playback.send(Buffer.concat(recorded.slice(0, -1)))
  await wait('round', 1)
  assert.equal(await value('mode'), 'Buffered')
  assert.equal(await el('endpoint').isVisible(), false)
  playback.send(recorded.at(-1))
  await wait('status', 'Confirmed')
  playback.close()

  const disconnected = new Promise(resolve => ws.once('connection', resolve))
  await el('menu').click()
  await el('tableToggle').click()
  await el('connect').click()
  await el('address').fill('ws://' + base)
  assert.ok(await el('provisional').isChecked())
  await page.getByRole('button', { name: 'Open source' }).click()
  const client = await disconnected
  client.send(Buffer.concat([dict, round]))
  await wait('round', 0)
  client.close()
  await wait('status', 'Incomplete')
  await wait('round', '—')
  assert.equal(await el('endpoint').isVisible(), false)
  assert.equal(await page.locator('#rows tr').count(), 0)

  await el('file').setInputFiles({
    name: 'truncated.bin',
    mimeType: 'application/octet-stream',
    buffer: Buffer.from('DVIZ'),
  })
  await wait('error', 'DVIZ: Truncated')
  assert.equal(await el('endpoint').isVisible(), false)
  assert.deepEqual(errors, [])
  console.log('Playback, live publication, invalidation and failure checks passed')

  // The same steering surfaces work on placed, co-located hardware.
  await page.goto('http://' + base + '/?source=/examples/abilene.bin')
  await page.locator('#diagram[data-layout="globe"][data-ready="true"]').waitFor()
  await page.locator('#sites text').filter({ hasText: 'Seattle' }).waitFor()
  await page.keyboard.press('t')
  const diagram = el('diagram')
  await wait('tourStatus', 'Site 1 / 11')
  await page.keyboard.press('Space')
  await wait('tourPause', 'Resume tour')
  await page.keyboard.press('n')
  await wait('tourStatus', 'Site 2 / 11')
  await page.mouse.move(500, 440)
  await page.mouse.wheel(0, 200)
  assert.equal(await diagram.getAttribute('data-touring'), 'false')
  await page.keyboard.press('3')
  await wait('tourStatus', 'Hop 1 / 7')
  await page.keyboard.press('n')
  await wait('tourStatus', 'Hop 2 / 7')
  assert.match(await value('selection'), /Seattle.*Denver/)
  await page.keyboard.press('Escape')
  await el('menu').click()
  await el('query').fill('Kansas City')
  await el('query').press('Enter')
  await wait('selection', 'Kansas City')
  await page.waitForTimeout(1900)
  await shot('searched-site')
  assert.ok((await page.url()).includes('#camera='))
  const mark = await page.evaluate(() => location.hash)
  await page.reload()
  await page.locator('#diagram[data-ready="true"]').waitFor()
  await page.waitForTimeout(650)
  assert.equal(await page.evaluate(() => location.hash), mark)
  await page.keyboard.press('r')
  await page.waitForTimeout(1700)
  assert.notEqual(await page.evaluate(() => location.hash), mark)
  await page.goto('http://' + base + '/?source=/examples/globe.bin')
  await page.locator('#diagram[data-layout="globe"][data-ready="true"]').waitFor()
  assert.equal(await page.locator('#siteList option').count(), 512)
  assert.deepEqual(external, [])
  assert.deepEqual(errors, [])
  console.log('Globe tour, takeover, route hops, search, reload and 512-site fixture passed')
  await page.close()
  await cameraView(browser, base, out)
  await landingView(browser, base, out)
  await departureView(browser, base, out)
  await freeView(browser, base, out)
  await stackedView(browser, base, out)
  await houstonView(browser, base, out)
  for (const grouped of [false, true]) await closPorts(browser, base, out, grouped)
  for (const live of [true, false]) await peakHover(browser, base, ws, out, live)
  await overlayFault(browser, base)
  await reviewHud(browser, base, out)
  await aggregateView(browser, base, out)
  await horizon(browser, base, out)
  await searchRoll(browser, base)
  await gallery(browser, base, ws, out)
  await pixelView(browser, base, out)
  await randomView(browser, base, out)
} finally {
  await browser.close()
  for (const client of ws.clients) client.terminate()
  ws.close()
  server.close()
}
