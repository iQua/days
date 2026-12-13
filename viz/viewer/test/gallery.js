import assert from 'node:assert/strict'
import { once } from 'node:events'
import { readFile } from 'node:fs/promises'
import { recording } from '../server.js'
import { resolve } from 'node:path'
import { Decoder } from '../decoder.js'
import { layout } from '../layout.js'
import { worldPlan } from '../world.js'
import { projection } from '../store.js'
import { generate } from './generate.js'
import { panel } from './timing.js'

const fixtures = {
  clos: 'tiered',
  'fat-tree': 'tiered',
  torus: 'torus',
  dragonfly: 'dragonfly',
  xyz: 'xyz',
  overlay: 'force',
  wan: 'globe',
  globe: 'globe',
  globe2000: 'globe',
}

// A fresh synchronous solver in Node and the browser's actual worker must
// converge on the same layout. Do not reuse the digest cache between them.
function solve(bytes) {
  let d
  new Decoder(r => (d = r)).message(bytes)
  const plan = worldPlan(d, projection(d, false), layout(d))
  return plan.positions
}

export async function gallery(browser, base, ws, out) {
  const page = await browser.newPage({ viewport: panel, screen: panel, deviceScaleFactor: 2 })
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  page.on('console', e => {
    if (e.type() === 'error') errors.push(e.text())
  })
  await page.addInitScript(() => {
    window.onVizLayout = plan => {
      window.embedding = {
        positions: plan.positions,
        finite:
          plan.edges.every(e => e.points.every(p => p.every(Number.isFinite))) &&
          plan.devices.every(f => f.matrix.elements.every(Number.isFinite)),
        models: Array.from(new Set(plan.devices.map(f => f.id))),
      }
    }
  })
  for (const [topology, kind] of Object.entries(fixtures)) {
    const records = generate({ topology, slice: topology === 'clos', rounds: 96, provisional: true })
    const expected = solve(records[0])
    const connection = once(ws, 'connection', { signal: AbortSignal.timeout(8000) })
    await page.goto('http://' + base + '/?demo=' + topology)
    const [socket] = await connection
    await page.keyboard.press('f')
    socket.send(Buffer.concat(records.slice(0, -1)))
    await page.waitForFunction(
      () =>
        document.fullscreenElement &&
        document.querySelector('#diagram').dataset.settled === 'true' &&
        document.querySelector('#round').textContent === '95',
      null,
      { timeout: 12000 },
    )
    const scene = await page.evaluate(() => {
      const canvas = document.querySelector('#diagram canvas')
      return {
        ...window.embedding,
        kind: canvas.parentNode.dataset.layout,
        source: document.querySelector('#sourceName').innerText,
        status: document.querySelector('#status').textContent,
        dimensions: [canvas.width, canvas.height],
      }
    })
    assert.equal(scene.kind, kind)
    assert.match(scene.source, /synthetic/i)
    assert.equal(scene.status, 'Tentative')
    assert.deepEqual(scene.dimensions, [3456, 2234])
    assert.ok(scene.finite)
    assert.equal(scene.positions.length, expected.length)
    for (const [i, p] of scene.positions.entries()) {
      assert.equal(p.length, 3)
      p.forEach((n, j) =>
        assert.ok(Number.isFinite(n) && Math.abs(n - expected[i][j]) < 1e-7, topology + ' node ' + i),
      )
    }
    await page.waitForTimeout(850)
    await page.screenshot({ path: resolve(out, topology + '.png') })
    assert.deepEqual(errors, [])
    socket.send(records.at(-1))
    await page.waitForFunction(() => document.querySelector('#status').textContent === 'Confirmed')
    socket.close()
    console.log(topology, kind, scene.positions.length, scene.models.join(', '), 'finite and deterministic')
  }
  if (recording) {
    const data = await readFile(recording)
    const positions = solve(data.subarray(0, data.readUInt32LE(8)))
    await page.goto('http://' + base + '/?demo=abilene')
    await page.waitForSelector('#diagram[data-settled=true]')
    await page.keyboard.press('f')
    await page.waitForFunction(
      () => document.fullscreenElement && document.getElementById('status').textContent === 'Complete',
    )
    assert.match(await page.locator('#sourceName').innerText(), /scalar/i)
    assert.equal(await page.locator('#mode').textContent(), 'Recorded replay')
    const rendered = await page.evaluate(() => window.embedding)
    assert.ok(rendered.finite)
    assert.deepEqual(rendered.positions, positions)
    await page.waitForTimeout(650)
    await page.screenshot({ path: resolve(out, 'abilene.png') })
    assert.deepEqual(errors, [])
    console.log('Abilene real file, Scalar backend, deterministic globe', positions.length, 'endpoints')
  }
  await page.close()
}
