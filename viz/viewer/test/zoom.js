// Keep one physical point on the optical mouth plane centred at all four
// distances. Use camera bookmarks, never a crop or browser magnification.
import assert from 'node:assert/strict'
import { mkdir, readFile, writeFile } from 'node:fs/promises'
import { resolve } from 'node:path'
import { chromium } from 'playwright-core'
import { Vector3 } from 'three'
import { serve, manifest } from '../server.js'
import { Decoder } from '../decoder.js'
import { layout } from '../layout.js'
import { worldPlan } from '../world.js'
import { equipment } from '../hardware.js'
import { projection } from '../store.js'
import { generate } from './generate.js'
import { panel } from './timing.js'

const out = resolve(process.argv[2] || 'screenshots')
await mkdir(out, { recursive: true })
const { models } = JSON.parse(await readFile(manifest))
let d
new Decoder(r => (d = r)).message(generate({ topology: 'xyz', rounds: 1 })[0])
const plan = worldPlan(d, projection(d, false), layout(d))
equipment(plan, d, models)
const router = plan.devices[3],
  name = d.placement.nodes[3].name
const socket = 'port_08_egress'
const target = new Vector3(...models[router.id].anchors[socket]).applyMatrix4(router.matrix)
const axis = new Vector3(0.27, 0.24, 1).normalize()
const browser = await chromium.launch({ channel: 'chrome' })
const server = await serve()
const errors = [],
  views = []
try {
  const page = await browser.newPage({ viewport: panel, screen: panel, deviceScaleFactor: 2 })
  page.on('pageerror', e => errors.push(e.message))
  page.on('console', e => {
    if (e.type() === 'error') errors.push(e.text())
  })
  for (const zoom of [1, 10, 100, 1000]) {
    const eye = target.clone().addScaledVector(axis, 342 / zoom)
    const pose = [...eye, ...target]
    const bookmark = new URLSearchParams({ camera: pose.join(','), mode: 'Orbit' })
    // Navigate to a distinct document so each scale starts at its exact bookmark.
    const path = '/?source=/examples/xyz.bin&scale=' + zoom + '#' + bookmark
    await page.goto('http://127.0.0.1:' + server.address().port + path)
    await page.waitForSelector('#diagram[data-settled=true]')
    await page.keyboard.press('f')
    await page.waitForFunction(() => document.fullscreenElement)
    await page.waitForTimeout(700)
    const camera = await page.evaluate(() =>
      new URLSearchParams(location.hash.slice(1)).get('camera').split(',').map(Number),
    )
    assert.deepEqual(camera, pose)
    const distance = new Vector3(...camera).distanceTo(target)
    assert.ok(Math.abs(distance * zoom - 342) < 1e-8)
    const png = await page.screenshot({ path: resolve(out, 'zoom-' + zoom + 'x.png') })
    assert.deepEqual([png.readUInt32BE(16), png.readUInt32BE(20)], [3456, 2234])
    assert.deepEqual(errors, [])
    views.push({ zoom, distance, path })
    console.log(zoom + '×', name, socket, distance)
  }
  await writeFile(resolve(out, 'zoom.json'), JSON.stringify({ name, socket, target, axis, views }, null, 2))
} finally {
  await browser.close()
  server.close()
}
