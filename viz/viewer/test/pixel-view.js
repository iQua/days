import assert from 'node:assert/strict'
import { writeFile } from 'node:fs/promises'
import { resolve } from 'node:path'
import { recording } from '../server.js'
import { pulseHost } from './landing-view.js'
import { stacked } from './free-fixtures.js'

// Work within a single task so that the layout, camera, waves and LOD stay
// fixed across reads. No picking calls are made until the sample is locked.
async function compare(name) {
  const T = await import('three')
  const { pick, renderer, layer, camera, world, draw } = window.picker
  const gl = renderer.getContext()
  const dpr = renderer.getPixelRatio()
  const width = gl.drawingBufferWidth
  const height = gl.drawingBufferHeight
  const frame = () => new Uint8Array(width * height * 4)
  const base = frame(),
    temp = frame(),
    center = frame(),
    empty = frame()
  // Ask for four RGB levels at every physical pixel of the CSS address.
  // At the original H0 overlap, removing the host changes just one level.
  const threshold = 4
  const target = new T.WebGLRenderTarget(width, height, {
    stencilBuffer: true,
    colorSpace: renderer.outputColorSpace,
  })
  let state = 0x625
  function random() {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0
    return state / 2 ** 32
  }
  function shuffle(items) {
    for (let i = items.length - 1; i > 0; i--) {
      const j = Math.floor(random() * (i + 1))
      ;[items[i], items[j]] = [items[j], items[i]]
    }
  }
  const key = item => item && (item.panel ? 'meter' : item.type) + '/' + item.index
  const ids = new Map()
  const owners = [null]
  function number(item) {
    const k = key(item)
    if (!ids.has(k)) {
      ids.set(k, owners.length)
      owners.push(k)
    }
    return ids.get(k)
  }
  // Hardware can span shared GLB batches and its own locator. Wires can
  // span dozens of submitted segments, all owned by one directed link.
  const buffers = new Map()
  let cables
  layer.traverseVisible(mesh => {
    const { edges, items, locators } = mesh.userData
    if (edges) {
      cables = mesh
      const attribute = mesh.geometry.attributes.state
      const codes = new Uint32Array(attribute.count)
      for (const edge of edges)
        codes.fill(number(edge.item), edge.offset, edge.offset + edge.points.length - 1)
      buffers.set(attribute, { codes, original: attribute.array.slice(), wire: true })
    }
    if (mesh.isInstancedMesh && (locators || items) && !buffers.has(mesh.instanceMatrix)) {
      const attribute = mesh.instanceMatrix
      const codes = new Uint32Array(mesh.count)
      for (let i = 0; i < mesh.count; i++) {
        const item = locators ? { type: 'node', index: i } : items[i]
        if (item?.type) codes[i] = number(item)
      }
      buffers.set(attribute, {
        codes,
        original: attribute.array.slice(),
        locators: locators || mesh.material.isShaderMaterial,
      })
    }
  })
  const original = cables.material
  const core = original.clone()
  core.uniforms = original.uniforms
  core.onBeforeCompile = original.onBeforeCompile
  core.fragmentShader = original.fragmentShader.replace('+u*bloom', '')
  if (core.fragmentShader === original.fragmentShader) throw Error('Missing bloom control')
  function read(output, hide, centers = false) {
    for (const [attribute, batch] of buffers) {
      const { codes, original, wire } = batch
      const { array } = attribute
      array.set(original)
      if (hide)
        for (let i = 0; i < codes.length; i++) {
          if (!codes[i] || !hide(codes[i], batch)) continue
          if (wire) array[3 * i + 1] = 0
          else array.fill(0, 16 * i, 16 * i + 16)
        }
      attribute.needsUpdate = true
    }
    if (centers) {
      // A pixel may contain a few antialiased samples of a neighbouring
      // silhouette. Check its centre separately, with decorative light off.
      renderer.setRenderTarget(target)
      cables.material = core
      renderer.render(world, camera)
      renderer.readRenderTargetPixels(target, 0, 0, width, height, output)
      renderer.setRenderTarget(null)
      cables.material = original
    } else {
      draw()
      gl.readPixels(0, 0, width, height, gl.RGBA, gl.UNSIGNED_BYTE, output)
    }
  }
  function difference(i, reference = base) {
    return Math.max(
      Math.abs(temp[i] - reference[i]),
      Math.abs(temp[i + 1] - reference[i + 1]),
      Math.abs(temp[i + 2] - reference[i + 2]),
    )
  }
  function contrast(i) {
    if (dpr === 1) return difference(i)
    return Math.min(
      difference(i),
      difference(i + 4),
      difference(i - 4 * width),
      difference(i - 4 * width + 4),
    )
  }
  function unchanged(i) {
    return (
      !difference(i) &&
      (dpr === 1 || (!difference(i + 4) && !difference(i - 4 * width) && !difference(i - 4 * width + 4)))
    )
  }
  read(base)
  read(center, null, true)
  read(empty, () => true, true)
  read(temp, () => true)
  const candidates = []
  const witness = (x, y) =>
    (name === 'houston' && dpr === 1 && x === 726 && y === 432) ||
    (name === 'pulse23' && (dpr === 1 ? x === 718 && y === 432 : x === 720 && y === 434))
  const central = (x, y) => name === 'stacked' && Math.abs(x - 720) <= 3 && Math.abs(y - 450) <= 3
  for (let y = 0; y < height / dpr; y++) {
    for (let x = 0; x < width / dpr; x++) {
      const i = 4 * ((height - 1 - y * dpr) * width + x * dpr)
      if (contrast(i) >= threshold || central(x, y)) candidates.push({ x, y, i, id: 0 })
    }
  }
  // Binary removal masks locate promising owners in logarithmically many
  // frames. The two direct control draws below establish ownership.
  for (let bit = 1; bit < owners.length; bit *= 2) {
    read(temp, id => id & bit)
    for (const p of candidates) if (difference(p.i)) p.id |= bit
  }
  read(temp, (_, batch) => batch.locators)
  for (const p of candidates) if (contrast(p.i) >= threshold) p.kind = 'marker'
  if (name === 'stacked') {
    const labels = layer.children.filter(m => m.visible && typeof m.text === 'string')
    for (const label of labels) label.visible = false
    read(temp)
    for (const p of candidates) p.letter = difference(p.i)
    for (const label of labels) label.visible = true
  }
  read(temp, (_, batch) => batch.wire)
  const groups = new Map()
  for (const p of candidates) {
    const owner = owners[p.id]
    if (!owner) continue
    const wire = contrast(p.i)
    if ((p.kind === 'marker' && !owner.startsWith('node/')) || (wire && owner.startsWith('node/'))) continue
    p.kind ??= owner.startsWith('node/')
      ? 'hardware'
      : owner.startsWith('meter/')
        ? 'meter'
        : owner.startsWith('row/')
          ? 'group'
          : wire
            ? 'wire'
            : 'signal'
    if (!groups.has(p.id)) groups.set(p.id, [])
    groups.get(p.id).push(p)
  }
  const ranked = [...groups].map(([id, points]) => ({
    id,
    points,
    score: random() * Math.sqrt(points.length),
  }))
  // Larger silhouettes yield more usable samples per draw. Keep exploring
  // unrepresented classes even after filling the pool for this view.
  ranked.sort((a, b) => b.score - a.score)
  const byKind = {}
  const must = []
  let letter
  let accepted = 0,
    tested = 0
  for (const { id, points } of ranked) {
    if (
      accepted >= 700 &&
      tested >= 12 &&
      !points.some(p => !(p.kind in byKind) || central(p.x, p.y) || witness(p.x, p.y))
    )
      continue
    tested++
    read(temp, code => code === id)
    const removed = points.filter(p => (p.delta = contrast(p.i)) >= (central(p.x, p.y) ? 1 : threshold))
    if (!removed.length) continue
    read(temp, code => code !== id)
    const isolated = removed.filter(p => unchanged(p.i))
    if (!isolated.length) continue
    read(temp, code => code === id, true)
    for (const p of isolated) p.core = difference(p.i, center)
    // A device hidden by a deck can still mask cable light via stencil.
    // Verify that the isolated owner paints the sample centre itself.
    read(temp, code => code !== id, true)
    for (const p of isolated) {
      p.direct = difference(p.i, empty)
      if (central(p.x, p.y)) must.push(p)
      else if (p.core < threshold || p.direct < threshold) continue
      else if (witness(p.x, p.y)) must.push(p)
      else if (!letter && p.letter >= threshold && owners[id] === 'node/0') {
        letter = [p.x, p.y, p.letter, p.delta]
        must.push(p)
      } else (byKind[p.kind] ??= []).push(p)
      accepted++
    }
  }
  // Additional mixed crossings have two contributors. Measure each
  // removal separately and check the stronger of the two visible cores.
  const crossings =
    {
      globe2000:
        dpr === 1
          ? [
              [884, 235, 349, 1722],
              [506, 399, 4881, 4554],
              [763, 189, 7664, 'node/1492'],
            ]
          : [
              [572, 108, 2623, 7664],
              [892, 229, 349, 1722],
            ],
      globe:
        dpr === 1
          ? [
              [878, 121, 2228, 3086],
              [845, 114, 2228, 3086],
            ]
          : [
              [903, 132, 2228, 3086],
              [795, 113, 2228, 3086],
            ],
      tokyo: [[1069, 346, 31, 'node/30']],
      abilene: [[954, 555, 45, 49]],
    }[name] ?? []
  const traces = crossings.map(([x, y, a, b]) => {
    const deltas = [a, b].map(owner => {
      const id = ids.get(typeof owner === 'number' ? 'link/' + owner : owner)
      if (!id) throw Error('Missing crossing owner ' + owner)
      read(temp, code => code === id)
      return contrast(4 * ((height - 1 - y * dpr) * width + x * dpr))
    })
    return { x, y, a, b, deltas }
  })
  read(temp)
  core.dispose()
  target.dispose()
  if (candidates.some(p => !unchanged(p.i))) throw Error('Removal did not restore original colors')
  const chosen = [...must]
  const pools = Object.values(byKind)
  for (const pool of pools) shuffle(pool)
  while (chosen.length < 500 && pools.some(pool => pool.length)) {
    for (const pool of pools) if (pool.length && chosen.length < 500) chosen.push(pool.pop())
  }
  const totals = {}
  const neutral = new Set(cables.userData.edges.filter(e => e.neutral).map(e => key(e.item)))
  const samples = chosen.map(({ x, y, id, kind, delta, core, direct }) => {
    if (kind === 'wire' && neutral.has(owners[id])) kind = 'neutral'
    totals[kind] = (totals[kind] ?? 0) + 1
    return [x, y, kind, delta, owners[id], key(pick(x, y)), core, direct]
  })
  for (const p of traces) p.actual = key(pick(p.x, p.y))
  const fixed =
    traces.every(p => p.deltas[0] > p.deltas[1] && p.actual === 'link/' + p.a) &&
    (name !== 'pulse23' || (must.length === 1 && owners[must[0].id] === 'node/2')) &&
    (name !== 'houston' || dpr !== 1 || (must.length === 1 && owners[must[0].id] === 'node/19')) &&
    (name !== 'stacked' || (letter && must.length === 50 && must.every(p => owners[p.id] === 'node/0')))
  return {
    name,
    dpr,
    width,
    height,
    accepted,
    tested,
    totals,
    must: must.length,
    letter,
    fixed,
    traces,
    samples,
  }
}

export async function pixelView(browser, base, out) {
  const errors = []
  const cases = [
    'pulse23',
    'stacked',
    'dragonfly',
    'globe2000',
    'clos',
    'wan',
    'tokyo',
    'overlay',
    'torus',
    'fat-tree',
    'xyz',
    'abilene',
    'globe',
  ]
  if (recording) cases.push('scalar', 'meter', 'houston')
  const bytes = await stacked()
  for (const name of cases)
    for (const deviceScaleFactor of name === 'tokyo' ? [1] : [1, 2]) {
      const viewport = name === 'abilene' ? { width: 1728, height: 1117 } : { width: 1440, height: 900 }
      const page = await browser.newPage({ viewport, deviceScaleFactor })
      page.on('pageerror', e => errors.push(e.message))
      try {
        await page.addInitScript(() => {
          // Keep illumination at its first phase even if shader compilation
          // or asynchronous layout takes a different number of frames.
          const raf = window.requestAnimationFrame.bind(window)
          window.requestAnimationFrame = fn => raf(() => fn(0))
          window.onVizPicker = context => (window.picker = context)
        })
        let query = 'source=/examples/' + name + '.bin'
        if (name === 'tokyo') {
          // Same WAN rounds as the live demo, with the fallback Earth.
          query = 'source=/examples/wan.bin'
          await page.route('**/earth-cache/**', route => route.fulfill({ status: 404 }))
          await page.route('**/hall-cache/**', route => route.fulfill({ status: 204 }))
        }
        if (name === 'scalar') query = 'demo=abilene'
        if (name === 'meter')
          query =
            'demo=abilene#camera=-75.028028637,63.069344664,21.033892523,-73.585842539,64.812680039,20.620514935'
        if (name === 'houston')
          query = 'demo=abilene#camera=-101.9228,22.8305,-9.5686,-86.9575,49.1152,-8.1637'
        if (name === 'pulse23') {
          const body = await pulseHost([0, 23, 0, 23])
          await page.route('http://' + base + '/pulse23.dvz', route =>
            route.fulfill({ body, contentType: 'application/octet-stream' }),
          )
          query = 'source=/pulse23.dvz#camera=0,-31,100.2,0,-.721,100.2'
        }
        if (name === 'stacked') {
          await page.route('http://' + base + '/stacked.dvz', route =>
            route.fulfill({ body: bytes, contentType: 'application/octet-stream' }),
          )
          query = 'source=/stacked.dvz#camera=0,69,11,0,-1,0'
        }
        await page.goto('http://' + base + '/?' + query)
        await page.waitForSelector('#diagram[data-ready=true][data-settled=true]')
        if (name === 'stacked')
          await page.waitForFunction(() =>
            window.picker.layer.children.some(m => m.text === 'H0' && m.textRenderInfo),
          )
        if (name === 'houston' || name === 'pulse23')
          assert.equal(await page.innerText('#round'), name === 'houston' ? '62' : '0')
        if (name === 'tokyo') {
          await page.click('#flow')
          await page.locator('#seek').fill('40', { force: true })
          await page.waitForFunction(() => document.querySelector('#round').textContent === '40')
        }
        const data = await page.evaluate(compare, name)
        assert.equal(data.dpr, deviceScaleFactor)
        const { samples, ...info } = data
        const misses = samples.filter(p => p[4] !== p[5])
        console.log(
          'pixel',
          JSON.stringify({
            ...info,
            checked: samples.length,
            misses: misses.length,
            examples: misses.slice(0, 3),
          }),
        )
        const columns = ['x', 'y', 'kind', 'removed', 'expected', 'actual', 'centerRemoved', 'centerIsolated']
        await writeFile(
          resolve(out, 'pixel-' + name + '-' + deviceScaleFactor + '.json'),
          JSON.stringify({ columns, ...data }),
        )
        if (samples.length < 500 || misses.length || !data.fixed) errors.push(info)
      } finally {
        await page.close()
      }
    }
  assert.deepEqual(errors, [])
}
