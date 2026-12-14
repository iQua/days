import assert from 'node:assert/strict'
import { writeFile } from 'node:fs/promises'
import { resolve } from 'node:path'
import { recording } from '../server.js'

// Leave the projection and physical viewport intact. Read only a square
// about the randomly chosen subject, using the normal layout and LOD.
async function setup(name) {
  const T = await import('three')
  const { pick, renderer, layer, camera, world, plan, flight, render } = window.context
  const gl = renderer.getContext(),
    d = renderer.getPixelRatio()
  const side = 64 * d
  const x0 = 720 - 32,
    y0 = 450 - 32
  const bytes = () => new Uint8Array(side * side * 4)
  const base = bytes(),
    removed = bytes(),
    isolated = bytes(),
    restored = bytes(),
    sample = bytes(),
    empty = bytes()
  const normal = bytes(),
    without = bytes()
  const target = new T.WebGLRenderTarget(gl.drawingBufferWidth, gl.drawingBufferHeight, {
    stencilBuffer: true,
    colorSpace: renderer.outputColorSpace,
  })
  target.scissor.set(x0 * d, y0 * d, side, side)
  target.scissorTest = true
  const wire = layer.children.find(m => m.userData.edges)
  const original = wire.material,
    core = original.clone()
  core.uniforms = original.uniforms
  core.onBeforeCompile = original.onBeforeCompile
  core.fragmentShader = original.fragmentShader.replace('+u*bloom', '')
  if (core.fragmentShader === original.fragmentShader) throw Error('Missing wire core control')
  const geo = !!plan.sites
  const meters = plan.edges.filter(e => (e.bay || e.port) && !e.neutral)
  const edges = plan.edges.filter(e => !e.local && !e.gpu)
  const strips = edges.filter(e => e.peak)
  const wires = edges.filter(e => !e.peak)
  const measured = wires.filter(e => !e.neutral)
  const kinds = ['device', 'cable']
  if (geo || layer.children.some(m => m.userData.locators)) kinds.push('marker')
  if (meters.length) kinds.push('meter')
  if (strips.length) kinds.push('group')
  const key = item => item && (item.panel ? 'meter' : item.type) + '/' + item.index
  let seed = 0x630
  function random() {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0
    return seed / 2 ** 32
  }
  const select = items => items[Math.floor(items.length * random())]
  const vec = point => new T.Vector3(...point)
  function pose(kind) {
    if (kind === 'houston')
      return {
        eye: vec([-101.9228, 22.8305, -9.5686]),
        aim: vec([-86.9575, 49.1152, -8.1637]),
        item: { type: 'node', index: 19 },
      }
    const a = 2 * Math.PI * random()
    const axis = new T.Vector3(Math.cos(a), 0.05 + random() * 2, Math.sin(a)).normalize()
    let aim, distance, item, edge
    if (kind === 'cable' || kind === 'group') {
      edge = select(kind === 'group' ? strips : measured.length && random() < 0.75 ? measured : wires)
      item = edge.item
      const span = (edge.points.length - 1) * (geo ? 0.05 + 0.22 * random() : 0.2 + 0.6 * random())
      const i = Math.floor(span)
      aim = vec(edge.points[i]).lerp(vec(edge.points[i + 1]), span - i)
      distance = geo ? 0.4 + random() * 3 : 2 + random() * (strips.length ? 6 : 21)
      if (geo)
        axis.applyQuaternion(
          new T.Quaternion().setFromUnitVectors(new T.Vector3(0, 1, 0), aim.clone().normalize()),
        )
      if (strips.length) axis.y += 3
    } else if (kind === 'meter') {
      const port = select(meters)
      item = { ...port.item, panel: true }
      aim = port.bay ?? vec(port.port.point)
      const face =
        port.bayNormal ?? new T.Vector3(0, 0, 1).transformDirection(plan.devices[port.pod.index].matrix)
      axis.multiplyScalar(0.35).add(face)
      distance = 0.7 + 3 * random()
    } else {
      const hw = geo && kind === 'marker' ? select(plan.sites).index : select(plan.devices).hw
      const model = plan.devices[hw]
      item = model.item
      if (geo) axis.transformDirection(plan.owners[hw].frame)
      if (kind === 'marker') {
        aim = geo ? new T.Vector3().setFromMatrixPosition(plan.owners[hw].lens) : vec(plan.positions[hw])
        // A locator shares the chassis centre. Pull back until the ring
        // extends beyond the physical outline.
        distance = geo ? 21 + random() * 44 : 650 + random() * 1100
      } else {
        aim = model.bounds.getCenter(new T.Vector3())
        distance = model.dimensions.length() * (0.8 + random() * 4)
        if (strips.length) {
          axis.multiplyScalar(0.16).add(new T.Vector3(0, 0, 1).transformDirection(model.matrix))
          distance = 0.65 * model.dimensions.z + 0.6 + random() * 1.5
        }
      }
    }
    return { aim, eye: aim.clone().add(axis.setLength(distance)), item, edge }
  }

  function color(buffer) {
    renderer.render(world, camera)
    gl.readPixels(x0 * d, y0 * d, side, side, gl.RGBA, gl.UNSIGNED_BYTE, buffer)
  }
  function center(buffer) {
    renderer.setRenderTarget(target)
    wire.material = core
    renderer.render(world, camera)
    renderer.readRenderTargetPixels(target, x0 * d, y0 * d, side, side, buffer)
    renderer.setRenderTarget(null)
    wire.material = original
  }
  function delta(a, b, i) {
    return Math.max(Math.abs(a[i] - b[i]), Math.abs(a[i + 1] - b[i + 1]), Math.abs(a[i + 2] - b[i + 2]))
  }
  // Zero the selected instances in every submitted GLB primitive or every
  // segment of one directed ribbon. For isolation keep just that subject
  // against the same sky and terrain, removing unowned panels and labels.
  function masks(kind, { item, edge }) {
    const other = [],
      selected = new Map()
    layer.traverseVisible(m => {
      if (!m.isMesh) return
      if (m === wire) {
        if (!edge) other.push(m)
        else
          selected.set(m.geometry.attributes.state, [
            [3 * edge.offset, 3 * (edge.offset + edge.points.length - 1)],
          ])
        return
      }
      if (!m.isInstancedMesh) {
        if (m.isTroikaText || typeof m.text === 'string' || m.geometry.type === 'CylinderGeometry')
          other.push(m)
        return
      }
      const { items, locators, shared } = m.userData
      // An opaque platform under an additive gauge is its background.
      // Preserve it like the terrain under a geographic cable.
      if (edge && !shared && items && !m.material.transparent && !items.some(Boolean)) return
      const marker = locators || (items && m.material.isShaderMaterial)
      const relevant = kind === 'device' ? shared : kind === 'meter' ? items && !marker : marker && !edge
      if (!relevant) {
        other.push(m)
        return
      }
      const attr = m.instanceMatrix
      if (selected.has(attr)) return
      const spans = []
      for (let i = 0; i < m.count; i++) {
        if (locators ? i === item.index : key(items[i]) === key(item)) spans.push([i * 16, (i + 1) * 16])
      }
      if (spans.length) selected.set(attr, spans)
      else other.push(m)
    })
    if (!selected.size) return
    const entries = [...selected].map(([attr, spans]) => ({ attr, spans, saved: attr.array.slice() }))
    return (show, others) => {
      for (const m of other) m.visible = others
      for (const { attr, spans, saved } of entries) {
        if (others) attr.array.set(saved)
        else attr.array.fill(0)
        if (show !== others)
          for (const [from, to] of spans) {
            if (show) attr.array.set(saved.subarray(from, to), from)
            else attr.array.fill(0, from, to)
          }
        attr.needsUpdate = true
      }
    }
  }
  function check(kind) {
    const shot = pose(kind)
    flight.pose(shot.eye, shot.aim)
    render(0)
    const mask = masks(kind, shot)
    if (!mask) return
    gl.readPixels(x0 * d, y0 * d, side, side, gl.RGBA, gl.UNSIGNED_BYTE, base)
    center(normal)
    mask(false, true)
    color(removed)
    center(without)
    mask(true, false)
    color(isolated)
    center(sample)
    mask(false, false)
    center(empty)
    mask(true, true)
    const eligible = []
    for (let y = 0; y < 64; y++)
      for (let x = 0; x < 64; x++) {
        const i = 4 * ((side - 1 - y * d) * side + x * d)
        const direct = delta(sample, empty, i),
          contribution = delta(normal, without, i)
        // Allow one quantization step in the separate no-MSAA control.
        // Require exact RGB equality in every physical framebuffer pixel.
        if (direct < 4 || contribution < 4 || delta(normal, sample, i) > 1) continue
        let least = 255
        for (let v = 0; v < d; v++)
          for (let u = 0; u < d; u++) {
            const j = i + 4 * (u - v * side)
            least = Math.min(least, delta(base, isolated, j) ? 0 : delta(base, removed, j))
          }
        if (least >= 4) eligible.push([x + x0, y + y0, least, direct, contribution])
      }
    // Lock each sample before asking the production picker. Keep the
    // weakest physical-pixel contrast and both centre deltas in the log.
    const points = []
    if (kind === 'houston' && d === 1) {
      const witness = eligible.findIndex(([x, y]) => x === 726 && y === 432)
      if (witness < 0) throw Error('Missing Houston marker contrast')
      points.push(...eligible.splice(witness, 1))
    }
    while (points.length < 3 && eligible.length)
      points.push(...eligible.splice(Math.floor(random() * eligible.length), 1))
    if (!points.length) return
    for (const p of points) p.push(key(pick(p[0], p[1])))
    color(restored)
    for (let i = 0; i < base.length; i++)
      if (base[i] !== restored[i]) throw Error('Changed color after restoration')
    return { kind, camera: [...shot.eye, ...shot.aim], expected: key(shot.item), points }
  }
  let attempts = 0
  window.batch = count => {
    const results = []
    renderer.setScissor(x0, y0, 64, 64)
    renderer.setScissorTest(true)
    for (let i = 0; i < 40 && results.length < count; i++) {
      const kind = name === 'scalar' && !attempts ? 'houston' : kinds[attempts % kinds.length]
      attempts++
      const result = check(kind)
      if (result) results.push(result)
    }
    renderer.setScissorTest(false)
    return { attempts, results, kinds }
  }
}

export async function randomView(browser, base, out) {
  const failures = []
  const cases = [
    'scalar',
    'abilene',
    'globe',
    'globe2000',
    'dragonfly',
    'torus',
    'xyz',
    'fat-tree',
    'clos',
    'overlay',
    'wan',
  ]
  for (const name of cases) {
    if (name === 'scalar' && !recording) continue
    for (const dpr of [1, 2]) {
      const page = await browser.newPage({ viewport: { width: 1440, height: 900 }, deviceScaleFactor: dpr })
      page.on('pageerror', error => failures.push(error.message))
      try {
        await page.addInitScript(() => {
          const raf = window.requestAnimationFrame.bind(window)
          window.requestAnimationFrame = fn => raf(() => fn(0))
          window.onVizPicker = c => (window.context = c)
        })
        await page.goto(
          'http://' +
            base +
            '/?' +
            (name === 'scalar' ? 'demo=abilene' : 'source=/examples/' + name + '.bin'),
        )
        await page.waitForSelector('#diagram[data-ready=true][data-settled=true]')
        if (name === 'scalar') assert.equal(await page.innerText('#round'), '62')
        await page.evaluate(setup, name)
        const views = [],
          counts = {}
        let attempts = 0,
          checked = 0,
          errors = 0,
          kinds
        const count = name === 'scalar' ? 201 : 200
        while (views.length < count && attempts < 1000) {
          const data = await page.evaluate(n => window.batch(n), count - views.length)
          attempts = data.attempts
          kinds = data.kinds
          for (const result of data.results) {
            views.push(result)
            counts[result.kind] = (counts[result.kind] ?? 0) + 1
            for (const p of result.points) {
              checked++
              if (p[5] === result.expected) continue
              errors++
              if (errors <= 3) console.log('wrong pick', name, dpr, JSON.stringify(result))
            }
          }
        }
        const distinct = new Set(views.map(v => v.camera.join())).size
        console.log('random', name, dpr, JSON.stringify({ attempts, distinct, checked, errors, counts }))
        await writeFile(resolve(out, 'random-' + name + '-' + dpr + '.json'), JSON.stringify(views))
        if (name === 'scalar') assert.equal(counts.houston, 1)
        if (errors || distinct !== count || !kinds.every(k => counts[k])) failures.push([name, dpr])
      } finally {
        await page.close()
      }
    }
  }
  assert.deepEqual(failures, [])
}
