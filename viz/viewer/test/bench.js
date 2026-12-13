import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdir, writeFile, readFile } from 'node:fs/promises'
import { join } from 'node:path'
import { setTimeout as wait } from 'node:timers/promises'
import { chromium } from 'playwright-core'
import { WebSocketServer } from 'ws'
import { serve, recording } from '../server.js'
import { Decoder } from '../decoder.js'
import { generate } from './generate.js'
import { installGpu } from './gpu.js'
import { budget, clockBounds, correlate, panel, presentations, summarize } from './timing.js'

async function send(socket, records) {
  // Independently key the writer log from the actual bytes, outside the timed loop.
  const sent = records.map(bytes => ({
    type: [null, 'dict', 'round', 'gap', 'snapshot', 'end', 'invalidate'][bytes[6]],
    seq: String(bytes.readBigUInt64LE(24)),
    run: String(bytes.readBigUInt64LE(16)),
    attempt: bytes.readUInt32LE(12),
    round: bytes[6] === 2 ? String(bytes.readBigUInt64LE(32)) : null,
  }))
  // One record per message. Pace to absolute 1 ms deadlines to avoid timer drift.
  const start = performance.now()
  for (const [i, bytes] of records.entries()) {
    const due = start + i
    while (performance.now() < due) await wait(1)
    sent[i].pub = performance.now()
    socket.send(bytes)
  }
  socket.close()
  return sent
}

async function calibrate(page) {
  const probes = []
  for (let i = 0; i < 12; i++) {
    const send = performance.now()
    const peer = await page.evaluate(() => performance.now())
    probes.push([send, peer, performance.now()])
  }
  return probes
}

function instrument(hover) {
  window.samples = []
  let submitStart, submitEnd
  let moves = 0
  // Wrap the existing timer hooks only in the benchmark page. Submission
  // measures the main thread inside renderer.render(), distinct from GPU time.
  const begin = window.onVizGpuBegin
  const end = window.onVizGpuEnd
  window.onVizGpuBegin = gl => {
    if (hover) {
      const canvas = gl.canvas
      canvas.dispatchEvent(
        new PointerEvent('pointermove', {
          pointerType: 'mouse',
          clientX: canvas.clientWidth * (0.5 + 0.28 * Math.sin(moves * 0.063)),
          clientY: canvas.clientHeight * (0.5 + 0.21 * Math.cos(moves * 0.13)),
        }),
      )
      moves++
    }
    begin(gl)
    submitStart = performance.now()
  }
  window.onVizGpuEnd = () => {
    submitEnd = performance.now()
    end()
  }
  window.onVizRecord = ({ type, seq, round, run_id, attempt }, rx, decoded) => {
    samples[seq] = {
      type,
      seq: String(seq),
      round: round?.toString() ?? null,
      run: String(run_id),
      attempt,
      rx,
      decoded,
    }
  }
  window.onVizFrame = ({ type, seq, round, run_id, attempt }, draw) => {
    const sample = samples[seq]
    if (sample.draw != null) return
    sample.draw = draw
    sample.submitStart = submitStart
    sample.submitEnd = submitEnd
    const diagram = document.getElementById('diagram')
    sample.settled = diagram.dataset.settled === 'true'
    window.tagGpu(sample)
    sample.foreground =
      document.visibilityState === 'visible' &&
      document.hasFocus() &&
      !!document.fullscreenElement &&
      diagram.dataset.effects === 'true' &&
      document.getElementById('flow').getAttribute('aria-pressed') === 'true'
    if (!sample.foreground)
      sample.inactive = [document.visibilityState, document.hasFocus(), !!document.fullscreenElement]
    performance.mark('dviz-' + [seq, run_id, attempt, type, round].join(':'))
  }
}

async function enterFullscreen(page, client, headless) {
  if (!headless) {
    // Chrome automation can grant a fullscreen element without expanding the OS window.
    const { windowId } = await client.send('Browser.getWindowForTarget')
    await client.send('Browser.setWindowBounds', { windowId, bounds: { windowState: 'fullscreen' } })
    await page.waitForFunction(() => innerWidth === screen.width)
    await client.send('Emulation.setFocusEmulationEnabled', { enabled: false })
    await wait(1400)
  }
  await page.bringToFront()
  await page.keyboard.press('f')
  await page.waitForFunction(() => document.fullscreenElement && document.hasFocus())
  await wait(1000) // Let macOS complete the space transition before tracing.
  await page.bringToFront()
  await page.waitForFunction(
    () => document.fullscreenElement && document.hasFocus() && document.visibilityState === 'visible',
  )
}

function dimensions() {
  const canvas = document.querySelector('#diagram canvas')
  const gl = canvas.getContext('webgl2')
  return {
    width: innerWidth,
    height: innerHeight,
    dpr: devicePixelRatio,
    screen: [screen.width, screen.height],
    fullscreen: !!document.fullscreenElement,
    layout: document.getElementById('diagram').dataset.layout,
    settled: document.getElementById('diagram').dataset.settled === 'true',
    flow: document.getElementById('flow').getAttribute('aria-pressed') === 'true',
    effects: document.getElementById('diagram').dataset.effects === 'true',
    canvas: [canvas.width, canvas.height],
    buffer: [gl.drawingBufferWidth, gl.drawingBufferHeight],
  }
}

async function measure(headless, topology, directory) {
  const mode = headless ? 'headless' : 'foreground'
  const workload = { topology, slice: topology === 'clos', rounds: 6000, provisional: true }
  let records
  if (topology === 'abilene') {
    // Pace the original bytes without expanding, repeating or rebadging
    // a committed Scalar recording as a 6,000-round live attempt.
    const bytes = await readFile(recording)
    records = []
    let offset = 0
    const decoder = new Decoder(r => {
      records.push(bytes.subarray(offset, offset + r.length))
      offset += r.length
      if (r.type === 'end') workload.rounds = Number(r.rounds)
    })
    decoder.push(bytes)
    decoder.finish()
    assert.equal(offset, bytes.length)
    workload.provisional = false
  } else records = generate(workload)
  const browser = await chromium.launch({ channel: 'chrome', headless })
  const server = await serve()
  const sockets = new WebSocketServer({ server })
  try {
    const page = await browser.newPage(
      headless ? { viewport: panel, screen: panel, deviceScaleFactor: 2 } : { viewport: null },
    )
    // One script guarantees the GPU timer hooks exist before wrapping them.
    const hover = process.env.PICK_HOVER === '1'
    await page.addInitScript({ content: `(${installGpu})(); (${instrument})(${hover});` })
    const client = await page.context().newCDPSession(page)
    const events = []
    client.on('Tracing.dataCollected', ({ value }) => {
      for (const e of value) {
        if (
          ['AnimationFrame', 'AnimationFrame::Presentation', 'Display::FrameDisplayed'].includes(e.name) ||
          (e.name === 'FunctionCall' && e.args.data?.functionName === 'draw') ||
          e.name.startsWith('dviz-')
        )
          events.push(e)
      }
    })
    const host = '127.0.0.1:' + server.address().port
    // Keep model loading and shader preparation before WebSocket connect
    // visible, separate from the fullscreen and calibration delays below.
    const start = performance.now()
    const connected = once(sockets, 'connection', { signal: AbortSignal.timeout(15000) }).then(
      ([socket]) => ({ socket, navigateToConnectionMs: performance.now() - start }),
    )
    await page.goto('http://' + host + '/?source=ws://' + host)
    const { socket, navigateToConnectionMs } = await connected
    await enterFullscreen(page, client, headless)
    const before = await calibrate(page)
    await client.send('Tracing.start', {
      categories: 'blink.user_timing,devtools.timeline,disabled-by-default-display.framedisplayed',
    })
    const sent = await send(socket, records)
    await page.waitForFunction(() => samples.at(-1)?.type === 'end' && samples.at(-1).draw != null)
    await wait(300) // Allow outstanding display feedback to arrive.
    const complete = once(client, 'Tracing.tracingComplete')
    await client.send('Tracing.end')
    const [trace] = await complete
    assert(!trace.dataLossOccurred, 'Incomplete Chrome trace')

    const probes = { before, after: await calibrate(page) }
    const clock = clockBounds(probes)
    await page.waitForFunction(() => document.getElementById('diagram').dataset.ready === 'true')
    const viewport = await page.evaluate(dimensions)
    const gpu = await page.evaluate(() => window.collectGpu())
    const received = await page.evaluate(() => window.samples)
    const samples = correlate(sent, received, presentations(events), clock.offset)
    const lost = samples.filter(r => r.foreground === false)
    if (lost.length)
      console.error(
        mode,
        topology,
        viewport,
        lost.length,
        'inactive draws',
        lost[0].inactive,
        lost[0].seq,
        lost.at(-1).seq,
      )
    assert(!lost.length, 'Viewer lost focus, fullscreen, effects or animation')
    const hz = (1000 * (workload.rounds - 1)) / (sent.at(-2).pub - sent[1].pub)
    const summary = {
      mode,
      hover,
      chrome: browser.version(),
      viewport,
      workload,
      navigateToConnectionMs,
      hz,
      clock,
      ...summarize(samples, gpu),
    }
    summary.missed = budget(summary)
    if (!headless && summary.missed.length) process.exitCode = 1
    if (directory) {
      await writeFile(
        join(directory, topology + '-' + mode + '.json'),
        JSON.stringify({ summary, probes, sent, samples, gpu }),
      )
    }
    console.log(JSON.stringify(summary))
  } finally {
    await browser.close()
    if (!headless) await wait(2100) // Let the fullscreen space close before launching a fresh browser.
    sockets.close()
    server.close()
  }
}

const matrix = [
  'clos',
  'fat-tree',
  'torus',
  'dragonfly',
  'wan',
  'xyz',
  'overlay',
  'abilene',
  'globe',
  'globe2000',
]
const workloads = process.env.WORKLOAD
  ? process.env.WORKLOAD.split(',').map(s => s.trim())
  : matrix.filter(name => name !== 'abilene' || recording)
for (const topology of workloads) assert(matrix.includes(topology), 'Unknown workload ' + topology)
const { FOREGROUND_ONLY, HEADLESS_ONLY } = process.env
assert(!(FOREGROUND_ONLY && HEADLESS_ONLY), 'Select only one browser mode')
if (process.argv[2]) await mkdir(process.argv[2], { recursive: true })
for (const headless of FOREGROUND_ONLY ? [false] : HEADLESS_ONLY ? [true] : [true, false]) {
  for (const topology of workloads) await measure(headless, topology, process.argv[2])
}
