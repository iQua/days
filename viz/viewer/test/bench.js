import assert from 'node:assert/strict'
import { once } from 'node:events'
import { writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { setTimeout as wait } from 'node:timers/promises'
import { chromium } from 'playwright-core'
import { WebSocketServer } from 'ws'
import { serve } from '../server.js'
import { generate } from './generate.js'
import { clockBounds, correlate, presentations, summarize } from './timing.js'

const workload = { gpus: 2048, rounds: 6000, provisional: true }
const viewport = { width: 1280, height: 800 }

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

function instrument() {
  window.samples = []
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
    sample.foreground = document.visibilityState === 'visible' && document.hasFocus()
    performance.mark('dviz-' + [seq, run_id, attempt, type, round].join(':'))
  }
}

async function measure(headless, directory) {
  const mode = headless ? 'headless' : 'foreground'
  const records = generate(workload)
  const browser = await chromium.launch({ channel: 'chrome', headless })
  const server = await serve()
  const sockets = new WebSocketServer({ server })
  try {
    const page = await browser.newPage({ viewport })
    await page.addInitScript(instrument)
    const client = await page.context().newCDPSession(page)
    const events = []
    client.on('Tracing.dataCollected', ({ value }) => {
      for (const e of value) {
        if (
          ['AnimationFrame', 'AnimationFrame::Presentation', 'Display::FrameDisplayed'].includes(e.name) ||
          e.name.startsWith('dviz-')
        )
          events.push(e)
      }
    })
    const host = '127.0.0.1:' + server.address().port
    const connected = once(sockets, 'connection', { signal: AbortSignal.timeout(15000) })
    await page.goto('http://' + host + '/?source=ws://' + host)
    const [socket] = await connected
    await page.bringToFront()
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
    const received = await page.evaluate(() => window.samples)
    const samples = correlate(sent, received, presentations(events), clock.offset)
    assert(!samples.some(r => r.foreground === false), 'Viewer lost focus during measurement')
    const hz = (1000 * (workload.rounds - 1)) / (sent.at(-2).pub - sent[1].pub)
    const summary = { mode, chrome: browser.version(), viewport, workload, hz, clock, ...summarize(samples) }
    if (directory) {
      await writeFile(join(directory, mode + '.json'), JSON.stringify({ summary, probes, sent, samples }))
    }
    console.log(JSON.stringify(summary))
  } finally {
    await browser.close()
    sockets.close()
    server.close()
  }
}

for (const headless of [true, false]) await measure(headless, process.argv[2])
