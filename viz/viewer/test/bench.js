import assert from 'node:assert/strict'
import { once } from 'node:events'
import { writeFile } from 'node:fs/promises'
import { join } from 'node:path'
import { setTimeout as wait } from 'node:timers/promises'
import { chromium } from 'playwright-core'
import { WebSocketServer } from 'ws'
import { serve } from '../server.js'
import { generate } from './generate.js'
import { presentations, summarize } from './timing.js'

const workload = { gpus: 2048, rounds: 6000, provisional: true }
const viewport = { width: 1280, height: 800 }

async function send(socket, records) {
  // One record per message. Pace to absolute 1 ms deadlines to avoid timer drift.
  const sent = []
  const start = performance.now()
  for (const [i, bytes] of records.entries()) {
    const due = start + i
    while (performance.now() < due) await wait(1)
    sent.push(performance.now() - start)
    socket.send(bytes)
  }
  socket.close()
  return sent
}

function instrument() {
  window.samples = []
  window.onVizRecord = ({ type, seq, round, run_id, attempt }, rx, decoded) => {
    samples[seq] = {
      type,
      seq: Number(seq),
      round: round?.toString(),
      run: String(run_id),
      attempt,
      rx,
      decoded,
    }
  }
  window.onVizFrame = ({ seq }, draw) => {
    const sample = samples[seq]
    if (sample.draw != null) return
    sample.draw = draw
    sample.foreground = document.visibilityState === 'visible' && document.hasFocus()
    performance.mark('dviz-' + seq)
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
    await page.goto('http://' + host + '/?source=ws://' + host + '&provisional=1')
    const [socket] = await connected
    await page.bringToFront()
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

    const samples = await page.evaluate(() => window.samples)
    assert.equal(samples.length, records.length)
    for (const [seq, timing] of presentations(events)) Object.assign(samples[seq], timing)
    assert(!samples.some(r => r.foreground === false), 'Viewer lost focus during measurement')
    const hz = (1000 * (workload.rounds - 1)) / (sent.at(-2) - sent[1])
    const summary = { mode, chrome: browser.version(), viewport, workload, hz, ...summarize(samples) }
    if (directory) {
      await writeFile(join(directory, mode + '.json'), JSON.stringify({ summary, sent, samples }))
    }
    console.log(JSON.stringify(summary))
  } finally {
    await browser.close()
    sockets.close()
    server.close()
  }
}

for (const headless of [true, false]) await measure(headless, process.argv[2])
