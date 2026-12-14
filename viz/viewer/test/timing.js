import assert from 'node:assert/strict'

// CDP trace clocks are in µs. Each user mark gives the same instant in the
// viewer's performance.now() clock. Only cross-process deltas need calibration.
export function presentations(events) {
  const current = new Map()
  const marks = new Map()
  const displayed = new Set()
  const byTime = new Map()
  for (const e of events) {
    if (e.name === 'Display::FrameDisplayed') displayed.add(e.ts)
  }
  for (const { pid, tid, ts, name, ph, args } of events.sort((a, b) => a.ts - b.ts)) {
    const thread = pid + ':' + tid
    if (name === 'AnimationFrame') {
      if (ph === 'b') current.set(thread, { id: pid + ':' + args.id })
      if (ph === 'e') current.delete(thread)
    } else if (name === 'FunctionCall' && current.has(thread)) {
      const call = args.data
      if (call?.functionName === 'draw' && call.url?.endsWith('/main.js')) current.get(thread).draw = ts
    } else if (name.startsWith('dviz-') && current.has(thread)) {
      const tag = name.slice(5)
      const { id, draw } = current.get(thread)
      const start = args.data.startTime
      const drawStart = draw == null ? null : start - (ts - draw) / 1000
      marks.set(id, { seq: Number(tag.split(':')[0]), tag, ts, start, drawStart })
    } else if (name === 'AnimationFrame::Presentation' && displayed.has(ts)) {
      const mark = marks.get(pid + ':' + args.id)
      // Several submissions can share a single display refresh. Credit only
      // the newest visible seq, even when feedback events arrive out of order.
      if (mark && (!byTime.has(ts) || byTime.get(ts).seq < mark.seq)) {
        byTime.set(ts, { ...mark, frame: args.id, display: ts, present: mark.start + (ts - mark.ts) / 1000 })
      }
    }
  }
  return new Map([...byTime.values()].map(({ seq, ...timing }) => [seq, timing]))
}

// Bracket the peer stamp by host send/receipt in the tightest loopback
// exchange at each end of the trial. Allow 0.1 ms for each page clock read.
export function clockBounds(exchanges) {
  const bounds = probes => {
    const [send, peer, receive] = probes.reduce((a, b) => (a[2] - a[0] < b[2] - b[0] ? a : b))
    return [send - peer - 0.1, receive - peer + 0.1]
  }
  const before = bounds(exchanges.before)
  const after = bounds(exchanges.after)
  // Use the entire envelope of the two offsets to cover drift during the block.
  const offset = [Math.min(before[0], after[0]) - 0.1, Math.max(before[1], after[1]) + 0.1]
  return { before, after, offset }
}

const key = r => [r.seq, r.run, r.attempt, r.type, r.round].join(':')

export function correlate(sent, samples, frames, offset) {
  assert.equal(sent.length, samples.length, 'Missing same-trial records')
  return sent.map((publication, i) => {
    const sample = samples[i]
    const frame = frames.get(i)
    assert.equal(publication.seq, String(i), 'Out-of-order publication')
    assert.equal(publication.run, sent[0].run, 'Mixed trials')
    assert.equal(key(sample), key(publication), 'Receipt differs from publication')
    if (frame) assert.equal(frame.tag, key(publication), 'Presentation differs from publication')
    const sincePublish = stamp => {
      const [lo, hi] = offset.map(delta => stamp + delta - publication.pub)
      assert(hi >= 0, 'Clock bounds exclude publication')
      return [Math.max(0, lo), hi]
    }
    return {
      ...sample,
      ...frame,
      pub: publication.pub,
      transport: sincePublish(sample.rx),
      publishToPresent: frame && sincePublish(frame.present),
    }
  })
}

function stats(samples) {
  if (!samples.length) return null
  samples.sort((a, b) => a - b)
  const nearest = p => samples[Math.ceil(p * samples.length) - 1]
  return { p5: nearest(0.05), p50: nearest(0.5), p95: nearest(0.95), p99: nearest(0.99), max: samples.at(-1) }
}

// The measured Mac's physical panel. A scaled desktop may request more pixels.
export const panel = { width: 1728, height: 1117 }

export function budget({
  viewport,
  workload,
  decoded,
  shown,
  fps,
  frameMs,
  latencyMs,
  renderMs,
  decodeMs,
  gpu,
}) {
  const { width, height, dpr, canvas, buffer, fullscreen, flow, effects } = viewport
  const missed = []
  if (!fullscreen || !flow || !effects) missed.push('fullscreen with flow and effects')
  if (
    [width, height].some((n, i) => n * dpr !== canvas[i] || buffer[i] !== canvas[i]) ||
    buffer[0] < 2 * panel.width ||
    buffer[1] < 2 * panel.height
  )
    missed.push('native resolution')
  if (decoded !== workload.rounds) missed.push('all rounds decoded')
  // Also count fresh frames across the full 1 kHz feed, so a short burst cannot pass.
  if (fps < 60 || shown < (60 * workload.rounds) / 1000) missed.push('60 fresh FPS')
  if (frameMs.p5 > 16.7) missed.push('16.7 ms frame p5')
  if (latencyMs.p95 > 50) missed.push('50 ms latency p95')
  if (decodeMs.p95 > 10) missed.push('10 ms decode')
  if (renderMs.p95 > 40) missed.push('40 ms render')
  if (!gpu.fresh) missed.push('GPU timing')
  return missed
}

// A trace timestamp is calibrated against a rounded page mark and then
// compared to a second rounded performance.now() reading. Keep both raw
// stamps, allowing at most two 0.1 ms ticks of uncertainty in the split.
function drawStages(s) {
  if (s.drawStart == null || s.submitStart == null || s.submitEnd == null) return null
  assert(s.drawStart >= s.decoded - 0.2 && s.drawStart <= s.submitStart + 0.2, 'Inconsistent frame clock')
  const start = Math.max(s.decoded, Math.min(s.drawStart, s.submitStart))
  return {
    waitForDrawMs: start - s.decoded,
    prepareMs: s.submitStart - start,
    submitMs: s.submitEnd - s.submitStart,
    afterSubmitMs: s.draw - s.submitEnd,
    drawToPresentMs: s.present - s.draw,
  }
}

function distribution(rounds, frames) {
  const draws = rounds.filter(r => r.draw != null)
  const shown = draws.filter(r => r.present != null)
  const intervals = shown.slice(1).map((r, i) => (r.display - shown[i].display) / 1000)
  const fresh = shown.map(r => frames[r.gpuFrame]?.ms).filter(Number.isFinite)
  const stages = shown.map(drawStages).filter(Boolean)
  const bounded = field => ({
    lower: stats(shown.map(r => r[field][0])),
    upper: stats(shown.map(r => r[field][1])),
  })
  return {
    decoded: rounds.length,
    shown: shown.length,
    coalesced: rounds.length - draws.length,
    unconfirmedDraws: draws.length - shown.length,
    fps: intervals.length ? (1_000_000 * intervals.length) / (shown.at(-1).display - shown[0].display) : null,
    frameMs: stats(intervals),
    drawStages: {
      samples: stages.length,
      waitForDrawMs: stats(stages.map(s => s.waitForDrawMs)),
      prepareMs: stats(stages.map(s => s.prepareMs)),
      submitMs: stats(stages.map(s => s.submitMs)),
      afterSubmitMs: stats(stages.map(s => s.afterSubmitMs)),
      drawToPresentMs: stats(stages.map(s => s.drawToPresentMs)),
    },
    gpuSamples: fresh.length,
    gpuMs: stats(fresh),
    transportMs: bounded('transport'),
    publishToPresentMs: bounded('publishToPresent'),
    decodeMs: stats(shown.map(r => r.decoded - r.rx)),
    renderMs: stats(shown.map(r => r.present - r.decoded)),
    latencyMs: stats(shown.map(r => r.present - r.rx)),
  }
}

// The cold window starts on the writer clock before the first round is
// received. Keep unshown startup rounds and all outliers in the full gates.
function startup(dict, rounds, frames) {
  const shown = rounds.filter(r => r.present != null)
  const worst = shown.reduce((a, b) => (a.present - a.rx >= b.present - b.rx ? a : b))
  function describe(s) {
    if (!s) return null
    return {
      seq: s.seq,
      round: s.round,
      dictRxToPresentMs: s.present - dict.rx,
      firstPubToPresentMs: s.publishToPresent.map(t => t + (s.pub - rounds[0].pub)),
      latencyMs: s.present - s.rx,
      decodeMs: s.decoded - s.rx,
      ...drawStages(s),
      // GPU execution overlaps the above CPU and compositor intervals.
      gpuMs: frames[s.gpuFrame]?.ms ?? null,
    }
  }
  return {
    dictDecodeMs: dict.decoded - dict.rx,
    first: describe(shown[0]),
    firstSettled: describe(shown.find(s => s.settled)),
    worst: describe(worst),
  }
}

export function summarize(records, { frames = [], renderer, bits } = {}) {
  const end = records.at(-1)
  assert(end.type === 'end' && end.present != null, 'Missing END presentation feedback')
  const all = records.filter(r => r.type === 'round')
  const rounds = all.filter(r => r.attempt === end.attempt)
  const full = distribution(rounds, frames)
  assert(full.shown >= 2, 'Missing round presentation feedback')
  const dict = records.find(r => r.type === 'dict' && r.attempt === end.attempt)
  const split = rounds[0].pub + 1000
  const timed = frames.map(f => f.ms).filter(Number.isFinite)
  const disjoint = frames.filter(f => f.disjoint).length
  const invalid = frames.filter(f => f.invalid).length
  return {
    discardedRounds: all.length - rounds.length,
    ...full,
    startup: startup(dict, rounds, frames),
    cold: distribution(
      rounds.filter(r => r.pub < split),
      frames,
    ),
    steady: distribution(
      rounds.filter(r => r.pub >= split),
      frames,
    ),
    gpu: {
      renderer,
      bits,
      total: frames.length,
      disjoint,
      invalid,
      pending: frames.length - disjoint - invalid - timed.length,
      ms: stats(timed),
      fresh: full.gpuSamples,
      freshMs: full.gpuMs,
    },
    endMs: end.present - end.rx,
    endTransportMs: end.transport,
    endPaintMs: end.present - end.decoded,
    endPublishToConfirmMs: end.publishToPresent,
  }
}
