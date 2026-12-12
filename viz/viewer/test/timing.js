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
      if (ph === 'b') current.set(thread, pid + ':' + args.id)
      if (ph === 'e') current.delete(thread)
    } else if (name.startsWith('dviz-') && current.has(thread)) {
      const tag = name.slice(5)
      marks.set(current.get(thread), { seq: Number(tag.split(':')[0]), tag, ts, start: args.data.startTime })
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

export function summarize(records, { frames = [], renderer, bits } = {}) {
  const end = records.at(-1)
  assert(end.type === 'end' && end.present != null, 'Missing END presentation feedback')
  const all = records.filter(r => r.type === 'round')
  const rounds = all.filter(r => r.attempt === end.attempt)
  const draws = rounds.filter(r => r.draw != null)
  const shown = draws.filter(r => r.present != null)
  assert(shown.length >= 2, 'Missing round presentation feedback')
  const intervals = shown.slice(1).map((r, i) => (r.display - shown[i].display) / 1000)
  const timed = frames.map(f => f.ms).filter(Number.isFinite)
  const fresh = shown.map(r => frames[r.gpuFrame]?.ms).filter(Number.isFinite)
  const disjoint = frames.filter(f => f.disjoint).length
  const invalid = frames.filter(f => f.invalid).length
  const bounded = field => ({
    lower: stats(shown.map(r => r[field][0])),
    upper: stats(shown.map(r => r[field][1])),
  })
  return {
    discardedRounds: all.length - rounds.length,
    decoded: rounds.length,
    shown: shown.length,
    coalesced: rounds.length - draws.length,
    unconfirmedDraws: draws.length - shown.length,
    fps: (1_000_000 * intervals.length) / (shown.at(-1).display - shown[0].display),
    frameMs: stats(intervals),
    gpu: {
      renderer,
      bits,
      total: frames.length,
      disjoint,
      invalid,
      pending: frames.length - disjoint - invalid - timed.length,
      ms: stats(timed),
      fresh: fresh.length,
      freshMs: stats(fresh),
    },
    transportMs: bounded('transport'),
    publishToPresentMs: bounded('publishToPresent'),
    decodeMs: stats(shown.map(r => r.decoded - r.rx)),
    renderMs: stats(shown.map(r => r.present - r.decoded)),
    latencyMs: stats(shown.map(r => r.present - r.rx)),
    endMs: end.present - end.rx,
    endTransportMs: end.transport,
    endPaintMs: end.present - end.decoded,
    endPublishToConfirmMs: end.publishToPresent,
  }
}
