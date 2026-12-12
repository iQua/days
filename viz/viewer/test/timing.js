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
  samples.sort((a, b) => a - b)
  const nearest = p => samples[Math.ceil(p * samples.length) - 1]
  return { p5: nearest(0.05), p50: nearest(0.5), p95: nearest(0.95), p99: nearest(0.99), max: samples.at(-1) }
}

export function summarize(records) {
  const end = records.at(-1)
  assert(end.type === 'end' && end.present != null, 'Missing END presentation feedback')
  const all = records.filter(r => r.type === 'round')
  const rounds = all.filter(r => r.attempt === end.attempt)
  const draws = rounds.filter(r => r.draw != null)
  const shown = draws.filter(r => r.present != null)
  assert(shown.length >= 2, 'Missing round presentation feedback')
  const intervals = shown.slice(1).map((r, i) => (r.display - shown[i].display) / 1000)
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
