import assert from 'node:assert/strict'

// CDP trace clocks are in µs. Each user mark gives the same instant in the
// viewer's performance.now() clock, so no producer or host clock enters latency.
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
      if (ph === 'b') current.set(thread, args.id)
      if (ph === 'e') current.delete(thread)
    } else if (name.startsWith('dviz-') && current.has(thread)) {
      marks.set(current.get(thread), { seq: Number(name.slice(5)), ts, start: args.data.startTime })
    } else if (name === 'AnimationFrame::Presentation' && displayed.has(ts)) {
      const mark = marks.get(args.id)
      // Several submissions can share a single display refresh. Credit only
      // the newest visible seq, even when feedback events arrive out of order.
      if (mark && (!byTime.has(ts) || byTime.get(ts).seq < mark.seq)) {
        byTime.set(ts, { ...mark, frame: args.id, display: ts, present: mark.start + (ts - mark.ts) / 1000 })
      }
    }
  }
  return new Map([...byTime.values()].map(({ seq, ...timing }) => [seq, timing]))
}

function stats(samples) {
  samples.sort((a, b) => a - b)
  const nearest = p => samples[Math.ceil(p * samples.length) - 1]
  return { p5: nearest(0.05), p50: nearest(0.5), p95: nearest(0.95), p99: nearest(0.99), max: samples.at(-1) }
}

export function summarize(records) {
  const rounds = records.filter(r => r.type === 'round')
  const draws = rounds.filter(r => r.draw != null)
  const shown = draws.filter(r => r.present != null)
  const end = records.at(-1)
  assert(end.type === 'end' && end.present != null, 'Missing END presentation feedback')
  assert(shown.length >= 2, 'Missing round presentation feedback')
  const intervals = shown.slice(1).map((r, i) => (r.display - shown[i].display) / 1000)
  return {
    decoded: rounds.length,
    shown: shown.length,
    coalesced: rounds.length - draws.length,
    unconfirmedDraws: draws.length - shown.length,
    fps: (1_000_000 * intervals.length) / (shown.at(-1).display - shown[0].display),
    frameMs: stats(intervals),
    decodeMs: stats(shown.map(r => r.decoded - r.rx)),
    renderMs: stats(shown.map(r => r.present - r.decoded)),
    latencyMs: stats(shown.map(r => r.present - r.rx)),
    endMs: end.present - end.rx,
  }
}
