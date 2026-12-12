import assert from 'node:assert/strict'
import test from 'node:test'
import { clockBounds, correlate, presentations, summarize } from './timing.js'

test('join marks by renderer frame ID, require display feedback and keep the newest tag per present', () => {
  const events = []
  for (let i = 1; i <= 4; i++) {
    const ts = i * 1000
    const frame = { pid: 1, tid: 2, name: 'AnimationFrame', args: { id: i } }
    events.push(
      { ...frame, ph: 'b', ts },
      { ...frame, pid: 3, ph: 'b', ts: ts + 1, args: { id: 9 } },
      { ...frame, name: 'dviz-' + i, ts: ts + 200, args: { data: { startTime: 10 + i } } },
      { ...frame, ph: 'e', ts: ts + 400 },
      { ...frame, name: 'AnimationFrame::Presentation', ts: [0, 7000, 7000, 8000, 9000][i] },
    )
  }
  // A different renderer reuses ID 4 before feedback for the first one.
  events.push(
    { pid: 3, tid: 2, name: 'AnimationFrame', ph: 'b', ts: 5000, args: { id: 4 } },
    { pid: 3, tid: 2, name: 'dviz-99', ts: 5100, args: { data: { startTime: 28 } } },
  )
  for (const ts of [7000, 9000]) events.push({ name: 'Display::FrameDisplayed', ts })
  const result = presentations(events.reverse())
  assert.deepEqual([...result.keys()], [2, 4])
  assert.equal(result.get(2).present, 16.8)
  assert.equal(result.get(4).present, 18.8)
})

test('measure fresh round intervals and matched latencies, with END confirmed separately', () => {
  const data = [
    { type: 'round', attempt: 0, rx: 0, decoded: 1, draw: 2, present: 400, display: 400000 },
    { type: 'invalidate', attempt: 0 },
    { type: 'dict' },
    { type: 'round', rx: 0, decoded: 1, draw: 2, present: 5.05, display: 5000 },
    { type: 'round', rx: 1, decoded: 2 },
    { type: 'round', rx: 3, decoded: 4, draw: 5 },
    { type: 'round', rx: 12, decoded: 14, draw: 15, present: 25, display: 25000 },
    { type: 'round', rx: 30, decoded: 32, draw: 35, present: 35, display: 35000 },
    { type: 'end', rx: 50, decoded: 55, draw: 56, present: 175 },
  ].map(r => ({ attempt: 1, transport: [0, 2], publishToPresent: [2, 4], ...r }))
  const result = summarize(data)
  assert.equal(result.shown, 3)
  assert.equal(result.coalesced, 1)
  assert.equal(result.unconfirmedDraws, 1)
  assert.equal(result.frameMs.p5, 10)
  assert.equal(result.frameMs.p95, 20)
  assert.equal(result.latencyMs.p50, 5.05)
  assert.equal(result.latencyMs.p99, 13)
  assert.equal(result.decodeMs.p95, 2)
  assert.equal(result.renderMs.p95, 11)
  assert.equal(result.endMs, 125)
  assert.equal(result.discardedRounds, 1)
  assert.equal(result.transportMs.upper.p95, 2)
  assert.equal(result.publishToPresentMs.lower.p95, 2)
  assert.deepEqual(result.endPublishToConfirmMs, [2, 4])
  assert.throws(() => summarize(data.slice(0, -1)), /END/)
})

test('calibration includes both loopback windows, drift and browser clock rounding', () => {
  const clock = clockBounds({
    before: [
      [1, 0, 3],
      [10, 9, 11],
    ],
    after: [
      [21, 19, 25],
      [30, 28, 31],
    ],
  })
  assert.deepEqual(clock.before, [0.9, 2.1])
  assert.deepEqual(clock.after, [1.9, 3.1])
  assert.ok(clock.offset[0] <= 0.8 && clock.offset[1] >= 3.2)
})

test('publisher, receipt and displayed identity must agree, including END and full width IDs', () => {
  const run = '18446744073709551615'
  const sent = [
    { type: 'round', seq: '0', run, attempt: 1, round: '0', pub: 11 },
    { type: 'end', seq: '1', run, attempt: 1, round: null, pub: 20 },
  ]
  const samples = sent.map(({ pub, ...s }) => ({ ...s, rx: pub - 9, draw: pub - 8 }))
  const frames = new Map([
    [0, { tag: '0:' + run + ':1:round:0', present: 5 }],
    [1, { tag: '1:' + run + ':1:end:', present: 15 }],
  ])
  const rows = correlate(sent, samples, frames, [9, 11])
  assert.deepEqual(rows[0].transport, [0, 2])
  assert.deepEqual(rows[0].publishToPresent, [3, 5])
  assert.deepEqual(rows[1].publishToPresent, [4, 6])
  for (const wrong of [
    { run: '18446744073709551614' },
    { attempt: 0 },
    { round: '1' },
    { seq: '1' },
    { type: 'gap' },
  ]) {
    assert.throws(() => correlate([{ ...sent[0], ...wrong }, sent[1]], samples, frames, [9, 11]))
  }
  assert.throws(() => correlate(sent.slice(1), samples, frames, [9, 11]))
  frames.get(0).tag = '0:' + run + ':0:round:0'
  assert.throws(() => correlate(sent, samples, frames, [9, 11]))
})
