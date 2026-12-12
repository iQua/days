import assert from 'node:assert/strict'
import test from 'node:test'
import { presentations, summarize } from './timing.js'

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
  for (const ts of [7000, 9000]) events.push({ name: 'Display::FrameDisplayed', ts })
  const result = presentations(events.reverse())
  assert.deepEqual([...result.keys()], [2, 4])
  assert.equal(result.get(2).present, 16.8)
  assert.equal(result.get(4).present, 18.8)
})

test('measure fresh round intervals and matched latencies, with END confirmed separately', () => {
  const data = [
    { type: 'dict' },
    { type: 'round', rx: 0, decoded: 1, draw: 2, present: 5.05, display: 5000 },
    { type: 'round', rx: 1, decoded: 2 },
    { type: 'round', rx: 3, decoded: 4, draw: 5 },
    { type: 'round', rx: 12, decoded: 14, draw: 15, present: 25, display: 25000 },
    { type: 'round', rx: 30, decoded: 32, draw: 35, present: 35, display: 35000 },
    { type: 'end', rx: 50, decoded: 55, draw: 56, present: 175 },
  ]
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
  assert.throws(() => summarize(data.slice(0, -1)), /END/)
})
