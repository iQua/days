import assert from 'node:assert/strict'
import test from 'node:test'
import { installGpu } from './gpu.js'
import { budget, clockBounds, correlate, presentations, summarize } from './timing.js'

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

test('calibrate the draw callback to the same renderer frame and the page clock', () => {
  const base = { pid: 12, tid: 7, args: { id: 5 } }
  const draw = {
    name: 'FunctionCall',
    args: { data: { functionName: 'draw', url: 'http://localhost/main.js' } },
  }
  const frames = presentations([
    { ...base, name: 'AnimationFrame', ph: 'b', ts: 100000 },
    { ...base, ...draw, ts: 101000 },
    { ...base, ...draw, tid: 9, ts: 102000 },
    { ...base, name: 'dviz-42', ts: 132000, args: { data: { startTime: 500 } } },
    { ...base, name: 'AnimationFrame', ph: 'e', ts: 136000 },
    { ...base, name: 'AnimationFrame::Presentation', ts: 157000 },
    { name: 'Display::FrameDisplayed', ts: 157000 },
  ])
  assert.equal(frames.get(42).drawStart, 469)
  assert.equal(frames.get(42).present, 525)
})

test('startup includes leading unshown rounds and worker refinement, and cold outliers still count', () => {
  const published = [0, 8, 300, 999, 1000, 1200]
  const rounds = published.map((pub, i) => ({
    type: 'round',
    seq: i + 1,
    round: i,
    attempt: 0,
    pub: pub + 200,
    rx: pub + 5,
    decoded: pub + 6,
    transport: [4, 6],
    publishToPresent: [24, 26],
  }))
  function show(i, delay) {
    const s = rounds[i]
    const present = s.rx + delay
    Object.assign(s, {
      drawStart: s.decoded + 2,
      submitStart: s.decoded + 5,
      submitEnd: present - 11,
      draw: present - 10,
      present,
      display: present * 1000,
      gpuFrame: i,
      settled: i >= 4,
      publishToPresent: [delay + 4, delay + 6],
    })
  }
  show(2, 161)
  for (const i of [3, 4, 5]) show(i, 20)
  rounds[4].drawStart = rounds[4].decoded - 0.06 // Chrome clock rounding at the boundary.
  const data = [
    { type: 'dict', attempt: 0, rx: 2, decoded: 4 },
    ...rounds,
    { type: 'end', attempt: 0, rx: 1300, decoded: 1301, draw: 1302, present: 1330 },
  ]
  const result = summarize(data, { frames: published.map((_, i) => ({ ms: i + 1 })) })
  assert.equal(result.startup.dictDecodeMs, 2)
  assert.equal(result.startup.first.seq, 3)
  assert.equal(result.startup.first.dictRxToPresentMs, 464)
  assert.deepEqual(result.startup.first.firstPubToPresentMs, [465, 467])
  assert.equal(result.startup.firstSettled.seq, 5)
  assert.equal(result.startup.firstSettled.dictRxToPresentMs, 1023)
  assert.equal(result.startup.worst.seq, 3)
  assert.equal(result.startup.worst.decodeMs, 1)
  assert.equal(result.startup.worst.waitForDrawMs, 2)
  assert.equal(result.startup.worst.prepareMs, 3)
  assert.equal(result.startup.worst.submitMs, 144)
  assert.equal(result.startup.worst.afterSubmitMs, 1)
  assert.equal(result.startup.worst.drawToPresentMs, 10)
  assert.equal(result.startup.worst.gpuMs, 3)
  assert.equal(result.cold.decoded, 4)
  assert.equal(result.cold.shown, 2)
  assert.equal(result.cold.latencyMs.max, 161)
  assert.equal(result.steady.decoded, 2)
  assert.equal(result.steady.shown, 2)
  assert.equal(result.steady.latencyMs.p95, 20)
  assert.equal(result.steady.gpuMs.p50, 5)
  assert.equal(result.steady.frameMs.p5, 200)
  assert.equal(result.steady.drawStages.samples, 2)
  assert.equal(result.steady.drawStages.waitForDrawMs.p50, 0)
  assert.equal(result.steady.drawStages.prepareMs.p95, 5)
  assert.equal(result.steady.drawStages.submitMs.p95, 3)
  assert.equal(result.steady.drawStages.drawToPresentMs.p95, 10)
  assert.equal(result.cold.drawStages.submitMs.p95, 144)
  assert.equal(result.decoded, 6)
  assert.equal(result.shown, 4)
  assert.equal(result.latencyMs.p95, 161)
  assert.equal(result.frameMs.p5, 1)
  rounds[4].drawStart = rounds[4].decoded - 4
  assert.throws(() => summarize(data), /frame clock/)
})

test('a blank first second stays visible even when only settled rounds were drawn', () => {
  const data = [
    { type: 'dict', rx: 1, decoded: 4 },
    { type: 'round', pub: 0, rx: 2, decoded: 4 },
    { type: 'round', pub: 1100, rx: 1102, decoded: 1103, draw: 1105, present: 1125, display: 1125000 },
    { type: 'round', pub: 1110, rx: 1112, decoded: 1113, draw: 1115, present: 1135, display: 1135000 },
    { type: 'end', rx: 1200, decoded: 1201, draw: 1203, present: 1220 },
  ].map(r => ({ ...r, attempt: 0, transport: [1, 3], publishToPresent: [24, 26] }))
  const result = summarize(data)
  assert.equal(result.cold.decoded, 1)
  assert.equal(result.cold.shown, 0)
  assert.equal(result.cold.fps, null)
  assert.equal(result.cold.latencyMs, null)
  assert.equal(result.startup.firstSettled, null)
  assert.deepEqual(result.startup.first.firstPubToPresentMs, [1124, 1126])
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
  data.forEach((s, i) => {
    if (s.draw != null) s.gpuFrame = i
  })
  const frames = [95, 50, 6, 3, 4, 100, 2, 1, 98].map(ms => ({ ms }))
  frames.push({ disjoint: true }, { invalid: true }, {})
  const result = summarize(data, { frames })
  assert.equal(result.gpu.ms.p95, 100)
  assert.equal(result.gpu.disjoint, 1)
  assert.equal(result.gpu.invalid, 1)
  assert.equal(result.gpu.pending, 1)
  assert.equal(result.gpu.fresh, 3)
  assert.equal(result.gpu.freshMs.p95, 3)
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

test('native benchmark requires fresh updates over the feed and full-size flow rendering', () => {
  const viewport = {
    fullscreen: true,
    flow: true,
    effects: true,
    width: 1728,
    height: 1117,
    dpr: 2,
    buffer: [3456, 2234],
    canvas: [3456, 2234],
  }
  const summary = {
    viewport,
    workload: { rounds: 6000 },
    fps: 60,
    shown: 360,
    decoded: 6000,
    gpu: { fresh: 360 },
    frameMs: { p5: 16.7 },
    latencyMs: { p95: 50 },
    decodeMs: { p95: 10 },
    renderMs: { p95: 40 },
  }
  assert.deepEqual(budget(summary), [])
  for (const change of [
    { shown: 359 },
    { fps: 59 },
    { decoded: 5999 },
    { gpu: { fresh: 0 } },
    { frameMs: { p5: 16.701 } },
    { latencyMs: { p95: 50.001 } },
    { decodeMs: { p95: 11 } },
    { renderMs: { p95: 41 } },
  ])
    assert.equal(budget({ ...summary, ...change }).length, 1)
  for (const change of [
    { fullscreen: false },
    { flow: false },
    { effects: false },
    { dpr: 1 },
    { canvas: [1728, 1117] },
    { buffer: [3000, 2234] },
  ])
    assert.ok(budget({ ...summary, viewport: { ...viewport, ...change } }).length)
})

test('GPU timers never read unfinished queries, discard disjoint samples and stop at END', () => {
  const target = { samples: [] }
  const ext = { TIME_ELAPSED_EXT: 1, GPU_DISJOINT_EXT: 2, QUERY_COUNTER_BITS_EXT: 3 }
  let disjoint = false
  let ready = false
  let deleted = 0
  let elapsed = 2_500_000
  const gl = {
    getExtension: name => (name === 'EXT_disjoint_timer_query_webgl2' ? ext : null),
    getParameter: param => param === ext.GPU_DISJOINT_EXT && disjoint,
    getQuery: () => 64,
    createQuery: () => ({}),
    beginQuery: type => assert.equal(type, ext.TIME_ELAPSED_EXT),
    endQuery: type => assert.equal(type, ext.TIME_ELAPSED_EXT),
    deleteQuery: () => deleted++,
    QUERY_RESULT_AVAILABLE: 4,
    QUERY_RESULT: 5,
    getQueryParameter(_, param) {
      if (param === this.QUERY_RESULT_AVAILABLE) return ready
      assert.equal(param, this.QUERY_RESULT)
      assert.ok(ready && !disjoint)
      return elapsed
    },
  }
  installGpu(target)
  function frame() {
    target.onVizGpuBegin(gl)
    target.onVizGpuEnd()
  }
  frame() // No feed yet.
  target.samples.push({})
  frame()
  const sample = { type: 'round' }
  target.tagGpu(sample)
  assert.equal(sample.gpuFrame, 0)
  assert.deepEqual(target.collectGpu().frames, [{}])
  ready = true
  frame()
  ready = false
  frame()
  disjoint = true
  frame()
  disjoint = false
  ready = true
  elapsed = null
  frame()
  elapsed = 2_500_000
  target.tagGpu({ type: 'end' })
  frame()
  assert.deepEqual(target.collectGpu().frames, [
    { ms: 2.5 },
    { disjoint: true },
    { disjoint: true },
    { invalid: true },
    { ms: 2.5 },
  ])
  assert.equal(deleted, 5)
})

test('unavailable GPU timer leaves an empty log', () => {
  const target = { samples: [{}] }
  installGpu(target)
  target.onVizGpuBegin({ getExtension: () => null, getParameter: () => 'renderer' })
  target.onVizGpuEnd()
  assert.deepEqual(target.collectGpu(), { frames: [], renderer: 'renderer', bits: 0 })
})
