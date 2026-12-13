import assert from 'node:assert/strict'
import { test } from 'node:test'
import { Decoder, WireError } from '../decoder.js'
import { connect } from '../source.js'
import { Store, reduceRows } from '../store.js'
import { windowStream, wide } from './window-fixture.js'

test('empty v2 has its own seed and confirms zero semantic rounds without inventing a window', () => {
  const s = new Store({ live: true })
  const decoder = new Decoder(r => s.accept(r))
  decoder.message(Buffer.concat(windowStream(1, undefined, true)))
  decoder.finish()
  assert.equal(s.end.rounds, 0n)
  assert.equal(s.current, null)
})

test('WINDOW file playback exposes full ranges, wide counts and no invented exact metrics', () => {
  const s = new Store()
  const decoder = new Decoder(r => s.accept(r))
  const file = Buffer.concat(windowStream())
  for (let i = 0; i < file.length; i++) decoder.push(file.subarray(i, i + 1))
  decoder.finish()
  assert.equal(s.length, 2)
  assert.equal(s.current.type, 'window')
  assert.equal(s.current.first, 0n)
  s.seek(1)
  assert.equal(s.breakBefore, 886n)
  assert.equal(s.committed, 4n)
  assert.equal(s.current.skipped, 2n)
  assert.equal(s.skipped, 2n)
  assert.equal(s.missing, 0n)
  assert.equal(s.end.events_total, wide + 3n)
  assert.deepEqual(s.current.rows[0], {
    completed_bytes: wide,
    wait: 1000n,
    waiting: 1n,
    in_service: 1,
    paused: 8,
  })
})

test('tentative windows confirm only on END and retract on INVALIDATE', () => {
  const [dict, a, b, end] = windowStream(1)
  for (const commit of [true, false]) {
    const s = new Store({ live: true, capacity: 1 })
    const decoder = new Decoder(r => s.accept(r))
    decoder.message(Buffer.concat([dict, a, b]))
    assert.equal(s.current.next, 5n)
    assert.equal(s.evicted, 1)
    assert.equal(s.committed, null)
    if (commit) {
      decoder.message(end)
      decoder.finish()
      assert.equal(s.committed, 4n)
    } else {
      const invalid = Buffer.from(end.subarray(0, 36))
      invalid[6] = 6
      invalid[7] = 1
      invalid.writeUInt32LE(36, 8)
      invalid.writeUInt32LE(2, 32)
      decoder.message(invalid)
      assert.equal(s.current, null)
      assert.equal(s.latest, null)
      assert.equal(s.skipped, 0n)
      assert.throws(() => decoder.finish(), { code: 'MissingEnd' })
    }
  }
})

test('file replay keeps raw provisional windows private until END', async () => {
  const visible = []
  await new Promise((resolve, reject) => {
    const { store } = connect(new Blob(windowStream(1)), {
      changed(r) {
        if (store.current) visible.push([r.type, store.current.first, store.committed])
      },
      done: resolve,
      error: reject,
    })
  })
  assert.deepEqual(visible, [['end', 0n, 4n]])
})

test('v2 rejects mixed streams and malformed windows even with recomputed digests', () => {
  function reject(parts) {
    const decoder = new Decoder()
    assert.throws(() => decoder.message(Buffer.concat(parts)), WireError)
  }
  for (const [index, offset, value] of [
    [0, 84, 1], [1, 4, 1], [1, 6, 2], [1, 8, 0], [2, 120, 99], [3, 4, 1], [3, 32, 2],
  ]) {
    const parts = windowStream()
    parts[index][offset] = value
    reject(parts)
  }
  // Stop at the bad sample. An unrelated END mismatch must not mask a missing check.
  for (const [frame, offset, value, width = 1] of [
    [1, 40, 2], // first sample must cover only the first round
    [1, 56, 115], [2, 57, 4], // wrong first horizon or too short for four rounds
    [2, 32, 2], [2, 40, 1], [2, 48, 0, 8], [2, 56, 0, 16], [2, 57, 10],
    [2, 72, 0, 16], [2, 72, 255, 16], [2, 88, 255, 16], // totals overflow
    [2, 104, 4], [2, 160, 2], [2, 162, 1], [2, 120 + 2 * 48 + 18, 2],
  ]) {
    const parts = windowStream(0, (bytes, seq) => {
      if (seq === frame) bytes.fill(value, offset, offset + width)
    })
    reject(parts.slice(0, frame + 1))
  }
  reject(windowStream(0, (bytes, seq) => {
    if (seq === 1) bytes.fill(255, 120, 136)
  }).slice(0, 3))
})

test('tier windows sum completed bytes, maximize both queues and OR service and pause', () => {
  const rows = [
    { completed_bytes: wide, wait: 900n, waiting: 1n, in_service: 0, paused: 8 },
    { completed_bytes: 99n, wait: 600n, waiting: 4n, in_service: 1, paused: 128 },
  ]
  assert.deepEqual(reduceRows(rows, [[0, 1]]), [
    { completed_bytes: wide + 99n, wait: 900n, waiting: 4n, in_service: 1, paused: 136 },
  ])
})
