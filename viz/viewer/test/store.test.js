import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readFileSync } from 'node:fs'
import { Store, projection, reduceRows } from '../store.js'

const fixture = name =>
  JSON.parse(readFileSync(new URL('../../golden/' + name + '.json', import.meta.url)), (_, value) =>
    typeof value === 'string' && /^(\d+|0x[\da-f]+)$/.test(value) ? BigInt(value) : value,
  )

test('committed producer advances independently of playback and a frontier break is exact', () => {
  const [dict, a, b, c] = fixture('pulse')
  const s = new Store({ live: true })
  for (const r of [dict, a, b]) s.accept(r)
  assert.equal(s.current, b)
  assert.equal(s.breakBefore, 886n)
  s.seek(0)
  s.accept(c)
  assert.equal(s.current, a)
  assert.equal(s.committed, 2n)
  assert.equal(s.breakBefore, null)
  s.follow()
  assert.equal(s.current, c)
  assert.equal(s.breakBefore, 50n)
  assert.equal(s.end, null)
})

test('a missing span occupies one unknown slot, no phantom rounds or frontier gap', () => {
  const [dict, first, gap, snapshot, last, end] = fixture('recovery')
  const s = new Store()
  for (const r of [dict, first, gap]) s.accept(r)
  assert.equal(s.committed, 0n)
  s.accept(snapshot)
  assert.equal(s.committed, 3n)
  assert.equal(s.snapshot, snapshot)
  s.accept(last)
  s.accept(end)
  assert.equal(s.current, first)
  assert.equal(s.missing, 3n)
  assert.equal(s.length, 3)
  s.seek(1)
  assert.equal(s.current, gap)
  s.seek(2)
  assert.equal(s.current, last)
  assert.equal(s.breakBefore, null)
  assert.equal(s.end, end)
})

for (const provisional of [false, true]) {
  test('retract everything on invalidation and commit only winner, provisional=' + provisional, () => {
    const [d, a, invalidate, replacement, b, c, end] = fixture('retry')
    const s = new Store({ provisional, live: true })
    s.accept(d)
    s.accept(a)
    assert.equal(s.committed, null)
    assert.equal(s.current, provisional ? a : null)
    assert.equal(s.dict, provisional ? d : null)
    assert.equal(s.length, provisional ? 1 : 0)
    s.accept(invalidate)
    assert.equal(s.invalidated, invalidate)
    assert.equal(s.current, null)
    assert.equal(s.dict, null)
    assert.equal(s.length, 0)
    for (const r of [replacement, b, c]) s.accept(r)
    assert.equal(s.committed, null)
    assert.equal(s.end, null)
    s.accept(end)
    assert.equal(s.committed, 1n)
    assert.equal(s.dict, replacement)
    assert.equal(s.current, c)
    assert.equal(s.invalidated, invalidate)
    s.seek(0)
    assert.equal(s.current, b)
    assert.equal(s.end.events_total, 24n)
  })
}

test('unfinished tentative stream loses gauges, holes and cursor on disconnect', () => {
  const s = new Store({ provisional: true })
  for (const r of fixture('recovery').slice(0, -1)) s.accept({ ...r, flags: 1 })
  s.abort()
  assert.equal(s.dict, null)
  assert.equal(s.snapshot, null)
  assert.equal(s.missing, 0n)
  assert.equal(s.current, null)
  assert.equal(s.end, null)
})

test('history is bounded, and local eviction is distinct from a wire hole', () => {
  const s = new Store({ live: true, capacity: 2 })
  for (const r of fixture('pulse')) s.accept(r)
  assert.equal(s.length, 2)
  assert.equal(s.evicted, 3)
  assert.equal(s.current.round, 4n)
  assert.equal(s.missing, 0n)
  s.seek(0)
  assert.equal(s.current.round, 3n)
})

test('local groups use separate maxima, OR and independent command sums', () => {
  const [d] = fixture('pulse')
  const samples = [
    { busy: 10n, wait: 100n, marks: 0, xoff: 1, xon: 0, paused: 8 },
    { busy: 4n, wait: 600n, marks: 0, xoff: 1, xon: 1, paused: 128 },
    ...[0, 2, 1, 0].map(marks => ({ busy: 0n, wait: 0n, marks, xoff: 0, xon: 0, paused: 0 })),
  ]
  const [retry, winner] = fixture('retry')
  assert.deepEqual(reduceRows(samples, retry.groups)[0], winner.rows[0])
  assert.equal(reduceRows(samples, retry.groups)[1].marks, 3)
  assert.deepEqual(projection(d, false), [[0], [1], [2], [3], [4], [5]])
  assert.deepEqual(projection(d, true), [
    [0, 1],
    [2, 4],
    [3, 5],
  ])
  assert.equal(projection(retry, false), retry.groups)
})
