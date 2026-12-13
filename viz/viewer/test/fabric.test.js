import test from 'node:test'
import assert from 'node:assert/strict'
import { Decoder } from '../decoder.js'
import { generate } from './generate.js'
import { worldPlan } from '../world.js'
import { layout } from '../layout.js'
import { paths, focusFor, pointAt, firstForwardRoute } from '../fabric.js'

function fixture(options) {
  let d
  new Decoder(r => {
    d = r
  }).push(generate(options)[0])
  const groups = d.mode ? d.groups : d.links.map((_, i) => [i])
  return { d, groups, edges: paths(d, groups, layout(d)) }
}

test('Clos keeps one peak gauge per fan and neutral physical branches', () => {
  const { d, groups, edges: cables } = fixture({ gpus: 2048 })
  assert.equal(cables.length, d.n_links)
  assert.ok(cables.reduce((n, e) => n + e.points.length, 0) <= 4 * (d.n_links + groups.length))
  const { edges } = worldPlan(d, groups, layout(d))
  assert.equal(edges.filter(e => e.peak).length, groups.filter(g => g.length > 1).length)
  assert.equal(edges.filter(e => !e.peak).length, d.n_links)
  assert.ok(edges.every(e => e.peak || e.neutral === groups[e.row].length > 1))
})

test('key 3 skips empty forward paths and preserves the wire route index', () => {
  const empty = { forward: [], reverse: [2] }
  const route = { forward: [0], reverse: [] }
  assert.deepEqual(firstForwardRoute([empty, route, route]), { type: 'route', index: 1 })
  assert.deepEqual(firstForwardRoute([route]), { type: 'route', index: 0 })
})

test('key 3 has no target without a forward path', () => {
  assert.equal(firstForwardRoute([{ forward: [], reverse: [1] }]), null)
  assert.equal(firstForwardRoute([]), null)
  assert.equal(firstForwardRoute(), null)
})

test('individual route isolation follows wire ordinals and never bridges the dateline', () => {
  const { d, groups } = fixture({ topology: 'wan' })
  const edges = paths(d, groups, layout(d, { map: true }))
  const selected = focusFor(d, groups, { type: 'route', index: 0 })
  assert.deepEqual([...selected.links], d.routes[0].forward)
  for (const e of edges) {
    assert.ok(pointAt(e.points, 0.5).every(Number.isFinite))
    for (let i = 1; i < e.points.length; i++) assert.ok(Math.abs(e.points[i][0] - e.points[i - 1][0]) < 101)
  }
})

test('node selection keeps only incident links, including a co-located peer', () => {
  const { d, groups } = fixture({ gpus: 4 })
  const s = focusFor(d, groups, { type: 'node', index: 0 })
  assert.ok(s.nodes.has(0))
  assert.ok(s.links.size > 0)
  for (const i of s.links) {
    const l = d.links[i]
    assert.ok(d.lps[l.sender].hw === 0 || l.to === 0)
  }
})

for (const topology of ['overlay', 'globe', 'globe2000']) {
  test(topology + ' keeps mixed groups selectable with no detached strips or inferred activity', () => {
    const { d, groups, edges } = fixture({ topology, rounds: 1 })
    assert.equal(edges.length, d.n_links)
    assert.equal(new Set(edges.map(e => e.index)).size, d.n_links)
    assert.ok(edges.every(e => !e.peak && e.neutral === groups[e.row].length > 1))
    assert.equal(edges.filter(e => !e.neutral).length, groups.filter(g => g.length === 1).length)
    const index = groups.findIndex(g => g.length > 1)
    const selected = focusFor(d, groups, { type: 'row', index })
    assert.deepEqual([...selected.links], groups[index])
    if (topology === 'overlay') assert.ok(edges.every(e => e.points.length === 2))
  })
}
