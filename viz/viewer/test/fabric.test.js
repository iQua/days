import test from 'node:test'
import assert from 'node:assert/strict'
import { Decoder } from '../decoder.js'
import { generate } from './generate.js'
import { layout } from '../layout.js'
import { paths, focusFor, pointAt } from '../fabric.js'

function fixture(options) {
  let d
  new Decoder(r => {
    d = r
  }).push(generate(options)[0])
  const groups = d.mode ? d.groups : d.links.map((_, i) => [i])
  return { d, groups, edges: paths(d, groups, layout(d)) }
}

test('one peak gauge per aggregate, neutral branches and a linear geometry budget', () => {
  for (const opts of [{ gpus: 2048 }, { topology: 'overlay' }]) {
    const { d, groups, edges } = fixture(opts)
    assert.equal(edges.filter(e => e.peak).length, groups.filter(g => g.length > 1).length)
    assert.equal(edges.filter(e => !e.peak).length, d.n_links)
    assert.ok(edges.every(e => e.peak || e.neutral === groups[e.row].length > 1))
    assert.ok(edges.reduce((n, e) => n + e.points.length, 0) <= 4 * (d.n_links + groups.length))
    const selected = focusFor(d, groups, { type: 'row', index: 0 })
    assert.deepEqual([...selected.links], groups[0])
  }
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

test('a mixed geographic peak gauge stays above the globe, including its middle', () => {
  const { d } = fixture({ topology: 'wan' })
  const g = [d.links.map((l, i) => i)]
  const meter = paths(d, g, layout(d)).find(e => e.peak)
  assert.ok([0, 0.5, 1].every(t => Math.hypot(...pointAt(meter.points, t)) > 100))
})
