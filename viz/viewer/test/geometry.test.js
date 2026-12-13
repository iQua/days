import assert from 'node:assert/strict'
import test from 'node:test'
import * as T from 'three'
import { network } from '../geometry.js'
import { project } from '../layout.js'
import { worldPlan } from '../world.js'

test('a hidden pair cannot expose a detached crown, including when selected', () => {
  const positions = [project(0, 0), project(0, 35), project(40, 68), project(-40, 68)]
  const d = {
    lps: positions.map((_, hw) => ({ hw })),
    hardware: positions.map(() => ({ kind: 1 })),
    n_links: 4,
    links: [
      [0, 1],
      [2, 3],
      [0, 2],
      [0, 3],
    ].map(([sender, to]) => ({ sender, to })),
    groups: [[0], [1], [2, 3]],
  }
  const plan = worldPlan(d, d.groups, { kind: 'globe', positions })
  const layer = new T.Group()
  const graphic = network(layer, d, plan, {})
  const state = layer.children[0].geometry.attributes.state
  const selected = { links: new Set([1]) }
  graphic.highlight(selected)
  const tube = layer.children.find(o => o.isGroup).children[0]
  const events = layer.children.find(o => o.geometry?.type === 'OctahedronGeometry')
  function frame() {
    const rows = d.groups.map(() => ({ busy: 5n, wait: 0n, marks: 1, xoff: 1, xon: 1, paused: 1 }))
    graphic.update(rows, 10n, selected, 1 / 60, true)
  }
  const [front, hidden, crossing] = plan.edges
  layer.position.set(0, 0, -314)
  frame()
  assert.ok(hidden.points.some(p => p[2] * 314 > 10000)) // The crown would be visible.
  assert.equal(hidden.visible, false)
  assert.equal(tube.visible, false)
  assert.equal(state.getY(hidden.offset), 0)
  assert.equal(state.getX(front.offset), 0.5)
  assert.ok(state.getY(front.offset) > 0)
  assert.ok(state.getY(crossing.offset) > 0)
  assert.equal(state.getX(crossing.offset), 0, 'a neutral branch has no individual busy time')
  assert.equal(events.count, 4, 'only the near-side singleton has two visible owners')
  const event = new T.Matrix4()
  for (let i = 0; i < 4; i++) {
    events.getMatrixAt(i, event)
    const position = new T.Vector3().setFromMatrixPosition(event)
    const owner = positions[i === 1 || i === 2 ? front.target : front.source]
    assert.ok(position.angleTo(new T.Vector3(...owner)) < 1e-6)
  }
  layer.position.set(-314, 0, 0)
  frame()
  assert.equal(hidden.visible, true)
  assert.equal(tube.visible, true)
  assert.equal(state.getY(hidden.offset), 1)
  assert.equal(events.count, 6, 'one transmitter is now hidden and its two events follow it')
})

test('a singleton GPU path is animated, while bundled GPU lanes stay neutral', () => {
  const layer = new T.Group()
  const edges = [false, true].map((neutral, index) => ({
    index,
    row: index,
    points: [
      [0, 0, 0],
      [1, 1, 1],
    ],
    gpu: true,
    neutral,
    lane: 0,
  }))
  const g = network(layer, {}, { edges }, {})
  const prop = layer.children[0].geometry.attributes.prop
  assert.equal(prop.getW(0), 0)
  assert.equal(prop.getW(1), -2)
})
