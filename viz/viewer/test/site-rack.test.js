import assert from 'node:assert/strict'
import test from 'node:test'
import { Color, Group, Matrix4, Object3D, Vector3 } from 'three'
import { Decoder } from '../decoder.js'
import { signalColors, colors } from '../fabric.js'
import { network } from '../geometry.js'
import { installSites } from '../sites.js'
import { generate } from './generate.js'
import { landingRig } from './landing-rig.js'

function setup(topology) {
  let dict
  new Decoder(d => (dict = d)).message(generate({ topology, rounds: 1 })[0])
  return { dict, ...landingRig(dict) }
}

test('site server and router sit on separate rails with flush front sockets and a clear view', () => {
  const { plan, views } = setup('abilene')
  for (const site of plan.sites) {
    const local = site.frame.clone().invert()
    const router = new Vector3(...site.ports[0].points[0]).applyMatrix4(local)
    const server = new Vector3(...site.access[0].points[0]).applyMatrix4(local)
    assert.ok(router.y - server.y > 0.25)
    assert.ok(Math.abs(router.z - server.z) < 1e-6)
    for (const i of site.members) {
      const { eye } = views.node(i)
      assert.ok(eye.applyMatrix4(local).z > router.z)
    }
  }
})

test('socket LEDs follow individual directions, preserve simultaneous commands and clear on gaps', () => {
  const { plan, dict } = setup('abilene')
  const site = plan.sites[0]
  const layer = new Group()
  const update = installSites(layer, dict, plan, () => new Object3D())
  const tx = site.ports[0]
  const rx = site.access[0]
  const eye = new Vector3(0, 1, 2).applyMatrix4(site.frame)
  const rows = dict.links.map(() => ({ busy: 0n, wait: 0n }))
  rows[tx.row] = { busy: 10n, wait: 100n, marks: 1, paused: 8 }
  rows[rx.row] = { busy: 5n, wait: 0n, xoff: 1, xon: 1 }
  update(eye, rows, 10n)
  const lights = layer.getObjectByName('Socket LEDs')
  assert.ok(lights)
  const hits = new Set()
  for (let i = 0; i < lights.count; i++) {
    const matrix = new Matrix4()
    lights.getMatrixAt(i, matrix)
    const p = new Vector3().setFromMatrixPosition(matrix).applyMatrix4(site.frame)
    const item = lights.userData.items[i]
    assert.equal(item.type, 'link')
    const color = new Color()
    lights.getColorAt(i, color)
    if (p.distanceTo(new Vector3(...tx.points[0])) < 0.09) hits.add(item.index + '/' + color.getHexString())
  }
  for (const [edge, tint] of [
    [tx, colors[4]],
    [tx, signalColors[1]],
    [tx, signalColors[4]],
    [rx, signalColors[2]],
    [rx, signalColors[3]],
  ])
    assert.ok(hits.has(edge.index + '/' + tint.slice(1)), tint)
  update(eye, null, null)
  assert.equal(lights.count, 0)
})

test('Atlanta round 62 meter widths preserve even the 33 ns busy interval', () => {
  const { plan, dict } = setup('abilene')
  const site = plan.sites.find(s => dict.placement.nodes[s.index].name === 'Atlanta')
  let panel
  const update = installSites(new Group(), dict, plan, (group, position, name) => {
    if (name === 'L42') panel = group
    return new Object3D()
  })
  // Fixed Scalar readings keep this regression independent of the private recording.
  const span = 1_317_537n
  const rows = dict.links.map(() => ({ busy: 0n, wait: 0n }))
  const busy = [35_200n, 33n, 1_930n, 8_751n]
  busy.forEach((ns, i) => (rows[42 + i].busy = ns))
  update(new Vector3(0, 1, 2).applyMatrix4(site.frame), rows, span)
  const bars = panel.children.find(m => m.userData.items?.[0]?.panel)
  const track = new Matrix4()
  const fill = new Matrix4()
  busy.forEach((ns, i) => {
    const index = bars.userData.items.findIndex(item => item.index === 42 + i)
    assert.ok(index >= 0)
    bars.getMatrixAt(index, track)
    bars.getMatrixAt(index + 1, fill)
    const ratio = fill.elements[0] / track.elements[0]
    assert.ok(Math.abs(ratio - Number(ns) / Number(span)) < 1e-8, `L${42 + i} drew ${ratio}`)
  })
})

test('aggregate peaks never light a physical site socket', () => {
  const { plan, dict } = setup('globe')
  const layer = new Group()
  const update = installSites(layer, dict, plan, () => new Object3D())
  const rows = dict.groups.map(() => ({ busy: 1n, wait: 1n, marks: 1, paused: 8, xoff: 1, xon: 1 }))
  update(new Vector3(0, 1, 2).applyMatrix4(plan.sites[0].frame), rows, 1n)
  const lights = layer.getObjectByName('Socket LEDs')
  assert.ok(lights?.count)
  for (const { row } of lights.userData.items.slice(0, lights.count)) assert.equal(dict.groups[row].length, 1)
})

test('shared socket directions keep their individual meters without conflicting lamps', () => {
  const { plan, dict } = setup('abilene')
  const site = plan.sites[0]
  const [a, b] = site.ports.filter(e => !e.local)
  // More peers than available cages causes the port allocator to wrap.
  b.tx = a.tx
  b.points[0] = a.points[0]
  const layer = new Group()
  const update = installSites(layer, dict, plan, () => new Object3D())
  const rows = dict.links.map(() => ({ busy: 0n, wait: 0n }))
  update(new Vector3(0, 1, 2).applyMatrix4(site.frame), rows, 10n)
  const lamps = layer.getObjectByName('Socket LEDs')
  for (const e of [a, b]) {
    assert.ok(!lamps.userData.items.some(i => i.index === e.index))
    assert.ok(lamps.parent.children.some(m => m.userData.items?.some(i => i?.panel && i.index === e.index)))
  }
})

test('socket leads fade with each rack while the geographic arc and selected path stay visible', () => {
  const { plan, dict } = setup('abilene')
  const layer = new Group()
  const graphic = network(layer, dict, plan, {})
  const state = layer.children.find(m => m.userData.edges).geometry.attributes.state
  const edge = plan.edges.find(e => !e.local)
  const source = plan.owners[edge.source]
  const target = plan.owners[edge.target]
  layer.position.set(...source.position).multiplyScalar(-3)
  const first = edge.offset
  const last = first + edge.points.length - 2
  source.coverage = 0
  target.coverage = 0.5
  graphic.update(null, 1n, null, 0, false)
  assert.equal(state.getY(first), 0)
  assert.equal(state.getY(first + 2), 0)
  assert.equal(state.getY(first + 3), 1)
  assert.equal(state.getY(last - 3), 1)
  assert.equal(state.getY(last), 0.5)
  graphic.update(null, 1n, { links: new Set([edge.index]) }, 0, false)
  assert.equal(state.getY(first), 1)
  assert.equal(state.getY(last), 1)
})
