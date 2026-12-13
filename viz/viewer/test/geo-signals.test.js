import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import test from 'node:test'
import { Color, Group, Matrix4, Vector3 } from 'three'
import { Decoder } from '../decoder.js'
import { signalColors } from '../fabric.js'
import { network } from '../geometry.js'
import { equipment } from '../hardware.js'
import { layout } from '../layout.js'
import { manifest } from '../server.js'
import { projection } from '../store.js'
import { worldPlan } from '../world.js'
import { encodePlacement } from './generate.js'

// Extend only the dictionary. All pulse rounds, digests and END are original.
const pulse = readFileSync(new URL('../../golden/pulse.bin', import.meta.url))
const a = { name: 'A', lat: 0, lon: 0 }
const b = { name: 'B', lat: 0, lon: 10 }
const geo = encodePlacement({ system: 1, nodes: [a, b, a, b] })
assert.equal(pulse.readUInt32LE(8), 648)
const bytes = Buffer.concat([pulse.subarray(0, 648), geo, pulse.subarray(648)])
bytes.writeUInt32LE(722, 8)
assert.equal(bytes.length, 2218)
const records = []
const reader = new Decoder(r => records.push(r))
reader.push(bytes)
reader.finish()
const [dict] = records
const round = records.find(r => r.type === 'round' && r.round === 3n)
const plan = worldPlan(dict, projection(dict, false), layout(dict))
equipment(plan, dict, JSON.parse(readFileSync(manifest)).models)

function render(rows, expected) {
  const layer = new Group()
  layer.position.set(0, 0, -314)
  network(layer, dict, plan, {}).update(rows, round.h - round.f, null, 1 / 60, true)
  const events = layer.children.find(o => o.geometry?.type === 'OctahedronGeometry')
  assert.equal(events.count, expected.length)
  const matrices = expected.map((signal, i) => {
    const color = new Color()
    events.getColorAt(i, color)
    assert.equal(color.getHex(), new Color(signalColors[signal]).getHex())
    const m = new Matrix4()
    events.getMatrixAt(i, m)
    return m
  })
  const points = matrices.map(m => new Vector3().setFromMatrixPosition(m))
  assert.equal(new Set(matrices.map(m => m.elements.join())).size, events.count, JSON.stringify(points))
  return points
}

function checkPair(points, link, rx) {
  const edge = plan.edges[link]
  const socket = new Vector3(...edge.points.at(rx ? -1 : 0))
  const { matrix } = plan.devices[rx ? edge.target : edge.source]
  const up = new Vector3(0, 1, 0).transformDirection(matrix)
  const front = new Vector3(0, 0, 1).transformDirection(matrix)
  for (const p of points) {
    assert.ok(p.distanceTo(socket) < 0.09, 'both markers belong to the same directional socket')
    assert.ok(p.clone().sub(socket).dot(front) > 0, 'in front of the chassis')
  }
  const delta = points[0].clone().sub(points[1])
  assert.ok(Math.abs(delta.dot(up)) > 0.035, 'separated from the front')
  assert.ok(Math.abs(delta.dot(front)) > 0.035, 'separated from above')
}

test('geographic pulse round 3 shows both emitted commands on L0 and L3 with zero final masks', () => {
  for (const i of [0, 3]) assert.equal(round.rows[i].paused, 0)
  const points = render(round.rows, [2, 3, 1, 2, 3, 1])
  checkPair(points.slice(0, 2), 0, true)
  checkPair(points.slice(3, 5), 3, true)
})

test('ECN and received pause occupy separate slots at the transmitting socket', () => {
  const rows = round.rows.map((r, i) => (i === 3 ? { ...r, paused: 1 } : r))
  const points = render(rows, [2, 3, 1, 2, 3, 4, 1])
  checkPair([points[2], points[5]], 3, false)
})
