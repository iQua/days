import assert from 'node:assert/strict'
import { test } from 'node:test'
import { readFile } from 'node:fs/promises'
import { Group, Vector3 } from 'three'
import { installPlatforms } from '../assets.js'
import { manifest, recording } from '../server.js'
import { equipment, detailLevels, activity } from '../hardware.js'
import { Decoder } from '../decoder.js'
import { layout } from '../layout.js'
import { projection } from '../store.js'
import { worldPlan, signalSites } from '../world.js'
import { generate } from './generate.js'

const { models } = JSON.parse(await readFile(manifest))
function build(topology) {
  let d
  new Decoder(r => (d = r)).message(generate({ topology, slice: topology === 'clos', rounds: 1 })[0])
  const plan = worldPlan(d, projection(d, false), layout(d))
  return { plan, fleet: equipment(plan, d, models) }
}

test('LOD fades conserve coverage, draw at most two meshes per device and bound distant detail', () => {
  for (let pixels = 0; pixels < 1200; pixels += 0.5) {
    const levels = detailLevels(pixels)
    assert.ok(levels.length <= 2)
    assert.equal(levels[0].low, 0)
    assert.equal(levels.at(-1).high, 1)
    if (levels.length === 2) assert.equal(levels[0].high, levels[1].low)
    if (pixels <= 65)
      assert.deepEqual(
        levels.map(l => l.level),
        [2],
      )
    if (pixels >= 500)
      assert.deepEqual(
        levels.map(l => l.level),
        [0],
      )
  }
  for (const model of Object.values(models)) {
    assert.ok(model.lods[2].triangles <= 96)
    assert.ok(model.lods[2].primitives <= 3)
  }
})

test('link endpoints use the exact directional GLB socket, including co-located hardware and fan-outs', () => {
  for (const topology of ['clos', 'torus', 'dragonfly', 'xyz', 'abilene', 'globe2000']) {
    const { fleet, plan } = build(topology)
    const owners = new Map(fleet.filter(f => f.hw != null).map(f => [f.hw, f]))
    assert.equal(owners.size, plan.positions.length)
    for (const e of plan.edges) {
      if (e.peak) continue
      for (const [hw, port, dir, point] of [
        [e.source, e.tx, 'egress', e.points[0]],
        [e.target, e.rx, 'ingress', e.points.at(-1)],
      ]) {
        const { matrix, id } = owners.get(hw)
        const name = 'port_' + String(port).padStart(2, '0') + '_' + dir
        const anchor = models[id].anchors[name]
        assert.ok(anchor, topology + ' ' + id + ' ' + name)
        const expected = new Vector3(...anchor).applyMatrix4(matrix)
        assert.deepEqual(point, expected.toArray())
      }
    }
    if (topology === 'clos') {
      assert.equal(fleet.filter(f => f.id === 'rack').length, 256 + 16 + 8)
      assert.equal(fleet.filter(f => f.id === 'gpu').length, 2048)
      assert.equal(owners.get(2048).fanout, 8)
      assert.equal(owners.get(2064).fanout, 1)
    }
  }
})
test('per-device light uses only measured outgoing ports and clears without a sample', () => {
  const { fleet } = build('clos')
  const leaf = fleet.find(f => f.hw === 2048)
  const rows = Array.from({ length: 96 }, () => ({ busy: 99n }))
  assert.equal(leaf.rows.length, 1)
  rows[leaf.rows[0]].busy = 15n
  assert.equal(activity(leaf, rows, 100n), 0.15)
  assert.equal(activity(leaf, null), 0)
  assert.equal(
    activity(
      fleet.find(f => f.hw === 0),
      rows,
      100n,
    ),
    0,
  )
})
test('private real recording is served under a fixed name outside the source tree when present', async t => {
  if (!recording) return t.skip('no external Abilene recording configured')
  const { serve } = await import('../server.js')
  const server = await serve()
  t.after(() => server.close())
  const res = await fetch('http://127.0.0.1:' + server.address().port + '/recordings/abilene.dvz')
  assert.ok(res.ok)
  const bytes = Buffer.from(await res.arrayBuffer())
  assert.deepEqual(bytes, await readFile(recording))
  const records = []
  const reader = new Decoder(r => records.push(r))
  reader.push(bytes)
  reader.finish()
  assert.equal(records[0].backend, 1)
  assert.equal(records[0].placement.system, 1)
  assert.equal(records.at(-1).type, 'end')
})
test('long torus paths sweep around the central opening rather than cutting through it', () => {
  const { plan } = build('torus')
  for (const e of plan.edges) {
    const a = new Vector3(...plan.positions[e.source]),
      b = new Vector3(...plan.positions[e.target])
    if (a.distanceTo(b) < 60) continue
    assert.ok(e.points.length >= 8)
    assert.ok(e.points.every(p => new Vector3(...p).length() > Math.min(a.length(), b.length()) - 6))
  }
})

test('rack switches and ports share a physical scale, with signal sites on orthogonal tray runs', () => {
  const { plan, fleet } = build('clos')
  const roof = Math.max(...fleet.map(device => device.bounds.max.y))
  const rack = fleet.find(device => device.id === 'rack')
  for (const device of plan.devices.filter(d => d.id !== 'gpu')) {
    assert.ok(device.dimensions.x < rack.dimensions.x)
    assert.ok(device.dimensions.y <= (rack.dimensions.y * (device.id === 'leaf' ? 2 : 3)) / 42)
    assert.ok(device.bounds.max.y < roof)
  }
  const beds = installPlatforms(new Group(), plan)
    .map(s => s.bounds)
    .filter(b => b.min.y > roof)
  const above = ([x, y, z], { min, max }) => x >= min.x && x <= max.x && z >= min.z && z <= max.z && y > max.y
  let segments = 0
  for (const e of plan.edges) {
    const { points } = e
    segments += points.length - 1
    for (let i = 1; i < points.length; i++)
      assert.equal(points[i].filter((v, axis) => Math.abs(v - points[i - 1][axis]) > 1e-8).length, 1)
    const overhead = e.peak ? points : points.slice(2, -2)
    for (let i = 1; i < overhead.length; i++)
      assert.ok(
        beds.some(b => above(overhead[i - 1], b) && above(overhead[i], b)),
        'span outside tray',
      )
    if (e.peak) continue
    if (!e.gpu)
      assert.ok(
        points.some(p => Math.abs(p[0]) < 2),
        'trunk uses the central cross-tray',
      )
    if (!e.neutral) {
      const [wait, ecn, off, on, pause] = signalSites(e)
      assert.deepEqual([wait, ecn, pause], Array(3).fill(points[2]))
      assert.deepEqual([off, on], Array(2).fill(points.at(-3)))
    }
  }
  assert.ok(segments <= 6 * 4352, 'at most six segments per direction on average')
})
test('both ends of a cable leave their socket mouth along local +Z', () => {
  for (const topology of ['clos', 'abilene', 'torus', 'globe2000', 'dragonfly']) {
    const { plan } = build(topology)
    for (const e of plan.edges) {
      if (e.peak) continue
      for (const [hw, i, j] of [
        [e.source, 0, 1],
        [e.target, -1, -2],
      ]) {
        const dir = new Vector3(...e.points.at(j)).sub(new Vector3(...e.points.at(i))).normalize()
        const front = new Vector3(0, 0, 1).transformDirection(plan.devices[hw].matrix)
        assert.ok(dir.dot(front) > 0.9999, topology + ' Link ' + e.index)
      }
    }
  }
})
