import { Box3, MathUtils, Matrix4, Vector3 } from 'three'
import { basis } from './sites.js'
import { place, trayHeight } from './world.js'

// Complementary pixel masks keep opaque depth testing across the transition.
// Both instances use the same chassis origin and socket coordinates.
const single = [0, 1, 2].map(level => [{ level, low: 0, high: 1 }])
export function detailLevels(pixels) {
  if (pixels <= 70) return single[2]
  if (pixels >= 440) return single[0]
  if (pixels >= 100 && pixels <= 340) return single[1]
  const near = pixels > 100 ? 0 : 1
  const split = near === 0 ? MathUtils.smoothstep(pixels, 340, 440) : MathUtils.smoothstep(pixels, 70, 100)
  return [
    { level: near, low: 0, high: split },
    { level: near + 1, low: split, high: 1 },
  ]
}

export function activity(device, rows, span) {
  if (!rows || !device.rows.length) return 0
  let peak = 0n
  for (const i of device.rows) if (rows[i].busy > peak) peak = rows[i].busy
  return Number(peak) / Number(span)
}

const vec = p => new Vector3(...p)
const pose = (point, yaw = 0) => new Matrix4().makeRotationY(yaw).setPosition(...point)
const local = (frame, x, y, z) =>
  new Matrix4().multiplyMatrices(frame, new Matrix4().makeTranslation(x, y, z))

// Build once per dictionary/layout. Pass the very same matrices to the
// instance buffers and socket transforms. Physical ordinals are local
// to a chassis, independent of the order of wire group rows.
export function equipment(plan, d, models) {
  const fleet = [],
    devices = []
  // One local envelope per model, covering both sides of each LOD fade.
  const envelopes = new Map()
  function add(id, hw, frame, x, y = x, z = x) {
    if (!envelopes.has(id)) {
      const box = new Box3()
      for (const { bounds } of models[id].lods) {
        box.expandByPoint(vec(bounds.min))
        box.expandByPoint(vec(bounds.max))
      }
      envelopes.set(id, box)
    }
    const box = envelopes.get(id)
    const matrix = frame.scale(new Vector3(x, y, z))
    const device = { id, hw, matrix, point: new Vector3().setFromMatrixPosition(matrix), rows: [], fanout: 1 }
    device.localBox = box
    device.bounds = box.clone().applyMatrix4(matrix)
    device.dimensions = box.getSize(new Vector3()).multiply(new Vector3(x, y, z))
    if (hw != null) devices[hw] = device
    fleet.push(device)
    return device
  }
  if (plan.sites) {
    for (const site of plan.sites) {
      const frame = basis(site.position).setPosition(...site.position)
      let level = 0
      for (const i of site.members) {
        const router = !!d.hardware[i].kind
        const y = i === site.index ? 0.487 : 0.195 + level++ * 0.29
        add(router ? 'wan-router' : 'host', i, local(frame, 0, y, router ? 0 : -0.411), 2.95)
      }
    }
  } else if (plan.pods.length) {
    for (const p of [...plan.pods, ...plan.spines]) {
      add('rack', null, pose(place(p, 0, 4, 0), p.angle), 4)
      add(p.racks ? 'leaf' : 'spine', p.index, pose(plan.positions[p.index], p.angle), 4)
      for (const rack of p.racks ?? []) {
        const [x, , z] = plan.positions[rack[0]]
        const frame = y => pose([x, y, z], p.angle)
        add('rack', null, frame(4), 4)
        add('gpu-server', null, frame(0.73), 3.8, 4.8, 5.2)
        for (const i of rack) add('gpu', i, pose(plan.positions[i], p.angle), 6.15, 15.8, 30.5)
      }
    }
  } else {
    const width = d.n_hw > 400 ? 2.45 : d.n_hw > 80 ? 5.1 : 6.65
    d.hardware.forEach((hw, i) => {
      if (!hw.kind && !d.placement && !hw.has_server) {
        const frame = pose(plan.positions[i])
        // One endpoint, with an accelerator board and front network adapter.
        add('accelerator', null, local(frame, 0, -1.25, 0), 47)
        add('nic', i, frame, 37)
        return
      }
      const id = hw.kind
        ? hw.tier === 2
          ? 'spine'
          : hw.tier === 1
            ? 'leaf'
            : 'wan-router'
        : hw.has_server
          ? 'gpu'
          : 'host'
      const scale = width / (id === 'gpu' ? 0.28 : 0.48)
      add(id, i, pose(plan.positions[i]), scale)
    })
  }
  const sockets = devices.map(() => new Map())
  const assigned = d.links.map(() => ({}))
  const counts = new Map()
  for (const [i, { sender, to }] of d.links.entries()) {
    const from = d.lps[sender].hw
    const key = from + ':' + to
    const nth = counts.get(key) || 0
    counts.set(key, nth + 1)
    for (const [hw, peer, side] of [
      [from, to, 'tx'],
      [to, from, 'rx'],
    ]) {
      const device = devices[hw],
        map = sockets[hw]
      const other = d.hardware[peer]
      // One breakout cable per server on high-radix leaves.
      const breakout = device.id === 'leaf' && plan.pods.length && !other.kind && other.has_server
      const key = (breakout ? 'rack' + other.server : peer) + ':' + nth
      if (!map.has(key)) map.set(key, map.size % models[device.id].ports)
      assigned[i][side] = map.get(key)
    }
  }
  const fanouts = devices.map(f => new Uint32Array(2 * models[f.id].ports))
  function socket(hw, id, side) {
    const f = devices[hw]
    const name = 'port_' + String(id).padStart(2, '0') + '_' + side
    f.fanout = Math.max(f.fanout, ++fanouts[hw][id * 2 + Number(side === 'egress')])
    return vec(models[f.id].anchors[name]).applyMatrix4(f.matrix).toArray()
  }
  function lead(hw, point, e) {
    if (plan.hall) {
      const p = plan.units[hw]
      const front = p.angle ? -1 : 1
      // Access drops line up along the front of the tray. Uplinks
      // turn in towards the spine row on the inner pair of lanes.
      const sign = d.hardware[e.source].tier === 1 ? 1 : -1
      const z = p.z + front * (2.36 + sign * 0.16)
      const points = [point, [point[0], point[1], z], [point[0], trayHeight, z]]
      if (e.pod) {
        const lane = p.z + front * (0.8 + sign * 0.22)
        points.push([point[0], trayHeight, lane], [sign * e.pod.cross, trayHeight, lane])
      }
      return points
    }
    const { matrix } = devices[hw]
    const normal = new Vector3(0, 0, 1).transformDirection(matrix)
    const exit = vec(point).addScaledVector(normal, e.geo ? 0.043 : 0.24)
    const points = [point, exit.toArray()]
    if (e.geo && !e.local) {
      const up = new Vector3(0, 1, 0).transformDirection(matrix)
      points.push(exit.addScaledVector(up, 100.68 - exit.dot(up)).toArray())
    }
    return points
  }
  for (const e of plan.edges) {
    if (e.peak) continue
    const { tx, rx } = assigned[e.index]
    e.tx = tx
    e.rx = rx
    const a = socket(e.source, tx, 'egress'),
      b = socket(e.target, rx, 'ingress')
    if (!e.neutral) devices[e.source].rows.push(e.row)
    // Always leave a socket along its outward (+Z) normal. Turn at the
    // lip of the rack, outside the housing, before joining the trunk.
    const head = lead(e.source, a, e)
    const tail = lead(e.target, b, e).reverse()
    if (e.local || plan.hall) {
      e.points = [...head, ...tail]
    } else if (e.geo) {
      e.points.unshift(...head)
      e.points.push(...tail)
    } else if (plan.kind === 'torus' && vec(a).distanceTo(vec(b)) > 46) {
      // Sweep around the major ring. Just interpolating the chord cuts
      // through the opening on small cycle products.
      const start = vec(a),
        end = vec(b)
      e.points = head
      for (let i = 1; i < 20; i++) {
        const t = i / 20
        e.points.push(
          start
            .clone()
            .lerp(end, t)
            .setLength(MathUtils.lerp(start.length(), end.length(), t))
            .toArray(),
        )
      }
      e.points.push(...tail)
    } else {
      e.points = [...head, ...e.points.slice(1, -1), ...tail]
    }
  }
  // Port consoles exist in site space even before their near LOD is
  // mounted. A host may face away from its router, the panel never does.
  for (const site of plan.sites ?? []) {
    site.frame = basis(site.position).setPosition(...site.position)
    site.ports.sort((a, b) => a.tx - b.tx)
    const pitch = 1.36 / Math.max(2, site.ports.length)
    const normal = new Vector3(0, 0, 1).transformDirection(site.frame)
    site.ports.forEach((e, i) => {
      e.pitch = pitch
      e.bayX = pitch * (i - (site.ports.length - 1) * 0.5)
      e.bay = new Vector3(e.bayX, 0.2, 0.721).applyMatrix4(site.frame)
      e.bayNormal = normal
    })
  }
  plan.devices = devices
  return fleet
}
