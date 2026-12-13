import { paths } from './fabric.js'

export function signalSites({ points, neutral, gpu, pod }) {
  if (neutral) return []
  // In a hall the vertical drops meet the tray two bends from each port.
  const shoulder = gpu || pod ? 2 : 0
  const a = points[shoulder],
    b = points.at(-1 - shoulder)
  return [a, a, b, b, a]
}

// Four scene units per metre. A pair of half-rows shares one overhead
// tray. Fronts alternate across the aisles, including the network row.
const rackPitch = 2.5
export const rowPitch = 9.6
export const trayHeight = 9.6

function halls(d) {
  const leaves = [],
    cores = [],
    hosts = []
  d.hardware.forEach((h, i) => (!h.kind ? hosts : h.tier === 1 ? leaves : cores).push(i))
  // Bound procedural scenery on very large fabrics. Larger tiers retain
  // the structural layout and the same device-based navigation.
  if (!cores.length || !leaves.length || leaves.length > 64 || !hosts.length) return
  if (cores.some(i => d.hardware[i].tier !== 2)) return
  const owner = new Map(),
    racks = new Map(leaves.map(i => [i, new Map()]))
  for (const { sender, to } of d.links) {
    const a = d.lps[sender].hw
    if (d.hardware[a].kind && d.hardware[to].kind) {
      if (d.hardware[a].tier === d.hardware[to].tier) return
      continue
    }
    const [host, leaf] = d.hardware[a].kind ? [to, a] : [a, to]
    if (!racks.has(leaf) || (owner.has(host) && owner.get(host) !== leaf)) return
    owner.set(host, leaf)
  }
  for (const i of hosts) {
    const { server, has_server } = d.hardware[i],
      map = racks.get(owner.get(i))
    if (!has_server || !map) return
    if (!map.has(server)) map.set(server, [])
    map.get(server).push(i)
  }
  for (const map of racks.values())
    if (map.size > 16 || !map.size || Array.from(map.values()).some(a => a.length > 8)) return

  const count = Math.ceil(leaves.length / 2)
  const middle = Math.ceil(count / 2)
  // Reserve two end racks and a two-rack gap under the cross-tray.
  // Keep the leaves at the ends even when the network row is wider.
  const servers = Math.max(...Array.from(racks.values(), map => map.size))
  const span = Math.max(2 * servers + 4, cores.length) * rackPitch
  const rows = Array.from({ length: count + 1 }, (_, i) => ({
    width: i === middle ? cores.length * rackPitch : span,
    z: (count / 2 - i) * rowPitch,
    angle: (i % 2) * Math.PI,
  }))
  const half = (span - rackPitch) / 2
  const pods = leaves.map((index, i) => {
    const row = Math.floor(i / 2)
    return {
      ...rows[row < middle ? row : row + 1],
      index,
      x: i % 2 ? half : -half,
      // Separate bundles in the cross-tray, one side per direction.
      cross: 0.18 + 0.77 * (i / leaves.length),
      racks: [...racks.get(index).values()],
      tx: [],
      rx: [],
    }
  })
  const spines = cores.map((index, i) => ({
    ...rows[middle],
    index,
    x: (i - (cores.length - 1) / 2) * rackPitch,
  }))
  return { pods, spines, hall: { rows, width: span + 10, depth: (count + 1) * rowPitch + 4 } }
}

export function place(p, x, y, z) {
  const sign = p.angle ? -1 : 1
  return [p.x + sign * x, y, p.z + sign * z]
}

// The queue display occupies a panel below the switch in the end rack.
export const dial = {
  top: 5.48,
  bottom: 4.28,
  face: 2.13,
  depth: 2.12,
  first: 4.43,
  step: 0.047,
  count: 20,
  offset: 0.44,
}

export function accessRadii(fromRouter) {
  return fromRouter ? [100.41, 100.08] : [100.08, 100.41]
}

function geographic(d, groups, job) {
  const { positions } = job
  const sitesByLocation = new Map()
  const owners = positions.map((position, index) => {
    const key = position.join()
    if (!sitesByLocation.has(key))
      sitesByLocation.set(key, { index, position, ports: [], access: [], members: [] })
    const site = sitesByLocation.get(key)
    site.members.push(index)
    if (d.hardware[index].kind) site.index = index
    return site
  })
  const edges = paths(d, groups, job)
  for (const e of edges) {
    const source = owners[e.source],
      target = owners[e.target]
    if (source.index === e.source) source.ports.push(e)
    else source.access.push(e)
    e.geo = true
    if (source === target) {
      // An access fibre goes vertically from the co-located host shelf to
      // the router. Never move either endpoint to another latitude.
      e.local = true
      const up = source.position.map(x => x * 0.01)
      e.points = accessRadii(source.index === e.source).map(h => up.map(x => x * h))
    }
  }
  return { ...job, pods: [], spines: [], edges, sites: [...sitesByLocation.values()], owners }
}
// Only a single shared fan can own a peak strip on the row tray.
// Mixed groups keep their glyphs in the inspector.
function sharedFan(d, members, units) {
  let pod, inbound, trunk
  for (const i of members) {
    const link = d.links[i]
    const source = d.lps[link.sender].hw
    const rx = d.hardware[link.to].tier === 1
    const leaf = units[rx ? link.to : source]
    const uplink = !!(d.hardware[source].kind && d.hardware[link.to].kind)
    if (!leaf?.racks || (pod && (leaf !== pod || inbound !== rx || trunk !== uplink))) return
    pod = leaf
    inbound = rx
    trunk = uplink
  }
  return { pod, inbound, trunk }
}

function stripPoints({ pod, inbound, trunk }) {
  const start = Math.abs(pod.x)
  const end = start - pod.racks.length * rackPitch
  const z = pod.z + (pod.angle ? -1 : 1) * ((trunk ? 0.05 : 1.55) + (inbound ? -0.24 : 0.24))
  // The access peak spans the racks. The uplink peak stays on this
  // half-row too, without assigning a measured load to a particular spine.
  return (trunk ? [2, start] : [end, start]).map(x => [Math.sign(pod.x) * x, trayHeight, z])
}

export function worldPlan(d, groups, job) {
  if (job.kind === 'globe') return geographic(d, groups, job)
  const hallsPlan = job.kind === 'tiered' && !d.placement && halls(d)
  if (!hallsPlan) return { ...job, pods: [], spines: [], edges: paths(d, groups, job) }
  const { pods, spines } = hallsPlan
  const positions = [],
    units = []
  for (const p of pods) {
    positions[p.index] = place(p, 0, 6.66, 1.25)
    units[p.index] = p
    p.racks.forEach((rack, i) =>
      rack.forEach((hw, level) => {
        const x = p.x - Math.sign(p.x) * rackPitch * (i + 1)
        positions[hw] = [x, 1.56 + level * 0.74, p.z]
        units[hw] = p
      }),
    )
  }
  for (const s of spines) {
    positions[s.index] = place(s, 0, 6.46, 0.95)
    units[s.index] = s
  }
  const edges = paths(d, groups, { ...job, positions })
  for (const edge of edges) {
    const { source, target } = edge
    if (!d.hardware[source].kind || !d.hardware[target].kind) {
      edge.gpu = true
      continue
    }
    const tx = d.hardware[source].tier === 1
    edge.pod = units[tx ? source : target]
    if (!edge.neutral) {
      edge.port = { index: edge.index, row: edge.row, tx }
      const bank = tx ? edge.pod.tx : edge.pod.rx
      bank.push(edge.port)
    }
  }
  // If two groups claim the same strip, both stay in the inspector.
  const slots = new Map()
  groups.forEach((members, row) => {
    if (members.length < 2) return
    const fan = sharedFan(d, members, units)
    if (!fan) return
    const key = [fan.pod.index, fan.inbound, fan.trunk].join()
    slots.set(key, slots.has(key) ? null : { row, peak: true, points: stripPoints(fan), lane: 0 })
  })
  for (const strip of slots.values()) if (strip) edges.push(strip)

  // One slot per measured direction. Picking, SDF lettering, camera
  // targets and queue geometry all consume this very same slot.
  for (const pod of pods) {
    for (const bank of [pod.tx, pod.rx]) {
      if (!bank.length) continue
      const pitch = 0.78 / bank.length
      bank.forEach((port, i) => {
        port.pitch = pitch
        port.x = (port.tx ? dial.offset : -dial.offset) + (i - (bank.length - 1) / 2) * pitch
        port.point = place(pod, port.x, (dial.bottom + dial.top) / 2, dial.depth)
      })
    }
  }
  return { kind: 'tiered', ...hallsPlan, positions, edges, units }
}
