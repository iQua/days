import { paths } from './fabric.js'

export function signalSites({ points, neutral }) {
  if (neutral) return []
  const a = points[0],
    b = points.at(-1)
  return [a, a, b, b, a]
}

// A more detailed embedding of a tiered graph. Only use the radial halls
// when every host has exactly one leaf and complete rack membership.
function halls(d, groups) {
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
  // Keep leaves with a measured uplink to the same spine adjacent.
  const uplink = new Map()
  for (const group of groups)
    if (group.length === 1) {
      const { sender, to } = d.links[group[0]]
      if (d.hardware[to].tier === 2) uplink.set(d.lps[sender].hw, to)
    }
  leaves.sort((a, b) => (uplink.get(a) ?? Infinity) - (uplink.get(b) ?? Infinity))
  // The tower extends up to 4.8 units from its centre, the leaf deck
  // 2.75 inward. Keep the service aisles clear even on a large spine ring.
  const spineRadius = Math.max(11, cores.length * 1.5)
  const radius = Math.max(45, leaves.length * 2.82, spineRadius + 8)
  const pods = leaves.map((index, i) => ({
    index,
    angle: (i * Math.PI * 2) / leaves.length,
    radius,
    racks: [...racks.get(index).values()],
    tx: [],
    rx: [],
  }))
  const spines = cores.map((index, i) => ({
    index,
    angle: ((i + 0.25) * Math.PI * 2) / cores.length,
    radius: spineRadius,
  }))
  return { pods, spines }
}
export function place({ angle, radius }, x, y, z) {
  const c = Math.cos(angle),
    s = Math.sin(angle)
  return [c * x + s * (radius + z), y, c * (radius + z) - s * x]
}

// Meter blocks, captions and the optical centre share one placed dial.
export const dial = {
  top: 5.946,
  bottom: 3.139,
  face: 2.22,
  depth: 2.207,
  first: 3.498,
  step: 0.108,
  count: 20,
}

function bend(a, b, height, n) {
  return Array.from({ length: n + 1 }, (_, i) => {
    const t = i / n
    return a.map((x, k) => x + (b[k] - x) * t + (k === 1 ? 4 * height * t * (1 - t) : 0))
  })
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
// An inlaid peak strip exists only for a single, shared fan. A mixed
// group gets its own glyph in the inspector, never a member's platform.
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
  const sign = inbound ? -1 : 1
  // Trunk strips clear the gateway roof (6.755). Access strips run in
  // the empty aisle between the central walk and the first rack.
  return trunk
    ? [place(pod, sign * 1.1, 7, -1.8), place(pod, sign * 4, 7, -1.8)]
    : [place(pod, sign * 2.45, 0.18, 2.2), place(pod, sign * 2.45, 0.18, 19.8)]
}

export function worldPlan(d, groups, job) {
  if (job.kind === 'globe') return geographic(d, groups, job)
  const hallsPlan = job.kind === 'tiered' && !d.placement && halls(d, groups)
  if (!hallsPlan) return { ...job, pods: [], spines: [], edges: paths(d, groups, job) }
  const { pods, spines } = hallsPlan
  const positions = [],
    units = []
  for (const p of pods) {
    positions[p.index] = place(p, 0, 4.6, 0)
    units[p.index] = p
    p.racks.forEach((rack, i) =>
      rack.forEach((hw, level) => {
        const x = (i % 2 === 0 ? -1 : 1) * (4.15 + 2.5 * (Math.floor(i / 2) % 2))
        positions[hw] = place(p, x, 1.19 + level * 0.431, 5 + Math.floor(i / 4) * 4.5)
        units[hw] = p
      }),
    )
  }
  for (const s of spines) {
    positions[s.index] = place(s, 0, 22, 0)
    units[s.index] = s
  }
  const edges = paths(d, groups, { ...job, positions })
  for (const edge of edges) {
    const { source: a, target: b, neutral } = edge
    const down = d.hardware[a].tier === 2
    if (d.hardware[a].kind && d.hardware[b].kind) {
      const leaf = units[down ? b : a],
        core = units[down ? a : b]
      const offset = neutral ? 3.7 : 1.42
      const start = place(leaf, (down ? -1 : 1) * offset, 6.45, neutral ? -0.9 : 0.5)
      const end = place(core, (down ? 1 : -1) * 1.8, 24, 1.4)
      const line = bend(start, end, neutral ? 2 : 6, neutral ? 24 : 48)
      edge.points = down ? line.reverse() : line
      if (!neutral) {
        edge.port = { index: edge.index, row: edge.row, tx: !down }
        const bank = down ? leaf.rx : leaf.tx
        bank.push(edge.port)
      }
      // The dial is a hit target. Cabling runs behind the display.
      edge.pod = leaf
    } else {
      const gpu = d.hardware[a].kind ? b : a
      const rack = positions[gpu]
      const pod = units[gpu]
      const x = rack[0] * Math.cos(pod.angle) - rack[2] * Math.sin(pod.angle)
      const line = bend(rack, place(pod, x * 0.59, 2.9, 1.6), 0.6, 5)
      edge.points = a === gpu ? line : line.reverse()
      edge.gpu = true
    }
  }
  // Only radial halls have reserved group strips. If two groups claim
  // the same strip, both stay in their labelled inspector rows.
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
      const pitch = 1.08 / bank.length
      bank.forEach((port, i) => {
        port.pitch = pitch
        port.x = (port.tx ? 1.42 : -1.42) + (i - (bank.length - 1) / 2) * pitch
        port.point = place(pod, port.x, (dial.bottom + dial.top) / 2, dial.depth)
      })
    }
  }
  return { kind: 'tiered', pods, spines, positions, edges, units }
}
