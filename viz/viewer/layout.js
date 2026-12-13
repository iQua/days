import { distances, fit, landmarks, refine } from './force.js'

const TAU = 2 * Math.PI
const radians = Math.PI / 180

export function project(lat, lon, map = false) {
  if (map) return [lon / 1.8, lat / 1.8, 0]
  const r = 100 * Math.cos(lat * radians)
  return [r * Math.sin(lon * radians), 100 * Math.sin(lat * radians), r * Math.cos(lon * radians)]
}

// Endpoints are scene positions from project(). The map uses the same
// spherical route as the globe, split into separate strips at ±180°.
export function arc(a, b, map = false, { port = false, maxSteps = Infinity } = {}) {
  const unit = p => (map ? project(p[1] * 1.8, p[0] * 1.8) : p).map(v => v / 100)
  const u = unit(a),
    v = unit(b)
  const dot = u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
  let tangent = v.map((x, i) => x - dot * u[i])
  let norm = Math.hypot(...tangent)
  const angle = Math.atan2(norm < 1e-10 ? 0 : norm, dot)
  if (norm < 1e-10) {
    // Antipodes admit many great circles. Prefer one avoiding the map poles.
    const axis = Math.abs(u[0]) < Math.abs(u[2]) ? 0 : 2
    tangent = u.map((x, i) => Number(i === axis) - x * u[axis])
    norm = Math.hypot(...tangent)
  }
  const steps = Math.min(maxSteps, Math.max(12, Math.ceil(angle * 90)))
  const radius = port ? 100.6 : 100
  // Keep regional rise proportional to route length. Long-haul links stay
  // in the same 14%-of-radius shell as the rest of the network.
  const height = Math.min(14, port ? 22 * angle : 2 + 22 * Math.sin(angle / 2))
  const strips = []
  let path = [port ? u.map(x => x * radius) : a]
  for (let i = 1; i <= steps; i++) {
    const t = i / steps
    const lift = height * Math.sin(Math.PI * t)
    const c = Math.cos(t * angle),
      s = Math.sin(t * angle) / norm
    const p = u.map((x, j) => x * c + tangent[j] * s)
    const prev = path.at(-1)
    const point =
      i === steps
        ? port
          ? v.map(x => x * radius)
          : b
        : map
          ? [
              (Math.atan2(p[0], p[2]) * 100) / Math.PI,
              (Math.atan2(p[1], Math.hypot(p[0], p[2])) * 100) / Math.PI,
              lift,
            ]
          : p.map(v => v * (radius + lift))
    if (map && Math.abs(prev[0] - point[0]) > 100) {
      const edge = Math.sign(prev[0]) * 100
      const span = point[0] + 2 * edge - prev[0]
      const f = span ? (edge - prev[0]) / span : 0.5
      const y = prev[1] + f * (point[1] - prev[1])
      const z = prev[2] + f * (point[2] - prev[2])
      if (f > 0) path.push([edge, y, z])
      if (path.length > 1) strips.push(path)
      path = f < 1 ? [[-edge, y, z]] : []
    }
    path.push(point)
  }
  if (path.length > 1) strips.push(path)
  return strips
}

function adjacency(d) {
  const graph = d.hardware.map(() => new Set())
  for (const { sender, to } of d.links) {
    const from = d.lps[sender].hw
    if (from === to) continue
    graph[from].add(to)
    graph[to].add(from)
  }
  return graph.map(peers => [...peers])
}

function layers(levels) {
  const rows = new Map()
  levels.forEach((level, i) => {
    if (!rows.has(level)) rows.set(level, [])
    rows.get(level).push(i)
  })
  const positions = []
  const sorted = [...rows.keys()].sort((a, b) => a - b)
  sorted.forEach((level, rank) => {
    const nodes = rows.get(level)
    const n = nodes.length
    const depth = n <= 20 ? 1 : Math.ceil(Math.sqrt(n / 3.5))
    const columns = Math.ceil(n / depth)
    const span = Math.min(170, 94 * (columns - 1))
    const y = (rank - (rows.size - 1) / 2) * Math.min(64, 94 / Math.max(1, rows.size - 1))
    nodes.forEach((index, j) => {
      const x = span * (Math.floor(j / depth) / Math.max(1, columns - 1) - 0.5)
      const z = -y * 0.4 + ((j % depth) - (depth - 1) / 2) * Math.min(24, 50 / depth)
      positions[index] = [x, y, z]
    })
  })
  return fit(positions)
}

// Reconstruct the equal-sided cycle product without trusting router IDs.
// Different axes meet in a square. Opposite edges do not, except for C4,
// where any pairing at the origin gives an equivalent hypercube embedding.
function torus(graph, routers, degree) {
  const cube = degree === 3 && routers.length === 8
  if (!cube && ![2, 4, 6].includes(degree)) return
  const dim = cube ? 3 : degree / 2
  const side = Math.round(routers.length ** (1 / dim))
  if (side ** dim !== routers.length || side < 2) return
  const corner = (i, j, origin) => graph[i].find(x => x !== origin && graph[j].includes(x))
  const origin = routers[0]
  const neighbors = [...graph[origin]]
  const axes = []
  while (neighbors.length) {
    const a = neighbors.shift()
    const opposite = side === 4 ? 0 : neighbors.findIndex(b => corner(a, b, origin) == null)
    if (!cube && opposite < 0) return
    axes.push(a, cube ? a : neighbors.splice(opposite, 1)[0])
  }
  const coords = []
  coords[origin] = Array(dim).fill(0)
  const queue = [[origin, axes]]
  for (const [i, basis] of queue) {
    for (let dir = 0; dir < basis.length; dir++) {
      const j = basis[dir]
      const axis = dir >> 1
      const pos = coords[i].slice()
      pos[axis] = (pos[axis] + (dir % 2 ? -1 : 1) + side) % side
      if (coords[j]) {
        if (coords[j].some((x, k) => x !== pos[k])) return
        continue
      }
      const next = []
      next[dir ^ 1] = i
      for (let k = 0; k < basis.length; k++) {
        if (k >> 1 === axis) continue
        next[k] = corner(j, basis[k], i)
        if (next[k] == null) return
      }
      next[dir] = cube ? i : graph[j].find(v => !next.includes(v))
      if (new Set(next).size !== degree || next[dir] == null) return
      coords[j] = pos
      queue.push([j, next])
    }
  }
  if (queue.length !== routers.length) return
  const positions = []
  for (const i of routers) {
    const [a, b = 0, c = 0] = coords[i].map(x => (TAU * x) / side)
    const r = 63 + 24 * Math.cos(b) + 9 * Math.cos(c)
    const y = r * Math.sin(a),
      z = 24 * Math.sin(b) + 9 * Math.sin(c)
    positions[i] = cube
      ? coords[i].map(x => 80 * x - 40)
      : [r * Math.cos(a), y * 0.8 - z * 0.6, y * 0.6 + z * 0.8]
  }
  return positions
}

// In a balanced dragonfly, a routers and h global ports per router give
// a*h+1 cliques. Every pair of cliques must have exactly one bridge.
function dragonfly(graph, routers, degree) {
  for (let a = 2; a <= degree; a++) {
    const count = a * (degree - a + 1) + 1
    if (count * a !== routers.length) continue
    const group = []
    const clusters = []
    for (const i of routers) {
      if (group[i] != null) continue
      const members = [
        i,
        ...graph[i].filter(j => graph[i].filter(k => graph[j].includes(k)).length === a - 2),
      ]
      if (members.length !== a || members.some(j => group[j] != null)) break
      for (const j of members) group[j] = clusters.length
      clusters.push(members)
    }
    if (clusters.length !== count) continue
    for (const members of clusters) {
      const global = new Set()
      for (const i of members) {
        let local = 0
        for (const j of graph[i]) {
          if (group[j] === group[i]) local++
          else global.add(group[j])
        }
        if (local !== a - 1) return
      }
      if (global.size !== count - 1) return
    }
    const positions = []
    clusters.forEach((members, i) => {
      const angle = (TAU * i) / count
      const radius = Math.min(16, 150 / count)
      members.forEach((j, k) => {
        const theta = (TAU * k) / a + angle
        positions[j] = [
          77 * Math.cos(angle) + radius * Math.cos(theta),
          77 * Math.sin(angle) + radius * Math.sin(theta),
          12 * Math.sin(2 * angle) + radius * 0.5 * Math.sin(2 * theta),
        ]
      })
    })
    return positions
  }
}

function symmetric(d, graph, hosts) {
  if (hosts.some(i => graph[i].length !== 1 || !d.hardware[graph[i][0]].kind)) return
  const routers = graph.map((_, i) => i).filter(i => d.hardware[i].kind)
  if (!routers.length) return
  const core = graph.map(peers => peers.filter(j => d.hardware[j].kind))
  const degree = core[routers[0]].length
  if (!routers.every(i => core[i].length === degree)) return
  let kind = 'torus'
  let positions = torus(core, routers, degree)
  if (!positions) {
    kind = 'dragonfly'
    positions = dragonfly(core, routers, degree)
  }
  if (!positions) return
  for (const i of routers) {
    const attached = graph[i].filter(j => !d.hardware[j].kind)
    attached.forEach((j, k) => {
      const [x, y, z] = positions[i]
      const a = Math.atan2(y, x) + (TAU * k) / attached.length
      positions[j] = [x + 9 * Math.cos(a), y + 9 * Math.sin(a), z + 6]
    })
  }
  return { kind, positions: fit(positions) }
}

const cache = new Map()

function force(d, graph, seed, onUpdate) {
  const key = d.payloadDigest == null ? null : d.payloadDigest + '/' + seed
  if (cache.has(key)) return { kind: 'force', positions: cache.get(key) }
  const result = { kind: 'force', positions: landmarks(graph, seed) }
  function publish(positions, final) {
    result.positions = positions
    if (final && key != null) {
      if (cache.size >= 4) cache.delete(cache.keys().next().value)
      cache.set(key, positions)
    }
    onUpdate?.(positions, final)
  }
  if (typeof Worker === 'undefined') {
    refine(graph, result.positions, publish)
  } else {
    const worker = new Worker(new URL('./force-worker.js', import.meta.url), { type: 'module' })
    result.stop = () => {
      worker.onmessage = null
      worker.terminate()
    }
    worker.onmessage = ({ data }) => {
      if (data.final) result.stop()
      publish(data.positions, data.final)
    }
    worker.postMessage({ graph, positions: result.positions })
  }
  return result
}

export function layout(d, { map = false, seed = 1, onUpdate } = {}) {
  if (d.placement?.system === 1) {
    const positions = d.placement.nodes.map(({ lat, lon }) => project(lat, lon, map))
    return { kind: map ? 'map' : 'globe', positions }
  }
  if (d.placement?.system === 2) {
    return { kind: 'xyz', positions: fit(d.placement.nodes.map(({ x, y, z }) => [x, y, z])) }
  }
  const graph = adjacency(d)
  if (graph.length < 2) return { kind: 'tiered', positions: graph.map(() => [0, 0, 0]) }
  const hosts = [],
    levels = []
  d.hardware.forEach((hw, i) => {
    if (!hw.kind) hosts.push(i)
    levels.push(hw.kind ? hw.tier || 1 : 0)
  })
  if (d.hardware.some(hw => hw.tier)) return { kind: 'tiered', positions: layers(levels) }
  const regular = symmetric(d, graph, hosts)
  if (regular) return regular
  if (hosts.length) {
    const depth = distances(graph, hosts)
    if (depth.every(v => v >= 0) && graph.every((peers, i) => peers.every(j => depth[i] !== depth[j]))) {
      return { kind: 'tiered', positions: layers(depth) }
    }
  }
  return force(d, graph, seed, onUpdate)
}
