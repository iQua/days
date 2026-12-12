// Test-only DVIZ v1 producer. All observations and both endpoint strings are synthetic.
import { randomBytes } from 'node:crypto'
import { writeFileSync } from 'node:fs'
import { parseArgs } from 'node:util'
import { geographic } from './geo-network.js'

function fnv(bytes, h = 0xcbf29ce484222325n) {
  for (const byte of bytes) h = BigInt.asUintN(64, (h ^ BigInt(byte)) * 0x100000001b3n)
  return h
}

// All fixture sizes, times and cumulative counts fit the low 64 bits. Buffer.alloc
// supplies the high zero words of u128 fields as well as the reserved padding.
function put(b, offset, value) {
  b.writeBigUInt64LE(BigInt(value), offset)
}

function fingerprint(b, offset, text) {
  const bytes = Buffer.from(text)
  put(b, offset, bytes.length)
  put(b, offset + 8, fnv(bytes))
}

// Pick a shortest path from node zero, preserving the paired directions'
// actual Link indices. A route describes connectivity, independent of which
// links have singleton observations in a grouped stream.
function routed(net, target = (net.gpus || net.hardware) - 1) {
  const peers = Array.from({ length: net.hardware }, () => new Map())
  net.links.forEach(({ from, to }, index) => peers[from].set(to, index))
  const parent = [0]
  const queue = [0]
  for (const from of queue) {
    if (from === target) break
    for (const to of peers[from].keys()) {
      if (parent[to] != null) continue
      parent[to] = from
      queue.push(to)
    }
  }
  if (parent[target] == null) throw Error('Disconnected demo path')
  const forward = [],
    reverse = []
  for (let i = target; i !== 0; i = parent[i]) {
    forward.push(peers[parent[i]].get(i))
    reverse.push(peers[i].get(parent[i]))
  }
  net.route = { forward: forward.reverse(), reverse }
  return net
}

function fabric(gpus, dimensions = {}) {
  const grouped = gpus > 32
  const leaves = dimensions.leaves ?? Math.min(gpus, grouped ? 16 : 2)
  const spines = dimensions.spines ?? (grouped ? 8 : 2)
  const links = []
  const bundles = []
  function bundle(count, direction) {
    const members = []
    for (let j = 0; j < count; j++) {
      members.push(links.length)
      links.push(direction(j))
    }
    bundles.push(members)
  }
  const spine = gpus + leaves
  for (let i = 0; i < leaves; i++) {
    const start = Math.floor((i * gpus) / leaves)
    const count = Math.floor(((i + 1) * gpus) / leaves) - start
    const leaf = gpus + i
    bundle(count, j => ({ from: start + j, to: leaf }))
    bundle(count, j => ({ from: leaf, to: start + j }))
    bundle(spines, j => ({ from: leaf, to: spine + j }))
    bundle(spines, j => ({ from: spine + j, to: leaf }))
  }
  const rows = grouped ? bundles : links.map((_, i) => [i])
  return { gpus, leaves, hardware: gpus + leaves + spines, links, rows, grouped, id: gpus }
}

function closSlice({ leaves = 16, spines = 8, gpusPerLeaf = 128 }) {
  if (!Number.isInteger(leaves) || leaves < 8 || leaves > 64) throw RangeError('Expected 8–64 leaves')
  if (!Number.isInteger(spines) || spines < 4 || spines > 64) throw RangeError('Expected 4–64 spines')
  if (!Number.isInteger(gpusPerLeaf) || gpusPerLeaf < 8 || gpusPerLeaf > 128 || gpusPerLeaf % 8)
    throw RangeError('Expected 1–16 complete eight-GPU racks per leaf')
  const net = fabric(leaves * gpusPerLeaf, { leaves, spines })
  net.id = 'clos-slice'
  net.slice = true
  net.lookahead = 2000
  // Keep the original eight-spine measurement cycle on wider rings.
  // On smaller fabrics ensure two leaves share a measured path via spine 0.
  const period = Math.min(8, spines, Math.floor(leaves / 2))
  for (let leaf = 0; leaf < leaves; leaf++) {
    for (const i of [4 * leaf + 2, 4 * leaf + 3]) {
      net.rows.push(net.rows[i].splice(leaf % period, 1))
    }
  }
  net.rows.sort((a, b) => a[0] - b[0])
  return routed(net, period * gpusPerLeaf)
}

function untiered(id, hardware, edges, gpus = 0) {
  const links = edges.flatMap(([from, to, delay = 1]) => [
    { from, to, delay },
    { from: to, to: from, delay },
  ])
  return { id, hardware, gpus, links, grouped: false, rows: links.map((_, i) => [i]) }
}

function xyz() {
  // An icosahedron: two poles and two interleaved pentagons.
  const nodes = [{ name: 'Polaris', x: 0, y: Math.sqrt(5), z: 0 }]
  const belt = ['Vega', 'Atria', 'Altair', 'Deneb', 'Rigel', 'Sirius', 'Alcor', 'Mira', 'Spica', 'Antares']
  const edges = []
  for (const [i, name] of belt.entries()) {
    const angle = (Math.PI * i) / 5
    nodes.push({ name, x: 2 * Math.cos(angle), y: i % 2 ? -1 : 1, z: 2 * Math.sin(angle) })
    edges.push([i + 1, i % 2 ? 11 : 0], [i + 1, 1 + ((i + 1) % 10)], [i + 1, 1 + ((i + 2) % 10)])
  }
  nodes.push({ name: 'Canopus', x: 0, y: -Math.sqrt(5), z: 0 })
  const net = untiered('xyz', nodes.length, edges)
  net.placement = { system: 2, nodes }
  net.lookahead = 2000
  net.portSamples = true
  return net
}

// A 4-ary folded Clos. Omit the tier hints and server mapping to exercise
// the breadth-first layout directly from the host and switch adjacency.
function fatTree() {
  const edges = []
  for (let i = 0; i < 16; i++) edges.push([i, 16 + Math.floor(i / 2)])
  for (let i = 0; i < 8; i++)
    for (let k = 0; k < 2; k++) {
      edges.push([16 + i, 24 + 2 * Math.floor(i / 2) + k])
      edges.push([24 + i, 32 + 2 * (i % 2) + k])
    }
  return routed(untiered('fat-tree', 36, edges, 16))
}

function torus() {
  const edges = []
  for (let i = 0; i < 125; i++) {
    for (const step of [1, 5, 25]) {
      const atEnd = Math.floor(i / step) % 5 === 4
      edges.push([i, i + (atEnd ? -4 : 1) * step])
    }
  }
  return untiered('torus', 125, edges)
}

function dragonfly() {
  // Host i attaches to router i. Each router has two global ports, one
  // per remote clique in its pair. Skip the local clique in that numbering.
  const edges = Array.from({ length: 36 }, (_, i) => [i, i + 36])
  for (let a = 0; a < 9; a++) {
    const base = 36 + 4 * a
    for (let i = 0; i < 4; i++) for (let j = 0; j < i; j++) edges.push([base + i, base + j])
    for (let b = a + 1; b < 9; b++) {
      edges.push([base + Math.floor((b - 1) / 2), 36 + 4 * b + Math.floor(a / 2)])
    }
  }
  return untiered('dragonfly', 72, edges, 36)
}

function overlay() {
  // Seed the geometry independently of the viewer. Only connectivity reaches
  // the wire, forcing the layout worker to infer positions from the graph.
  let seed = 584
  function random() {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0
    return seed / 2 ** 32
  }
  const points = Array.from({ length: 2000 }, () => [random(), random(), random()])
  const edges = []
  const peers = points.map(() => new Set())
  for (const [i, [x, y, z]] of points.entries()) {
    const nearest = []
    for (let j = 0; j < points.length; j++) {
      if (j === i) continue
      const [a, b, c] = points[j]
      const d = (x - a) ** 2 + (y - b) ** 2 + (z - c) ** 2
      if (nearest.length === 4 && d >= nearest[3].d) continue
      nearest.push({ d, j })
      nearest.sort((p, q) => p.d - q.d)
      if (nearest.length > 4) nearest.pop()
    }
    for (const { j } of nearest) {
      if (peers[j].has(i)) continue
      peers[i].add(j)
      edges.push([i, j])
    }
  }
  const net = untiered('overlay', points.length, edges)
  // Group by the source's spatial cell and direction, retaining 24 individual
  // measurements spread across the graph. Map insertion order gives wire order.
  const groups = new Map()
  for (const [i, { from, to }] of net.links.entries()) {
    const [x, y, z] = points[from]
    const cell = Math.floor(x * 4) + 4 * Math.floor(y * 4) + 16 * Math.floor(z * 4)
    const key = i % Math.ceil(net.links.length / 24) === 0 ? -i - 1 : cell * 2 + Number(points[to][0] > x)
    if (!groups.has(key)) groups.set(key, [])
    groups.get(key).push(i)
  }
  net.grouped = true
  net.rows = [...groups.values()]
  return net
}

function wan() {
  // Approximate city coordinates from the public-domain IANA tzdb zone.tab.
  const nodes = [
    ['Anchorage', 61.22, -149.9],
    ['Vancouver', 49.27, -123.12],
    ['Honolulu', 21.31, -157.86],
    ['Los Angeles', 34.05, -118.24],
    ['Mexico City', 19.4, -99.15],
    ['Chicago', 41.85, -87.65],
    ['New York', 40.71, -74.01],
    ['Bogotá', 4.6, -74.08],
    ['Lima', -12.05, -77.05],
    ['São Paulo', -23.53, -46.62],
    ['Santiago', -33.45, -70.67],
    ['Buenos Aires', -34.6, -58.45],
    ['Reykjavík', 64.15, -21.85],
    ['London', 51.51, -0.13],
    ['Lisbon', 38.72, -9.13],
    ['Berlin', 52.5, 13.37],
    ['Stockholm', 59.33, 18.05],
    ['Moscow', 55.76, 37.62],
    ['Istanbul', 41.02, 28.97],
    ['Casablanca', 33.65, -7.58],
    ['Lagos', 6.45, 3.4],
    ['Cairo', 30.05, 31.25],
    ['Nairobi', -1.28, 36.82],
    ['Johannesburg', -26.25, 28.0],
    ['Dubai', 25.3, 55.3],
    ['Karachi', 24.87, 67.05],
    ['Kolkata', 22.53, 88.37],
    ['Almaty', 43.25, 76.95],
    ['Ulaanbaatar', 47.92, 106.88],
    ['Yakutsk', 62.0, 129.67],
    ['Tokyo', 35.65, 139.74],
    ['Hong Kong', 22.28, 114.15],
    ['Bangkok', 13.75, 100.52],
    ['Singapore', 1.28, 103.85],
    ['Manila', 14.59, 120.97],
    ['Jakarta', -6.17, 106.8],
    ['Perth', -31.95, 115.85],
    ['Sydney', -33.87, 151.22],
    ['Auckland', -36.87, 174.77],
    ['Nouméa', -22.27, 166.45],
  ].map(([name, lat, lon]) => ({ name, lat, lon }))
  // Each tuple is a bidirectional circuit and its synthetic delay in rounds.
  // The first nine circuits form the inspected route from LA to Sydney.
  // prettier-ignore
  const net = untiered('wan', nodes.length, [
    [3, 5, 6], [5, 6, 2], [6, 13, 9], [13, 15, 2], [15, 18, 3],
    [18, 24, 6], [24, 26, 5], [26, 33, 4], [33, 37, 9],
    [0, 1, 4], [0, 29, 7], [1, 3, 3], [1, 5, 5], [1, 30, 11],
    [2, 3, 6], [2, 30, 9], [2, 39, 8], [3, 4, 4], [4, 6, 5],
    [4, 7, 4], [6, 7, 5], [7, 8, 3], [7, 9, 6], [8, 10, 4],
    [9, 11, 3], [9, 14, 11], [9, 20, 10], [10, 11, 2], [10, 38, 14],
    [6, 12, 6], [12, 13, 3], [12, 16, 4], [13, 14, 3], [14, 19, 1],
    [15, 16, 2], [16, 17, 2], [17, 18, 3], [17, 27, 5], [18, 21, 2],
    [19, 20, 5], [19, 21, 5], [20, 22, 6], [20, 23, 6], [21, 22, 5],
    [21, 24, 4], [22, 23, 4], [22, 25, 7], [23, 36, 13], [24, 25, 2],
    [25, 26, 3], [26, 32, 3], [27, 28, 4], [28, 29, 3], [28, 31, 5],
    [29, 30, 5], [30, 31, 4], [30, 34, 4], [31, 32, 3], [31, 34, 2],
    [32, 33, 2], [33, 35, 2], [34, 35, 4], [34, 39, 9], [35, 36, 4],
    [36, 37, 5], [37, 38, 3], [37, 39, 3], [38, 39, 3],
  ])
  net.lookahead = 4_000_000
  net.placement = { system: 1, nodes }
  const forward = Array.from({ length: 9 }, (_, i) => 2 * i)
  net.route = { forward, reverse: forward.map(i => i + 1).reverse() }
  return net
}

export function encodePlacement({ system, nodes }) {
  const axes = [[], ['lat', 'lon'], ['x', 'y', 'z']][system]
  if (!axes) throw RangeError('Unknown placement system')
  const entries = nodes.map(node => {
    if (system === 1 && (Math.abs(node.lat) > 90 || Math.abs(node.lon) > 180))
      throw RangeError('Invalid geographic coordinate')
    const name = Buffer.from(node.name)
    if (name.length < 1 || name.length > 255 || name.includes(0) || !node.name.isWellFormed())
      throw RangeError('Invalid placement name')
    const b = Buffer.alloc(1 + name.length + 8 * axes.length)
    b[0] = name.length
    b.set(name, 1)
    let p = 1 + name.length
    for (const key of axes) {
      if (!Number.isFinite(node[key])) throw RangeError('Invalid coordinate')
      p = b.writeDoubleLE(node[key], p)
    }
    return b
  })
  return Buffer.concat([Buffer.of(1, system), ...entries])
}

function network(topology, gpus, slice, dimensions) {
  if (slice && topology !== 'clos') throw RangeError('The port slice requires the Clos topology')
  if (!slice && Object.values(dimensions).some(v => v !== undefined))
    throw RangeError('Clos dimensions require a port slice')
  switch (topology) {
    case undefined:
      return fabric(gpus)
    case 'clos':
      return slice ? closSlice(dimensions) : routed(fabric(2048), 1024)
    case 'fat-tree':
      return fatTree()
    case 'torus':
      return routed(torus(), 62)
    case 'dragonfly':
      return routed(dragonfly())
    case 'overlay':
      return routed(overlay())
    case 'xyz':
      return routed(xyz())
    case 'wan':
      return wan()
    case 'abilene':
      return geographic(topology)
    case 'globe':
    case 'globe2000':
      return routed(geographic(topology))
    default:
      throw RangeError('Unknown topology ' + topology)
  }
}

function dictionary(record, net, end) {
  const { gpus, leaves, hardware, links, rows, grouped } = net
  const groupBytes = grouped ? 4 * (rows.length + links.length) : 0
  const placement = net.placement ? encodePlacement(net.placement) : Buffer.alloc(0)
  const routeBytes = net.route ? 28 + 4 * (net.route.forward.length + net.route.reverse.length) : 0
  const b = record(1, 116 + 24 * hardware + 64 * links.length + groupBytes + routeBytes + placement.length)
  fingerprint(b, 32, `mock-image-${net.id}-${end}`)
  put(b, 48, Math.max(0, end - 1))
  put(b, 56, end)
  put(b, 72, net.lookahead)
  b.set([1, 1, 1, Number(grouped)], 80)
  b.writeUInt32LE(hardware, 88)
  b.writeUInt32LE(links.length, 92) // One LP per egress, including host injection.
  b.writeUInt32LE(links.length, 96)
  b.writeUInt32LE(grouped ? rows.length : 0, 100)
  b.writeUInt32LE(net.route ? 1 : 0, 104)

  let p = 116
  for (let i = 0; i < hardware; i++, p += 24) {
    put(b, p, net.ids?.[i] ?? i)
    if (i >= gpus) {
      b[p + 8] = 1
      if (leaves) b[p + 9] = i < gpus + leaves ? 1 : 2
    } else if (leaves) {
      b[p + 10] = 1
      put(b, p + 16, Math.floor(i / (grouped ? 8 : 4)))
    }
  }
  for (const [i, link] of links.entries()) {
    put(b, p, i)
    b.writeUInt32LE(link.from, p + 8)
    p += 16
  }
  for (const [i, link] of links.entries()) {
    put(b, p, i)
    b.writeUInt32LE(i, p + 8)
    b.writeUInt32LE(link.to, p + 12)
    put(b, p + 16, link.rate ?? 8_000_000_000)
    put(b, p + 24, link.propagation ?? (link.delay ?? 1) * net.lookahead - 64)
    if (link.from >= gpus) {
      put(b, p + 32, 100_000)
      b[p + 40] = 2
    }
    p += 48
  }
  if (grouped) {
    for (const row of rows) {
      p = b.writeUInt32LE(row.length, p)
      for (const i of row) p = b.writeUInt32LE(i, p)
    }
  }
  if (net.route) {
    const { forward, reverse } = net.route
    // The LP index equals its egress Link index in these fixtures.
    b.writeUInt32LE(forward[0], p + 8)
    b.writeUInt32LE(reverse[0], p + 12)
    b.writeUInt32LE(forward.length, p + 20)
    b.writeUInt32LE(reverse.length, p + 24)
    p += 28
    for (const i of [...forward, ...reverse]) p = b.writeUInt32LE(i, p)
  }
  b.set(placement, p)
  return b
}

function seed({ rows, grouped, links, lookahead }, end) {
  const b = Buffer.alloc(34 + 4 * rows.length + 8 * links.length)
  b.write('DVIZ1')
  put(b, 5, lookahead)
  put(b, 13, end)
  b[29] = Number(grouped)
  let p = b.writeUInt32LE(rows.length, 30)
  for (const row of rows) {
    p = b.writeUInt32LE(row.length, p)
    for (const id of row) p = b.writeBigUInt64LE(BigInt(id), p)
  }
  return fnv(b)
}

// A 6.4 s cycle at 50 Hz. Stagger each region and its member directions.
const cycle = Array.from({ length: 320 }, (_, phase) => (1 - Math.cos((Math.PI * phase) / 160)) / 2)
function portSample(net, i, r) {
  const members = net.rows[i]
  let peak = 0,
    marks = 0,
    xoff = 0,
    xon = 0,
    paused = 0
  for (let j = 0; j < members.length; j++) {
    const { from, to, delay = 1 } = net.links[members[j]]
    const phase = (r + 47 * i + (j % 32)) % 320
    peak = Math.max(peak, cycle[phase])
    if (from >= net.gpus && phase >= 130 && phase < 146) marks++
    if (to >= net.gpus) {
      if (phase === 156) xoff++
      if (phase === 188) xon++
      // Received pause state follows the controlled direction's link delay.
      const received = (phase + 320 - delay) % 320
      if (received >= 156 && received < 188) paused |= 8
    }
  }
  const load = net.slice ? 0.72 + 0.26 * peak : 0.12 + 0.86 * peak
  const busy = Math.round(net.lookahead * load)
  const wait = 2000 + Math.round(58000 * peak)
  return { busy, wait, marks, xoff, xon, paused, payloads: members.length }
}

// Stagger traffic bursts across directions. Switches mark on egress and send
// commands on controlled ingress. Apply each command only after its link delay.
function sample(net, i, r) {
  const row = net.rows[i]
  if (net.portSamples || (net.slice && row.length === 1)) return portSample(net, i, r)
  let busy = 0,
    wait = 0,
    marks = 0,
    xoff = 0,
    xon = 0,
    paused = 0
  let payloads = 0
  for (let j = 0; j < row.length; j++) {
    const { from, to, delay = 1 } = net.links[row[j]]
    const phase = (r + 13 * i + (j % 8)) % 128
    const load = Math.max(0, 100 - 2 * Math.abs(phase - 50))
    if (load) payloads++
    busy = Math.max(busy, load)
    wait = Math.max(wait, 1000 * Math.max(0, 12 - Math.abs(phase - 54)))
    if (from >= net.gpus && phase === 49) marks++
    if (to >= net.gpus) {
      if (phase === 52) xoff++
      if (phase === 60) xon++
      if (phase >= 52 + delay && phase < 60 + delay) paused |= 1 << (j % 8)
    }
  }
  return { busy: (busy * net.lookahead) / 100, wait, marks, xoff, xon, paused, payloads }
}

function round(record, net, r, prefix) {
  const b = record(2, 88 + 32 * net.rows.length)
  put(b, 32, r)
  put(b, 40, r * net.lookahead)
  put(b, 48, (r + 1) * net.lookahead)
  let messages = 0
  for (let i = 0; i < net.rows.length; i++) {
    const row = sample(net, i, r)
    const p = 88 + 32 * i
    put(b, p, row.busy)
    put(b, p + 8, row.wait)
    b.writeUInt32LE(row.marks, p + 16)
    b.writeUInt32LE(row.xoff, p + 20)
    b.writeUInt32LE(row.xon, p + 24)
    b[p + 28] = row.paused
    messages += row.xoff + row.xon + row.payloads
    const s = prefix.rows[i]
    s.busy += row.busy
    s.marks += row.marks
    s.xoff += row.xoff
    s.xon += row.xon
    s.wait = row.wait
    s.paused = row.paused
  }
  const events = net.links.length + 2 * messages
  prefix.events += events
  prefix.messages += messages
  put(b, 64, events)
  put(b, 72, messages)
  let digest = fnv(b.subarray(32, 80), prefix.digest)
  for (let p = 88; p < b.length; p += 32) digest = fnv(b.subarray(p, p + 29), digest)
  put(b, 80, digest)
  prefix.digest = digest
  return b
}

function snapshot(record, next, prefix, lookahead) {
  const b = record(4, 96 + prefix.rows.length * 80)
  put(b, 32, next)
  put(b, 40, next * lookahead)
  put(b, 56, prefix.events)
  put(b, 72, prefix.messages)
  put(b, 88, prefix.digest)
  for (const [i, s] of prefix.rows.entries()) {
    const p = 96 + i * 80
    put(b, p, s.busy)
    put(b, p + 16, s.wait)
    b[p + 24] = s.paused
    put(b, p + 32, s.marks)
    put(b, p + 48, s.xoff)
    put(b, p + 64, s.xon)
  }
  return b
}

export function generate(options) {
  return Array.from(recordStream(options))
}

// A live client only needs one record at a time, even on long feeds.
export function* recordStream({
  topology,
  slice = false,
  leaves,
  spines,
  gpusPerLeaf,
  gpus = 8,
  rounds = 20,
  provisional = false,
  retry = false,
  gap = false,
} = {}) {
  if (!Number.isInteger(gpus) || gpus < 1 || gpus > 2048) throw RangeError('Expected 1–2048 GPUs')
  if (!Number.isInteger(rounds) || rounds < (retry || gap ? 1 : 0) || rounds > 20_000)
    throw RangeError('Expected up to 20,000 rounds and at least one for retry or loss')
  const net = network(topology, gpus, slice, { leaves, spines, gpusPerLeaf })
  net.lookahead ??= 100 // 64 B at 8 Gb/s plus 36 ns propagation
  const end = rounds * net.lookahead
  const first = Math.floor(rounds / 3)
  const next = Math.ceil((2 * rounds) / 3)
  const run = randomBytes(8)
  let seq = 0
  // Only emitted records consume sequence numbers, including GAP and SNAPSHOT.
  function emit(b) {
    put(b, 24, seq++)
    return b
  }
  for (let attempt = 0; attempt <= Number(retry); attempt++) {
    const failed = retry && attempt === 0
    function record(tag, size) {
      const b = Buffer.alloc(size)
      b.write('DVIZ')
      b.writeUInt16LE(1, 4)
      b[6] = tag
      b[7] = Number(tag !== 5 && (failed || provisional))
      b.writeUInt32LE(size, 8)
      b.writeUInt32LE(attempt, 12)
      b.set(run, 16)
      return b
    }
    yield emit(dictionary(record, net, end))
    const prefix = {
      digest: seed(net, end),
      events: 0,
      messages: 0,
      rows: net.rows.map(() => ({ busy: 0, marks: 0, xoff: 0, xon: 0 })),
    }
    for (let r = 0; r < (failed ? 1 : rounds); r++) {
      // Advance the digest and totals even when shedding this observation.
      const b = round(record, net, r, prefix)
      if (failed || !gap || r < first || r >= next) yield emit(b)
      else if (r + 1 === next) {
        const hole = record(3, 52)
        put(hole, 32, first)
        put(hole, 40, next)
        hole.writeUInt32LE(1, 48)
        yield emit(hole)
        yield emit(snapshot(record, next, prefix, net.lookahead))
      }
    }
    if (failed) {
      const invalidate = record(6, 36)
      invalidate.writeUInt32LE(1, 32)
      yield emit(invalidate)
    } else {
      const result = record(5, 96)
      put(result, 32, rounds)
      put(result, 40, prefix.events)
      put(result, 56, prefix.messages)
      put(result, 72, prefix.digest)
      fingerprint(result, 80, `mock-state-${net.id}-${end}`)
      yield emit(result)
    }
  }
}

if (import.meta.main) {
  const { values, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      topology: { type: 'string' },
      slice: { type: 'boolean' },
      gpus: { type: 'string', default: '8' },
      rounds: { type: 'string', default: '20' },
      provisional: { type: 'boolean' },
      retry: { type: 'boolean' },
      gap: { type: 'boolean' },
    },
  })
  if (positionals.length !== 1) throw Error('Expected one output file')
  const records = generate({ ...values, gpus: Number(values.gpus), rounds: Number(values.rounds) })
  writeFileSync(positionals[0], Buffer.concat(records))
}
