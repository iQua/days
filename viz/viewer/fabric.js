import { arc } from './layout.js'

export function pointAt(points, t) {
  const v = t * (points.length - 1)
  const i = Math.min(points.length - 2, Math.floor(v))
  return points[i].map((x, k) => x + (points[i + 1][k] - x) * (v - i))
}

export function focusFor(d, groups, focus) {
  if (!focus) return null
  const { type, index } = focus
  const nodes = new Set()
  const links = new Set()
  function add(i) {
    links.add(i)
    const l = d.links[i]
    nodes.add(d.lps[l.sender].hw)
    nodes.add(l.to)
  }
  if (type === 'node') {
    nodes.add(index)
    d.links.forEach((l, i) => {
      if (l.to === index || d.lps[l.sender].hw === index) add(i)
    })
  } else if (type === 'row') groups[index].forEach(add)
  else if (type === 'link') add(index)
  else d.routes[index][type === 'reverse' ? 'reverse' : 'forward'].forEach(add)
  return { nodes, links }
}

// Keep physical connectivity separate from an aggregate measurement. Mixed
// groups get a detached meter. For a shared port the meter sits on its fan.
function gauge(positions, sources, targets, row, globe) {
  const average = ids => [0, 1, 2].map(k => ids.reduce((n, i) => n + positions[i][k], 0) / ids.length)
  const a = average(sources),
    b = average(targets)
  if (globe) {
    // The Euclidean mean lies inside the earth. Anchor a short tangent
    // meter above the surface without assigning the peak to a member.
    const mean = pointAt([a, b], 0.5)
    const length = Math.hypot(...mean)
    const [x, y, z] = length > 1e-9 ? mean.map(v => v / length) : [0, 0, 1]
    const norm = Math.hypot(x, z)
    const tangent = norm > 1e-9 ? [z / norm, 0, -x / norm] : [1, 0, 0]
    return [-5, 5].map(t => [x, y, z].map((v, i) => v * 104 + t * tangent[i]))
  }
  const delta = Math.hypot(...a.map((x, i) => b[i] - x))
  const side = row % 2 ? 1 : -1
  if (delta > 6 && (sources.every(i => i === sources[0]) || targets.every(i => i === targets[0]))) {
    const span = sources.every(i => i === sources[0]) ? [0.08, 0.56] : [0.44, 0.92]
    return span.map(t => a.map((x, k) => x + (b[k] - x) * t + (k === 0 ? side * 1.25 : 0)))
  }
  const c = pointAt([a, b], 0.5)
  return [-3, 3].map(x => [c[0] + x, c[1] + side * 1.6, c[2]])
}

export function paths(d, groups, { kind, positions }) {
  const edges = []
  const geo = kind === 'map' || kind === 'globe'
  const counts = new Map()
  for (const l of d.links) {
    const key = d.lps[l.sender].hw + ':' + l.to
    counts.set(key, (counts.get(key) || 0) + 1)
  }
  groups.forEach((members, row) => {
    const neutral = members.length > 1
    const sources = [],
      targets = []
    for (const index of members) {
      const l = d.links[index]
      const source = d.lps[l.sender].hw
      const target = l.to
      sources.push(source)
      targets.push(target)
      const a = positions[source],
        b = positions[target]
      const key = source + ':' + target
      const parallel = counts.get(key) - 1
      counts.set(key, parallel)
      const lane = neutral ? 0 : parallel + (d.n_links > 250 ? 0.42 : 1.1)
      const strips = geo
        ? arc(a, b, kind === 'map', {
            port: kind === 'globe',
            maxSteps: neutral && kind === 'globe' ? 24 : Infinity,
          })
        : [[a, b]]
      // Degenerate positions stay selectable via a small loop at the port.
      if (a.every((x, i) => x === b[i])) {
        const r = 1.6 + parallel
        strips[0] = Array.from({ length: 25 }, (_, i) => {
          const t = (i * Math.PI) / 12
          return [a[0] + r * Math.sin(t), a[1] + r * (1 - Math.cos(t)), a[2]]
        })
      }
      strips.forEach((points, part) => edges.push({ index, row, source, target, points, neutral, lane, part }))
    }
    if (neutral)
      edges.push({
        row,
        peak: true,
        points: gauge(positions, sources, targets, row, kind === 'globe'),
        lane: 0,
      })
  })
  return edges
}

export function utilization(row, width) {
  return row ? Number(row.busy) / Number(width) : 0
}

export function queueScale(bytes) {
  return Math.min(1, Math.log2(1 + Number(bytes)) / 24)
}

export const colors = ['#407bab', '#33bfff', '#38ffd5', '#ffd476', '#ff662f']
export const signalColors = ['#ffde7c', '#cc88ff', '#ff7644', '#94ff85', '#ff579b']

// Order matches the queue, ECN, XOFF, XON and pause indicators.
export function signals(r) {
  return [queueScale(r.wait), r.marks, r.xoff, r.xon, r.paused]
}
