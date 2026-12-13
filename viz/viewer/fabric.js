import { arc } from './layout.js'

export function pointAt(points, t) {
  const v = t * (points.length - 1)
  const i = Math.min(points.length - 2, Math.floor(v))
  return points[i].map((x, k) => x + (points[i + 1][k] - x) * (v - i))
}

export function firstForwardRoute(routes = []) {
  const index = routes.findIndex(route => route.forward.length > 0)
  return index < 0 ? null : { type: 'route', index }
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

// Paths belong to physical directions. An aggregate has no position
// unless the layout reserves a separate strip for it.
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
    for (const index of members) {
      const l = d.links[index]
      const source = d.lps[l.sender].hw
      const target = l.to
      const a = positions[source],
        b = positions[target]
      const key = source + ':' + target
      const parallel = counts.get(key) - 1
      counts.set(key, parallel)
      const lane = neutral ? 0 : parallel + (d.n_links > 250 ? 0.42 : 1.1)
      const strips = geo
        ? arc(a, b, kind === 'map', {
            port: kind === 'globe',
            maxSteps: neutral && kind === 'globe' ? 48 : Infinity,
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
      strips.forEach((points, part) =>
        edges.push({ index, row, source, target, points, neutral, lane, part }),
      )
    }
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
