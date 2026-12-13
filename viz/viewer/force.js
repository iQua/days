// Normalize the coordinate differences, not the raw coordinates. Even a tiny
// y extent remains visible if all x values happen to equal Number.MAX_VALUE.
export function fit(points) {
  const lo = [Infinity, Infinity, Infinity]
  const hi = [-Infinity, -Infinity, -Infinity]
  for (const p of points) {
    for (let i = 0; i < 3; i++) {
      lo[i] = Math.min(lo[i], p[i])
      hi[i] = Math.max(hi[i], p[i])
    }
  }
  // Halve extreme coordinates before subtracting, then normalize before
  // centering so even a one-subnormal-unit span has a representable midpoint.
  const extreme = lo.some(
    (v, i) => v !== hi[i] && Math.max(Math.abs(v), Math.abs(hi[i])) > Number.MAX_VALUE / 2,
  )
  const scale = extreme ? 0.5 : 1
  const spans = lo.map((v, i) => hi[i] * scale - v * scale)
  const extent = Math.max(...spans) || 1
  let radius = 0
  const normalized = points.map(p => {
    const q = p.map((v, i) => (v * scale - lo[i] * scale) / extent - spans[i] / extent / 2)
    radius = Math.max(radius, Math.hypot(...q))
    return q
  })
  return normalized.map(p => p.map(v => v * (100 / (radius || 1))))
}

export function distances(graph, sources) {
  const depth = new Int32Array(graph.length).fill(-1)
  const queue = [...sources]
  for (const i of sources) depth[i] = 0
  for (const i of queue) {
    for (const j of graph[i]) {
      if (depth[j] >= 0) continue
      depth[j] = depth[i] + 1
      queue.push(j)
    }
  }
  return depth
}

// Three landmark distances already put neighbors near each other before the
// worker starts. Orthogonalize the axes to avoid a flat initial projection.
export function landmarks(graph, seed) {
  function random() {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0
    return seed / 2 ** 32
  }
  const n = graph.length
  const axes = []
  for (let k = 0; k < 3; k++) {
    const depth = distances(graph, [Math.floor(random() * n)])
    const x = Float64Array.from(depth, d => d + random() * 0.8)
    const mean = x.reduce((a, b) => a + b, 0) / n
    for (let i = 0; i < n; i++) x[i] -= mean
    for (const axis of axes) {
      let dot = 0
      for (let i = 0; i < n; i++) dot += x[i] * axis[i]
      for (let i = 0; i < n; i++) x[i] -= dot * axis[i]
    }
    const length = Math.sqrt(x.reduce((a, b) => a + b * b, 0))
    if (length > 1e-8) for (let i = 0; i < n; i++) x[i] /= length
    axes.push(x)
  }
  return fit(graph.map((_, i) => axes.map(axis => axis[i])))
}

// Short-range repulsion on a spatial grid and springs along actual edges.
// Fixed iteration counts make intermediate frames independent of worker load.
export function refine(graph, points, publish) {
  const size = 135 / Math.cbrt(graph.length)
  const force = points.map(() => [0, 0, 0])
  // Leave a one-cell border for the 26 neighbor offsets. Insert each point
  // after checking its neighbors, applying each repulsion just once.
  const half = Math.ceil(128 / size)
  const side = 2 * half + 3
  const head = new Int32Array(side ** 3)
  const next = new Int32Array(points.length)
  const bin = x => Math.max(1, Math.min(side - 2, Math.floor(x / size) + half + 1))
  const neighbors = []
  for (let x = -1; x <= 1; x++)
    for (let y = -1; y <= 1; y++) for (let z = -1; z <= 1; z++) neighbors.push(x + side * y + side * side * z)
  for (let step = 1; step <= 60; step++) {
    head.fill(-1)
    for (let i = 0; i < points.length; i++) {
      const [x, y, z] = points[i]
      let dx = -0.002 * x,
        dy = -0.002 * y,
        dz = -0.002 * z
      const key = bin(x) + side * bin(y) + side * side * bin(z)
      for (const offset of neighbors) {
        for (let j = head[key + offset]; j !== -1; j = next[j]) {
          const p = points[j]
          const u = x - p[0],
            v = y - p[1],
            w = z - p[2]
          const d2 = u * u + v * v + w * w
          if (d2 >= size * size) continue
          const factor = 0.21 * (size / Math.sqrt(d2 + 1e-9) - 1)
          dx += u * factor
          dy += v * factor
          dz += w * factor
          force[j][0] -= u * factor
          force[j][1] -= v * factor
          force[j][2] -= w * factor
        }
      }
      next[i] = head[key]
      head[key] = i
      const spring = 0.18 / Math.max(1, graph[i].length)
      for (const j of graph[i]) {
        const p = points[j]
        dx += (p[0] - x) * spring
        dy += (p[1] - y) * spring
        dz += (p[2] - z) * spring
      }
      force[i][0] = dx
      force[i][1] = dy
      force[i][2] = dz
    }
    for (let i = 0; i < points.length; i++) {
      const [dx, dy, dz] = force[i]
      const rate = Math.min(1 - step / 80, size / (Math.sqrt(dx * dx + dy * dy + dz * dz) + 1e-9))
      points[i][0] += rate * dx
      points[i][1] += rate * dy
      points[i][2] += rate * dz
    }
    if (step === 8 || step === 24 || step === 60) publish(fit(points), step === 60)
  }
}
