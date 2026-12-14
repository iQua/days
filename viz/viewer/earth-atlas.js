// Natural Earth v4.1.0 Admin 0, distributed in world-atlas 2.0.2. The merged
// land and adjacent countries share the same quantised arcs at each scale.
import { feature, mesh } from './node_modules/topojson-client/src/index.js'
import earcut from './node_modules/three/src/extras/lib/earcut.js'
import { project } from './layout.js'

function unwrap(path) {
  let prev = path[0][0]
  return path.map(([x, y]) => {
    prev = x + 360 * Math.round((prev - x) / 360)
    return [prev, y]
  })
}

// Bisect in lon/lat before triangulation. A transcontinental triangle would
// tunnel through the ocean. With one-degree cells, sag is < .008 at R=100.
function split(ring, axis, cut) {
  const halves = [[], []]
  let a = ring.at(-1)
  for (const b of ring) {
    if ((a[axis] - cut) * (b[axis] - cut) < 0) {
      const f = (cut - a[axis]) / (b[axis] - a[axis])
      const p = [a[0] + f * (b[0] - a[0]), a[1] + f * (b[1] - a[1])]
      p[axis] = cut
      halves[0].push(p)
      halves[1].push(p)
    }
    if (b[axis] <= cut) halves[0].push(b)
    if (b[axis] >= cut) halves[1].push(b)
    a = b
  }
  return halves
}

function cells(rings, emit) {
  const lo = [Infinity, Infinity],
    hi = [-Infinity, -Infinity]
  for (const p of rings[0]) {
    for (let j = 0; j < 2; j++) {
      lo[j] = Math.min(lo[j], p[j])
      hi[j] = Math.max(hi[j], p[j])
    }
  }
  const axis = hi[0] - lo[0] > hi[1] - lo[1] ? 0 : 1
  if (hi[axis] - lo[axis] <= 1) {
    emit(rings)
    return
  }
  const cut = Math.round((lo[axis] + hi[axis]) / 2)
  const halves = rings.map(r => split(r, axis, cut))
  for (const side of [0, 1]) {
    if (halves[0][side].length < 3) continue
    cells(
      halves.map(h => h[side]).filter(r => r.length >= 3),
      emit,
    )
  }
}

function batch() {
  return { xyz: [], indices: [] }
}

export function buildAtlas(data, detailed) {
  const tiles = new Map()
  function tile([x, y]) {
    const key = detailed ? (Math.floor((x + 540) / 30) % 12) + 12 * Math.floor((y + 90) / 30) : 0
    if (!tiles.has(key)) tiles.set(key, { land: batch(), coast: batch(), border: batch() })
    return tiles.get(key)
  }
  function fill(rings) {
    const { xyz, indices } = tile(rings[0][0]).land
    const offset = xyz.length / 3
    const coords = [],
      holes = []
    for (const ring of rings) {
      if (coords.length) holes.push(coords.length / 2)
      for (const [x, y] of ring) {
        coords.push(x, y)
        xyz.push(...project(y, x))
      }
    }
    for (const i of earcut(coords, holes)) indices.push(offset + i)
  }
  function stroke(path, kind) {
    let prev, index
    for (let i = 1; i < path.length; i++) {
      const [x, y] = path[i - 1],
        [u, v] = path[i]
      const line = tile(path[i - 1])[kind]
      if (prev !== line) {
        index = line.xyz.length / 3
        line.xyz.push(...project(y, x))
        prev = line
      }
      const n = Math.max(1, Math.ceil(Math.hypot(u - x, v - y)))
      for (let j = 1; j <= n; j++) {
        line.xyz.push(...project(y + ((v - y) * j) / n, x + ((u - x) * j) / n))
        line.indices.push(index, index + 1)
        index++
      }
    }
  }

  const land = feature(data, data.objects.land).features[0].geometry.coordinates
  for (const polygon of land) {
    const rings = polygon.map(unwrap)
    for (const ring of rings) stroke(ring, 'coast')
    const outer = rings[0]
    // Antarctica wraps once around the pole. Close via the pole only for
    // triangulation, never draw that meridian as a coastline.
    if (Math.abs(outer.at(-1)[0] - outer[0][0]) > 180) outer.push([outer.at(-1)[0], -90], [outer[0][0], -90])
    cells(rings, fill)
  }
  const borders = mesh(data, data.objects.countries, (a, b) => a !== b)
  for (const path of borders.coordinates) stroke(unwrap(path), 'border')
  for (const [key, t] of tiles) {
    for (const b of Object.values(t)) {
      b.xyz = new Float32Array(b.xyz)
      b.indices = new Uint32Array(b.indices)
    }
    if (detailed) t.center = project(30 * Math.floor(key / 12) - 75, 30 * (key % 12) - 165)
  }
  return [...tiles.values()]
}

// Decode off the render thread. A missing day map is the usual cold install,
// so only request the remaining layers once we know the cache is present.
export async function imagery(quality) {
  const width = quality === 'low' ? 2048 : quality === 'medium' ? 4096 : 8192
  const maps = {}
  async function read(name, size = width) {
    const response = await fetch('./earth-cache/' + name + '.bin')
    if (!response.ok) throw Error(name + ' unavailable')
    maps[name] = await createImageBitmap(await response.blob(), {
      imageOrientation: 'flipY',
      resizeWidth: size,
      resizeHeight: size / 2,
      resizeQuality: 'high',
    })
  }
  try {
    await read('day')
    const detail = Math.min(width, 4096)
    const jobs = [read('night'), read('mask', detail), read('clouds')]
    if (width > 2048) jobs.push(read('height', detail))
    if (width === 8192) jobs.push(read('region'))
    const results = await Promise.allSettled(jobs)
    if (results.every(r => r.status === 'fulfilled')) return maps
  } catch {
    // Missing or undecodable day image.
  }
  for (const bitmap of Object.values(maps)) bitmap.close()
  return null
}
