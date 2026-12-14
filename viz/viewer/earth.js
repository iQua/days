import * as T from 'three'
import { LineSegments2 } from 'three/addons/lines/LineSegments2.js'
import { LineSegmentsGeometry } from 'three/addons/lines/LineSegmentsGeometry.js'
import { LineMaterial } from 'three/addons/lines/LineMaterial.js'
import { project } from './layout.js'
import { planet, geography, satellite } from './earth-surface.js'

const dotColor = '#487e9e'
const coast = '#407897'
const grid = '#183753'
let atlas

// Split the source rings once in geographic coordinates. Each seam crossing
// toggles the land mask at the left edge, including around the south pole.
function shorelines(rings) {
  const paths = []
  const seam = []
  for (const ring of rings) {
    let path = [ring[0]]
    for (const [x, y] of ring.slice(1)) {
      const [a, b] = path.at(-1)
      if (Math.abs(x - a) > 180) {
        const edge = Math.sign(a) * 180
        const span = x + 2 * edge - a
        const lat = span ? b + ((y - b) * (edge - a)) / span : b
        seam.push(lat)
        if (a !== edge) path.push([edge, lat])
        if (path.length > 1) paths.push(path)
        path = [[-edge, lat]]
        if (x === -edge && y === lat) continue
      }
      path.push([x, y])
    }
    if (path.length > 1) paths.push(path)
  }
  return { paths, seam }
}

// Scanline even-odd fill. Reduce samples near the poles on the sphere to
// preserve the spacing of the dots in world units.
function landDots(paths, seam, map) {
  const dots = []
  const rows = map ? 180 : 300
  const cuts = Array.from({ length: rows }, () => [])
  const row = y => Math.ceil(((y + 90) * rows) / 180 - 0.5)
  const latitude = i => ((i + 0.5) * 180) / rows - 90
  for (const path of paths) {
    for (let i = 1; i < path.length; i++) {
      const [x, y] = path[i - 1]
      const [a, b] = path[i]
      const last = row(Math.max(y, b))
      for (let j = row(Math.min(y, b)); j < last; j++) {
        cuts[j].push(x + ((a - x) * (latitude(j) - y)) / (b - y))
      }
    }
  }
  cuts.forEach((xs, i) => {
    const lat = latitude(i)
    const columns = Math.round(2 * rows * (map ? 1 : Math.cos((lat * Math.PI) / 180)))
    xs.sort((a, b) => a - b)
    let inside = seam.filter(y => y > lat).length % 2
    let k = 0
    for (let j = 0; j < columns; j++) {
      const lon = ((j + 0.5) * 360) / columns - 180
      while (k < xs.length && xs[k] <= lon) {
        inside = !inside
        k++
      }
      if (inside) dots.push(project(lat, lon, map))
    }
  })
  return dots
}

// The flat projection and overview paths use the physical coastlines.
// Detailed globe rendering uses the shared Admin 0 land and border arcs.
function linesFor(paths, map) {
  const lines = []
  function add(path, color, width) {
    const points = []
    for (let i = 1; i < path.length; i++) {
      const [x, y] = path[i - 1],
        [a, b] = path[i]
      const n = map ? 1 : Math.max(1, Math.ceil(Math.hypot(a - x, b - y) / 0.8))
      for (let j = 0; j < n; j++) points.push(project(y + ((b - y) * j) / n, x + ((a - x) * j) / n, map))
    }
    const [lon, lat] = path.at(-1)
    points.push(project(lat, lon, map))
    lines.push({ points, color, width })
  }
  for (let x = -180; x < 180; x += 15)
    add(
      [
        [x, -90],
        [x, 90],
      ],
      grid,
      0.55,
    )
  for (let y = -75; y < 90; y += 15)
    add(
      [
        [-180, y],
        [0, y],
        [180, y],
      ],
      grid,
      0.55,
    )
  if (map)
    add(
      [
        [-180, -90],
        [0, -90],
        [180, -90],
        [180, 90],
        [0, 90],
        [-180, 90],
        [-180, -90],
      ],
      coast,
      0.8,
    )
  for (const path of paths) add(path, coast, 0.8)
  return lines
}

function elevated([x, y, z], map) {
  return map ? [x, y, 0.015] : [x * 1.0002, y * 1.0002, z * 1.0002]
}

function lineBatch(lines, color, map) {
  const vertices = []
  for (const line of lines) {
    if (line.color !== color) continue
    const points = line.points.map(p => elevated(p, map))
    for (let i = 1; i < points.length; i++) vertices.push(...points[i - 1], ...points[i])
  }
  const geometry = new LineSegmentsGeometry().setPositions(vertices)
  const linewidth = lines.find(line => line.color === color).width
  return new LineSegments2(geometry, new LineMaterial({ color, linewidth, depthWrite: false }))
}

// Instanced tangent planes carrying an analytic disc, with no sprite atlas.
function stipple(dots, map) {
  const material = new T.ShaderMaterial({
    transparent: true,
    depthWrite: false,
    uniforms: { ink: { value: new T.Color(dotColor) }, alpha: { value: map ? 1 : 0.32 } },
    vertexShader: `
      #include <common>
      #include <logdepthbuf_pars_vertex>
      varying vec2 offset;
      void main() {
        offset = 2. * uv - 1.;
        gl_Position = projectionMatrix * modelViewMatrix * instanceMatrix * vec4(position, 1.);
        #include <logdepthbuf_vertex>
      }`,
    fragmentShader: `
      #include <logdepthbuf_pars_fragment>
      uniform vec3 ink; uniform float alpha;
      varying vec2 offset;
      void main() {
        float d = length(offset);
        float w = max(.001, .5 * fwidth(d));
        gl_FragColor = vec4(ink, alpha*(1. - smoothstep(.72 - w, .72 + w, d)));
        #include <logdepthbuf_fragment>
        #include <colorspace_fragment>
      }`,
  })
  const size = map ? 0.36 : 0.27
  const dotsMesh = new T.InstancedMesh(new T.PlaneGeometry(size, size), material, dots.length)
  dotsMesh.boundingSphere = new T.Sphere(new T.Vector3(), 114)
  const plane = new T.Object3D()
  const front = new T.Vector3(0, 0, 1)
  const normal = new T.Vector3()
  dots.forEach((p, i) => {
    plane.position.fromArray(elevated(p, map))
    if (!map) plane.quaternion.setFromUnitVectors(front, normal.fromArray(p).normalize())
    plane.updateMatrix()
    dotsMesh.setMatrixAt(i, plane.matrix)
  })
  return dotsMesh
}

async function loadLand() {
  const response = await fetch('/node_modules/world-atlas/land-110m.json')
  if (!response.ok) throw Error('Could not load the world coastline')
  const data = await response.json()
  const land = globalThis.topojson.feature(data, data.objects.land)
  const { paths, seam } = shorelines(land.features[0].geometry.coordinates.flat())
  return { paths, seam, lines: linesFor(paths, false), dots: landDots(paths, seam, false) }
}

// Selecting a new demo replaces the query. Keep the launch quality for
// the life of this viewer, including when returning from another layout.
const quality = new URLSearchParams(globalThis.location?.search).get('quality') ?? 'high'
let overview, detail

function loadAtlas() {
  return new Promise((resolve, reject) => {
    const url = new URL('./earth-worker.js', import.meta.url)
    url.searchParams.set('quality', quality)
    const worker = new Worker(url, { type: 'module' })
    worker.onmessage = ({ data: { tiles, scale, maps } }) => {
      // Reuse only the vector atlas. Each surface owns its decoded images.
      if (maps) resolve({ maps })
      else if (scale === 110) {
        overview = { tiles }
        resolve(overview)
      } else detail = tiles
    }
    worker.onerror = event => reject(Error(event.message))
  })
}

export async function earth(map = false) {
  const eye = { value: new T.Vector3(0, 0, 302) }
  const group = new T.Group()
  const data = map || typeof Worker === 'undefined' ? null : overview ?? (await loadAtlas())
  if (data?.maps) {
    const { mesh, update } = satellite(eye, data.maps)
    group.add(mesh)
    group.addEventListener('added', () => {
      mesh.material.uniforms.siteCount.value = group.parent.userData.siteCount ?? 0
    })
    return { group, update }
  }
  const tiles = data?.tiles
  const base = await (atlas ??= loadLand())
  const lines = map ? linesFor(base.paths, true) : base.lines
  const dots = map ? landDots(base.paths, base.seam, true) : base.dots
  const points = stipple(dots, map)
  points.renderOrder = -7
  group.add(points)
  const result = { group, lines, dots, dotColor }
  if (map) {
    group.add(
      new T.Mesh(
        new T.PlaneGeometry(200, 100),
        new T.MeshBasicMaterial({ color: '#091d36', side: T.DoubleSide }),
      ),
      lineBatch(lines, grid, true),
      lineBatch(lines, coast, true),
    )
    return result
  }
  group.add(...planet(eye))
  const low = tiles && geography(tiles, eye)
  if (low) group.add(low.group)
  let high, start
  function update(position, camera) {
    eye.value.copy(position)
    const altitude =
      ((position.length() - 100) * Math.tan((camera.fov * Math.PI) / 360)) / Math.tan((22 * Math.PI) / 180)
    const close = 1 - T.MathUtils.smoothstep(altitude, 44, 97)
    if (close > 0 && detail && !high) {
      high = geography(detail, eye)
      group.add(high.group)
      start = performance.now()
    }
    // Fade detailed land in over the low layer before retiring coarse land.
    // Do this also if the camera arrives before the worker completes.
    const fade = high ? close * T.MathUtils.smoothstep(performance.now() - start, 0, 350) : 0
    low?.update(Math.min(1, 2 * (1 - fade)), 1 - fade)
    high?.update(Math.min(1, 2 * fade), fade)
    const stippleAlpha = T.MathUtils.smoothstep(altitude, 72, 135)
    points.visible = stippleAlpha > 0
    points.material.uniforms.alpha.value = 0.32 * stippleAlpha
  }
  return { ...result, update }
}
