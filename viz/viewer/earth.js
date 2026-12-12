import * as T from 'three'
import { LineSegments2 } from 'three/addons/lines/LineSegments2.js'
import { LineSegmentsGeometry } from 'three/addons/lines/LineSegmentsGeometry.js'
import { LineMaterial } from 'three/addons/lines/LineMaterial.js'
import { project } from './layout.js'

const dotColor = '#487e9e'
const coast = '#407897'
const grid = '#183753'
let atlas

function ocean(map) {
  if (map) {
    return new T.Mesh(
      new T.PlaneGeometry(200, 100),
      new T.MeshBasicMaterial({ color: '#091d36', side: T.DoubleSide }),
    )
  }
  const material = new T.ShaderMaterial({
    vertexShader: `
      varying vec3 n, eye;
      void main() {
        vec4 p = modelViewMatrix * vec4(position, 1.);
        n = normalMatrix * normal;
        eye = -p.xyz;
        gl_Position = projectionMatrix * p;
      }`,
    fragmentShader: `
      varying vec3 n, eye;
      void main() {
        vec3 normal = normalize(n);
        vec3 view = isOrthographic ? vec3(0.,0.,1.) : normalize(eye);
        float rim = 1. - clamp(dot(normal, view), 0., 1.);
        float light = dot(normal, normalize(vec3(-.4,.7,1.))) * .5 + .5;
        vec3 color = mix(vec3(.014,.045,.096), vec3(.043,.137,.246), light);
        color += vec3(.01,.085,.126) * pow(rim, 2.);
        color += vec3(.22,.54,.62) * pow(rim, 15.);
        gl_FragColor = vec4(color, 1.);
      }`,
  })
  return new T.Mesh(new T.SphereGeometry(100, 512, 256), material)
}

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

// Use the same projected paths for GPU batches and vector export. Short
// chords keep the coastline above the opaque globe, including at high zoom.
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
    uniforms: { ink: { value: new T.Color(dotColor) } },
    vertexShader: `
      varying vec2 offset;
      void main() {
        offset = 2. * uv - 1.;
        gl_Position = projectionMatrix * modelViewMatrix * instanceMatrix * vec4(position, 1.);
      }`,
    fragmentShader: `
      uniform vec3 ink;
      varying vec2 offset;
      void main() {
        float d = length(offset);
        float w = max(.001, .5 * fwidth(d));
        gl_FragColor = vec4(ink, 1. - smoothstep(.72 - w, .72 + w, d));
        #include <colorspace_fragment>
      }`,
  })
  const size = map ? 0.36 : 0.6
  const dotsMesh = new T.InstancedMesh(new T.PlaneGeometry(size, size), material, dots.length)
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
  return shorelines(land.features[0].geometry.coordinates.flat())
}

export async function earth(map = false) {
  atlas ??= loadLand()
  const { paths, seam } = await atlas
  const lines = linesFor(paths, map)
  const dots = landDots(paths, seam, map)
  const group = new T.Group()
  group.add(ocean(map), lineBatch(lines, grid, map), lineBatch(lines, coast, map), stipple(dots, map))
  if (!map) {
    // Outer atmospheric scattering fades away from the limb. The ocean
    // depth buffer hides the far side while the camera moves.
    const rim = new T.Mesh(
      new T.SphereGeometry(113, 192, 96),
      new T.ShaderMaterial({
        transparent: true,
        depthWrite: false,
        side: T.BackSide,
        vertexShader: `
        varying vec3 normalEye;
        void main() {
          normalEye = normalMatrix * normal;
          gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.);
        }`,
        fragmentShader: `
        varying vec3 normalEye;
        void main() {
          float h = length(normalize(normalEye).xy) * 113. - 100.;
          gl_FragColor=vec4(.13,.66,.95,.38*exp(-.34*max(0.,h)));
        }`,
      }),
    )
    group.add(rim)
  }
  return { group, lines, dots, dotColor }
}
