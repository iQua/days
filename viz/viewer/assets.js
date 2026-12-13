import * as T from 'three'
import { foreground } from './picking.js'
import { RoundedBoxGeometry } from 'three/addons/geometries/RoundedBoxGeometry.js'
import { metal } from './atmosphere.js'
import { place } from './world.js'

const dark = 0x091426,
  edge = 0x45627c,
  steel = 0x7796ac,
  white = 0xc6d6de
const aqua = 0x51fff4,
  blue = 0x16a1ed,
  gold = 0xffac41

// Map a world plan into reusable instanced parts. All local coordinates
// follow the pod's +Z service aisle. Port anchors are shared with the links.
export function installPlatforms(layer, plan) {
  const batches = new Map()
  const block = new T.BoxGeometry()
  const housing = new RoundedBoxGeometry(1, 1, 1, 1, 0.044)
  const dialFace = foreground(metal())
  const body = metal(),
    lit = new T.MeshBasicMaterial({ toneMapped: false })
  const drum = new T.CylinderGeometry(1, 1, 1, 64)
  const v = new T.Object3D(),
    color = new T.Color()
  // Collect the same transformed parts we instance, keeping each deck,
  // gateway and tower separate so the space above an aisle stays open.
  const solids = []
  let solid
  function beginSolid() {
    solid = { bounds: new T.Box3(), parts: [] }
    solids.push(solid)
  }
  function add(geometry, material, xyz, yaw, w, h, l, tint, item) {
    const key = geometry.id + '-' + material.id
    if (!batches.has(key)) batches.set(key, { geometry, material, parts: [] })
    v.position.fromArray(xyz)
    v.rotation.set(0, yaw, 0)
    v.scale.set(w, h, l)
    v.updateMatrix()
    const matrix = v.matrix.clone()
    if (solid && geometry.type !== 'TorusGeometry') {
      if (!geometry.boundingBox) geometry.computeBoundingBox()
      solid.bounds.union(geometry.boundingBox.clone().applyMatrix4(matrix))
      // Preserve the openings around the leaf and spine front panels.
      solid.parts.push({ localBox: geometry.boundingBox, matrix, cylinder: geometry === drum })
    }
    batches.get(key).parts.push([matrix, tint, item])
  }
  function part(p, x, y, z, w, h, l, tint, light = false, item) {
    const shape = !light && Math.min(w, h, l) > 0.155 && Math.max(w, h, l) > 1.58 ? housing : block
    add(shape, item ? dialFace : light ? lit : body, place(p, x, y, z), p.angle, w, h, l, tint, item)
  }
  function disc(r, y, h, tint, light = false) {
    add(drum, light ? lit : body, [0, y, 0], 0, r, h, r, tint)
  }
  function orbit(r, y, thickness, tint) {
    const t = new T.TorusGeometry(r, thickness, 6, 160)
    t.rotateX(Math.PI * 0.5)
    add(t, lit, [0, y, 0], 0, 1, 1, 1, tint)
  }
  function deck(p) {
    // Cantilevered, stepped base, service rails and toe lighting.
    part(p, 0, -1.28, 9, 14.9, 1.5, 22.4, dark)
    part(p, 0, -0.65, 9, 15.68, 0.26, 23.28, blue, true)
    part(p, 0, -0.28, 9, 15.9, 0.54, 23.5, edge)
    part(p, 0, 0.015, 9, 15.56, 0.05, 23.22, 0x24384c)
    for (const sign of [-1, 1]) {
      part(p, sign * 2.57, 0.063, 11, 0.12, 0.06, 18.5, steel)
      part(p, sign * 7.94, -0.55, 9, 0.1, 0.15, 21, aqua, true)
      part(p, sign * 7.88, 0.14, 11, 0.2, 0.26, 18, dark)
      part(p, sign * 6.43, -0.36, 20.8, 2.6, 0.82, 0.17, dark)
      part(p, sign * 6.43, -0.36, 20.9, 2.1, 0.16, 0.06, aqua, true)
      for (let j = 0; j < 18; j++) {
        part(p, sign * 2.12, 0.067, 3 + j, 0.32, 0.045, 0.05, j % 4 === 0 ? aqua : steel, j % 4 === 0)
      }
    }
    for (let j = 0; j < 10; j++) part(p, 0, 0.057, 2.9 + j * 1.83, 3.7, 0.032, 1.78, 0x324457)
  }
  function gateway(p) {
    part(p, 0, 3.13, -1.24, 8.98, 6.15, 1.15, dark)
    part(p, 0, 4.43, 0.56, 8.98, 3.56, 2.54, dark)
    part(p, 0, 0.77, 0.56, 8.98, 1.48, 2.58, dark)
    part(p, 0, 4.44, 1.86, 0.93, 3.48, 0.22, edge)
    for (let j = 0; j < 8; j++) {
      part(p, 0, 3.27 + 0.28 * j, 2, 0.53, 0.222, 0.11, dark)
      part(p, 0, 3.27 + 0.28 * j, 2.06, 0.37, 0.053, 0.04, j % 4 ? edge : blue, j % 4 === 0)
    }
    part(p, 0, 5.75, 2.06, 0.33, 0.33, 0.06, gold)
    for (let j = 0; j < 13; j++) {
      part(p, 0, 6.57, -1.28 + 0.2 * j, 1, 0.115, 0.134, dark)
    }
    for (const s of [-1, 1]) {
      part(p, 4.58 * s, 3.33, 0, 0.6, 5.78, 4.1, edge)
      part(p, 4.9 * s, 3.61, 0, 0.13, 4.78, 3.32, dark)
      for (let k = 0; k < 9; k++) part(p, 4.93 * s, 3.64, -1.44 + 0.36 * k, 0.19, 4.27, 0.17, edge)
      part(p, 4.92 * s, 1, 0, 0.24, 0.12, 3.28, gold, true)
      part(p, 4.94 * s, 5.96, 0, 0.15, 0.1, 2.87, aqua, true)
      part(p, 3.34 * s, 6.56, 0.36, 1.42, 0.27, 2.27, dark)
      for (let j = 0; j < 6; j++) part(p, 3.34 * s, 6.71, -0.35 + 0.27 * j, 1.1, 0.09, 0.14, steel)
      part(p, 2.08 * s, 6.56, 0.03, 0.1, 0.11, 2.28, white)
      part(p, 1.42 * s, 6.54, 0.5, 0.84, 0.22, 1.17, dark)
      part(p, 1.42 * s, 6.677, 0.5, 0.46, 0.07, 0.84, s > 0 ? gold : aqua, true)
      part(p, 4.58 * s, 3.52, 2.07, 0.22, 5.14, 0.05, dark)
      part(p, 4.58 * s, 4.94, 2.11, 0.09, 1.68, 0.05, aqua, true)
      part(p, 3.45 * s, 4.38, 1.895, 1.26, 3.24, 0.19, edge)
      for (let j = 0; j < 14; j++) part(p, 3.45 * s, 3.11 + j * 0.19, 2.03, 1.01, 0.087, 0.14, dark)
      part(p, 2.66 * s, 4.39, 2, 0.14, 3.21, 0.17, white)
      part(p, 2.5 * s, 4.39, 2, 0.04, 3.21, 0.17, blue, true)
      // Recessed transceiver cages with independent gauge windows.
      part(p, s * 1.42, 4.55, 1.93, 1.79, 3.36, 0.3, steel)
      part(p, s * 1.42, 4.55, 2.06, 1.62, 3.19, 0.16, dark)
      // Partition the actual gauge window hit by its measured slots.
      const bank = s > 0 ? p.tx : p.rx
      // Instance the visible slot faces themselves. The unmeasured
      // border still writes depth, with no owner.
      const face = (x, width, item) => part(p, x, 4.54, 2.157, width, 2.53, 0.04, 0x2d475d, false, item)
      if (!bank.length) face(s * 1.42, 1.35)
      else {
        for (const q of bank) face(q.x, q.pitch, { type: 'link', index: q.index, row: q.row, panel: true })
        const border = (1.35 - bank.length * bank[0].pitch) / 2
        for (const side of [-1, 1]) face(s * 1.42 + (side * (1.35 - border)) / 2, border)
      }
      for (const x of [0.63, 2.21]) part(p, s * x, 4.57, 2.146, 0.022, 2.53, 0.025, s > 0 ? gold : blue, true)
      for (let j = 0; j < 9; j++) part(p, s * 1.42 - 0.6, 3.62 + j * 0.222, 2.191, 0.039, 0.122, 0.021, steel)
      for (const z of [2.05, 2.16]) part(p, s * 3.39, 2.47, z, 1.09, 0.08, 0.08, gold, true)
      part(p, s * 1.42, 6.12, 2.19, 1.22, 0.055, 0.07, s > 0 ? gold : aqua, true)
      for (let j = 0; j <= 10; j++) {
        part(p, s * 1.42 + 0.59, 3.46 + 0.216 * j, 2.19, j % 5 === 0 ? 0.14 : 0.072, 0.027, 0.03, steel, true)
      }
      for (const x of [0.75, 2.09])
        for (const y of [3.08, 6.01]) {
          part(p, s * x, y, 2.163, 0.087, 0.087, 0.07, steel)
          part(p, s * x, y, 2.2, 0.056, 0.016, 0.01, dark)
        }
      part(p, s * 3.32, 1.62, 1.98, 0.3, 1.52, 0.2, gold)
    }
    part(p, 0, 6.31, 0, 9.5, 0.29, 4.11, steel)
    part(p, 0, 6.48, 0, 7.9, 0.05, 3.4, edge)
    part(p, 0, 6.54, -0.91, 6, 0.09, 0.23, aqua, true)
    part(p, 0, 2.62, 1.97, 9, 0.15, 0.22, white)
    // The switch occupies the opening below the two telemetry meters.
    part(p, 0, 1.37, 1.985, 8.8, 0.21, 0.22, steel)
    part(p, 0, 1.21, 2.09, 8.25, 0.048, 0.025, aqua, true)
    part(p, 0, 0.77, 1.96, 8.8, 0.68, 0.26, dark)
    for (let i = 0; i < 35; i++) part(p, (i - 17) * 0.233, 0.77, 2.115, 0.132, 0.39, 0.08, edge)
  }
  if (plan.pods.length) {
    for (const p of plan.pods) {
      beginSolid()
      deck(p)
      beginSolid()
      gateway(p)
    }
    beginSolid()
    for (const [r, y, h, c] of [
      [18, -2.5, 2, dark],
      [20, -1.1, 1, edge],
      [19, -0.45, 0.27, dark],
      [16, 0.12, 0.9, edge],
      [8, 2, 2, dark],
      [6.5, 8, 11, edge],
      [5.5, 15, 7, dark],
      [4.4, 18.52, 0.2, steel],
    ])
      disc(r, y, h, c)
    for (const r of [20, 18, 7]) orbit(r, -0.45, 0.085, aqua)
    disc(3.3, 19.7, 2.3, edge)
    disc(2.9, 20.92, 0.16, aqua, true)
    disc(2.6, 21.02, 0.15, dark)
    for (const r of [3.7, 5.7, 7.4]) orbit(r, 21.88 + (r - 2) * 0.36, 0.075, aqua)
    for (let i = 0; i < 80; i++) {
      const p = { angle: (i * Math.PI) / 40, radius: 19 }
      part(p, 0, -0.21, 0, 0.095, 0.17, i % 5 ? 0.67 : 1.3, i % 5 ? steel : gold, true)
    }
    for (const y of [7, 9, 12, 15, 17.8]) orbit(y < 13 ? 6.64 : 5.65, y, 0.085, blue)
    for (const p of plan.spines) {
      beginSolid()
      part(p, 0, 10.4, 0, 6.32, 19.6, 5.64, dark)
      for (let j = 0; j < 8; j++) part(p, 0, 1.67 + 2.68 * j, -2.76, 4.5, 0.2, 0.2, blue, true)
      for (const s of [-1, 1]) {
        part(p, s * 2.85, 11.7, 0.42, 0.52, 21.98, 5.46, steel)
        part(p, s * 2.85, 11.74, 3.17, 0.22, 19.9, 0.068, aqua, true)
        part(p, s * 2.49, 11.74, 3.21, 0.063, 19.9, 0.08, blue, true)
        part(p, s * 3.19, 11.74, -0.37, 0.16, 19.9, 0.26, blue, true)
      }
      for (let j = 0; j < 21; j++) {
        part(p, 0, 1.42 + j * 0.85, 2.85, 4.69, 0.76, 0.26, edge)
        part(p, 0, 1.49 + j * 0.85, 3.02, 4.19, 0.52, 0.12, dark)
        part(p, -1.62, 1.49 + j * 0.85, 3.11, 0.64, 0.085, 0.06, aqua, true)
      }

      part(p, 0, 23.16, 0, 6.83, 1.56, 6.62, steel)
      part(p, 0, 24, 0, 6.13, 0.26, 5.93, dark)
      part(p, 0, 23.07, 3.34, 5.84, 0.25, 0.06, gold, true)
      for (let x = -2; x <= 2; x++) part(p, x, 24.19, 0, 0.48, 0.12, 4, edge)
    }
    // Ground contact under the platforms, and low reflected light along
    // the deck. Analytic falloff keeps both crisp without baked maps.
    const shadows = new T.InstancedMesh(
      new T.PlaneGeometry(),
      new T.ShaderMaterial({
        depthWrite: false,
        transparent: true,
        vertexShader: `
       #include <common>
       #include <logdepthbuf_pars_vertex>
       varying vec2 p;
       void main(){
        p=2.*uv-1.;
        gl_Position=projectionMatrix*modelViewMatrix*instanceMatrix*vec4(position,1.);
        #include <logdepthbuf_vertex>
       }`,
        fragmentShader: `
       #include <logdepthbuf_pars_fragment>
       varying vec2 p;
       void main(){
         #include <logdepthbuf_fragment>
         float d=length(max(abs(p)-.5,vec2(0.)));
         gl_FragColor=vec4(.003,.008,.029,.93*(1.-smoothstep(0.,.5,d)));
       }`,
      }),
      plan.pods.length + 1,
    )
    shadows.renderOrder = -1
    for (const [i, p] of [...plan.pods, null].entries()) {
      v.position.fromArray(p ? place(p, 0, -6.9, 9) : [0, -6.9, 0])
      v.rotation.set(-Math.PI * 0.5, p?.angle || 0, 0, 'YXZ')
      v.scale.set(p ? 24 : 50, p ? 32 : 50, 1)
      v.updateMatrix()
      shadows.setMatrixAt(i, v.matrix)
    }
    layer.add(shadows)
    // Survey marks can obstruct free flight but do not frame the fleet.
    beginSolid()
    solid.floor = true
    for (let i = 0; i < 180; i++) {
      const a = { angle: (i * Math.PI) / 90, radius: 70 }
      part(a, 0, -0.98, 0, i % 5 ? 0.07 : 0.14, 0.05, i % 5 ? 0.49 : 1.47, i % 5 ? edge : steel, true)
    }
    for (const r of [22, 38, 68.4, 71.4]) orbit(r, -1, 0.034, 0x438ca0)
  }
  for (const { geometry, material, parts } of batches.values()) {
    const mesh = new T.InstancedMesh(geometry, material, parts.length)
    mesh.userData.items = parts.map(part => part[2])
    parts.forEach(([m, tint], i) => {
      mesh.setMatrixAt(i, m)
      mesh.setColorAt(i, color.set(tint))
    })
    layer.add(mesh)
  }
  return solids
}
