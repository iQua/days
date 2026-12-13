import * as T from 'three'
import { foreground } from './picking.js'
import { metal } from './atmosphere.js'
import { dial, place, rowPitch, trayHeight } from './world.js'

// Raised floor tiles and aisle paint share the floor's single collision box.
function flooring({ rows }, network) {
  const material = new T.MeshStandardMaterial({ roughness: 0.65 })
  material.onBeforeCompile = shader => {
    shader.uniforms.hall = {
      value: new T.Vector4(rows[0].z, network.z, rows[0].width / 2, network.width / 2),
    }
    shader.vertexShader =
      'varying vec2 tile;\n' +
      shader.vertexShader.replace(
        '#include <begin_vertex>',
        `#include <begin_vertex>
      tile=(instanceMatrix*vec4(position,1.)).xz;`,
      )
    shader.fragmentShader =
      'uniform vec4 hall; varying vec2 tile;\n' +
      shader.fragmentShader.replace(
        '#include <color_fragment>',
        `#include <color_fragment>
      vec2 seam=abs(fract(tile/2.4+.5)-.5)/max(fwidth(tile/2.4),vec2(.0001));
      float line=smoothstep(.0,1.,min(seam.x,seam.y));
      float row=(hall.x-tile.y)/${rowPitch};
      float d=abs(fract(row+.5)-.5)*${rowPitch};
      vec3 paint=mod(ceil(row),2.)<1.?vec3(.06,.58,.89):vec3(.94,.44,.1);
      bool network=abs(tile.y-hall.y)<${rowPitch / 2};
      float end=abs(tile.x)-(network?hall.w:hall.z);
      float stripe=(1.-smoothstep(.085,.085+fwidth(d),abs(d-2.85)))*step(end,0.);
      float contact=smoothstep(1.8,3.35,max(d,end+2.));
      vec3 slab=mix(vec3(.024,.043,.064),vec3(.26,.32,.37),contact);
      diffuseColor.rgb=mix(slab,paint,stripe)*(.58+.42*line);`,
      )
  }
  return material
}

export function installPlatforms(layer, plan) {
  if (!plan.hall) return []
  const { width, depth, rows } = plan.hall
  const solids = [],
    batches = new Map()
  const box = new T.BoxGeometry()
  box.computeBoundingBox()
  const steel = metal(),
    panel = foreground(metal())
  // The visible tray bed can carry wire light even over a masked rack roof.
  const bed = metal()
  bed.stencilWrite = true
  bed.stencilZPass = T.ReplaceStencilOp

  function add(material, point, w, h, l, tint, item) {
    const matrix = new T.Matrix4().makeScale(w, h, l).setPosition(...point)
    // Match the instance buffer exactly, even at a grazing camera clearance.
    matrix.elements = matrix.elements.map(Math.fround)
    const bounds = box.boundingBox.clone().applyMatrix4(matrix)
    solids.push({ bounds, localBox: box.boundingBox, matrix })
    if (!batches.has(material)) batches.set(material, [])
    batches.get(material).push({ matrix, tint, item })
  }
  add(flooring(plan.hall, plan.spines[0]), [0, -0.38, 0], width, 0.76, depth, 0xffffff)
  solids[0].floor = true

  // One longitudinal run per row, with a single crossing down the centre.
  const length = rows[0].z - rows.at(-1).z + 4
  add(bed, [0, trayHeight - 0.33, 0], 2.2, 0.22, length, 0x415065)
  for (const side of [-1, 1]) add(steel, [side * 1.07, trayHeight - 0.2, 0], 0.1, 0.28, length, 0xb4c8cc)
  for (const p of rows) {
    const z = p.z + (p.angle ? -1.1 : 1.1)
    const span = p.width
    add(bed, [0, trayHeight - 0.24, z], span, 0.16, 3.2, 0x374454)
    for (const side of [-1, 1])
      add(steel, [0, trayHeight - 0.17, z + side * 1.58], span, 0.28, 0.08, 0x9cb1bc)
    for (let x = 3.75; x < span / 2; x += 10)
      for (const side of [-1, 1]) add(steel, [x * side, 8.64, z], 0.15, 1.3, 0.2, 0x849aa9)
  }

  // Blanking plates and a recessed telemetry panel in the network racks.
  for (const p of [...plan.pods, ...plan.spines]) {
    add(steel, place(p, 0, 3.18, 1.87), 1.92, 5.8, 0.18, 0x1c2935)
    add(steel, place(p, 0, 7.28, 1.9), 1.92, 0.52, 0.15, p.racks ? 0x153951 : 0x976124)
    if (!p.racks) continue
    for (const rack of p.racks) {
      const fascia = place(p, 0, 7.48, 1.91)
      fascia[0] = plan.positions[rack[0]][0]
      add(steel, fascia, 1.92, 0.4, 0.13, 0x182c3d)
    }
    const center = (dial.top + dial.bottom) / 2
    add(steel, place(p, 0, center, 2), 1.9, 1.55, 0.14, 0x101d2b)
    for (const port of [...p.tx, ...p.rx]) {
      const item = { type: 'link', index: port.index, row: port.row, panel: true }
      add(panel, place(p, port.x, center, 2.08), port.pitch, 1.04, 0.04, 0x274157, item)
    }
  }
  const color = new T.Color()
  for (const [material, parts] of batches) {
    const mesh = new T.InstancedMesh(box, material, parts.length)
    mesh.userData.items = parts.map(part => part.item)
    parts.forEach(({ matrix, tint }, i) => {
      mesh.setMatrixAt(i, matrix)
      mesh.setColorAt(i, color.set(tint))
    })
    layer.add(mesh)
  }
  return solids
}
