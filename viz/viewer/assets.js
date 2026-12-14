import * as T from 'three'
import { mergeGeometries } from 'three/addons/utils/BufferGeometryUtils.js'
import { foreground } from './picking.js'
import { dial, place, rowPitch, trayHeight } from './world.js'

// Four world units per metre. Keep the 60 cm tile seams independent
// of the two-metre surface scan and of the floating camera origin.
export function flooring({ rows }, network, maps) {
  const material = new T.MeshStandardMaterial({
    ...maps,
    roughness: maps?.roughnessMap ? 0.62 : 0.38,
    normalScale: new T.Vector2(0.26, 0.26),
  })
  material.onBeforeCompile = shader => {
    shader.uniforms.hall = {
      value: new T.Vector4(rows[0].z, network.z, rows[0].width / 2, network.width / 2),
    }
    shader.vertexShader =
      'varying vec2 tile;\n' +
      shader.vertexShader.replace(
        '#include <begin_vertex>',
        `#include <begin_vertex>
      tile=(instanceMatrix*vec4(position,1.)).xz;
      vec2 scan=tile*vec2(.125,-.125);
      #ifdef USE_MAP
        vMapUv=scan;
      #endif
      #ifdef USE_NORMALMAP
        vNormalMapUv=scan;
      #endif
      #ifdef USE_ROUGHNESSMAP
        vRoughnessMapUv=scan;
        vAoMapUv=scan;
      #endif`,
      )
    shader.fragmentShader =
      'uniform vec4 hall; varying vec2 tile;\n' +
      shader.fragmentShader
        .replace(
          '#include <color_fragment>',
          `#include <color_fragment>
        vec2 seam=abs(fract(tile/2.4+.5)-.5)*2.4;
        vec2 joint=smoothstep(vec2(.004),.009+fwidth(tile),seam);
        float line=min(joint.x,joint.y);
        float row=(hall.x-tile.y)/${rowPitch};
        float d=abs(fract(row+.5)-.5)*${rowPitch};
        vec3 paint=mod(ceil(row),2.)<1.?vec3(.015,.21,.38):vec3(.68,.23,.022);
        bool network=abs(tile.y-hall.y)<${rowPitch / 2};
        float end=abs(tile.x)-(network?hall.w:hall.z);
        float stripe=(1.-smoothstep(.065,.065+fwidth(d),abs(d-2.85)))*step(end,0.);
        float contact=smoothstep(1.7,3.47,max(d,end+2.));
        vec3 slab=vec3(.19,.21,.235);
        #ifdef USE_MAP
          slab*=.52+1.8*dot(diffuseColor.rgb,vec3(.21,.72,.07));
        #endif
        diffuseColor.rgb=mix(slab,paint,stripe)*(.4+.6*line);`,
        )
        // Reflect only the actual rows of ceiling strips. A rough footprint
        // widens with path length and the scanned surface perturbs the ray.
        .replace(
          '#include <opaque_fragment>',
          `
        vec3 ray=inverseTransformDirection(reflect(-normalize(vViewPosition),normal),viewMatrix);
        vec2 lamp=tile+ray.xz*13./max(.02,ray.y)-vec2(0.,hall.x+4.8);
        vec2 offset=abs(mod(lamp+4.8,9.6)-4.8);
        float blur=.33+roughnessFactor*1.6;
        float linear=exp(-pow(offset.y/blur,2.))*(1.-smoothstep(3.4,4.9,offset.x));
        float fresnel=pow(1.-clamp(ray.y,.0,1.),3.);
        outgoingLight+=vec3(.72,.86,1.)*linear*(.105+.54*fresnel)*line*step(.04,ray.y);
        outgoingLight*=.32+.68*contact;
        #include <opaque_fragment>`,
        )
  }
  return material
}

// Each bundle has one solid envelope. Resolve individual jackets and the
// periodic retaining straps only when their pitch covers a pixel.
function cableBundles() {
  const material = new T.MeshStandardMaterial({ roughness: 0.58 })
  material.name = 'Cable bundles'
  material.onBeforeCompile = shader => {
    shader.vertexShader =
      'varying vec3 loom;\n' +
      shader.vertexShader.replace(
        '#include <begin_vertex>',
        `#include <begin_vertex>
        bool alongX=instanceMatrix[0].x>instanceMatrix[2].z;
        vec3 p=(instanceMatrix*vec4(position,0.)).xyz;
        loom=alongX?vec3(p.x,position.z,1.):vec3(p.z,position.x,0.);`,
      )
    shader.fragmentShader =
      'varying vec3 loom;\n' +
      shader.fragmentShader
        .replace(
          '#include <normal_fragment_maps>',
          `#include <normal_fragment_maps>
        float strap=abs(fract(loom.x/3.2)-.5)*3.2;
        float band=1.-smoothstep(.055,.055+max(fwidth(loom.x),.0001),strap);
        diffuseColor.rgb=mix(diffuseColor.rgb,vec3(.016,.019,.021),band);
        float f=(loom.y+.5)*5.;
        float detail=(1.-smoothstep(.18,.94,fwidth(f)))*(1.-band);
        float across=fract(f)*2.-1.;
        vec3 tangent=mat3(viewMatrix)*vec3(1.-loom.z,0.,loom.z);
        normal=normalize(normal+tangent*(detail*across*1.3));
        diffuseColor.rgb*=.76+detail*(.24-.86*pow(abs(across),4.));`,
        )
        .replace(
          '#include <opaque_fragment>',
          `
        // Recessed jackets receive little direct light in the ladder tray.
        outgoingLight*=.22;
        #include <opaque_fragment>`,
        )
  }
  return material
}

// The trays have broad ladder beds and short slotted lips. The taller
// pieces are the switch rack's removable blanking plates.
function metalwork(base) {
  const steel = base.clone()
  steel.onBeforeCompile = shader => {
    shader.vertexShader =
      'varying vec3 trim;\n' +
      shader.vertexShader.replace(
        '#include <begin_vertex>',
        `#include <begin_vertex>
        vec3 size=vec3(instanceMatrix[0].x,instanceMatrix[1].y,instanceMatrix[2].z);
        vec3 p=size*position;
        trim=vec3(size.x>size.z?p.x:p.z,p.y,size.y);
        if(min(size.x,size.z)>1.) trim=vec3(size.x>size.z?p.xz:p.zx,-1.);`,
      )
    shader.fragmentShader =
      'varying vec3 trim;\n' +
      shader.fragmentShader.replace(
        '#include <color_fragment>',
        `#include <color_fragment>
        if(trim.z<0.){
          vec2 rail=abs(fract(trim.xy/vec2(1.2,.64))-.5)*vec2(1.2,.64);
          vec2 gap=smoothstep(vec2(.056,.027),vec2(.065,.036)+fwidth(trim.xy),rail);
          diffuseColor.rgb=mix(vec3(.19,.215,.23),diffuseColor.rgb,gap.x*gap.y);
        }else if(trim.z>1.5){
          float seam=abs(fract(trim.y/.36)-.5)*.36;
          float edge=abs(trim.x);
          float bolt=length(vec2(edge-.83,seam-.18));
          float bezel=smoothstep(.78,.79,edge);
          diffuseColor.rgb*=mix(.23,1.,smoothstep(.004,.004+max(fwidth(trim.y),.0001),seam))*(1.+bezel);
          diffuseColor.rgb+=vec3(.22)*(1.-smoothstep(.016,.016+fwidth(bolt),bolt));
        }else{
          float slot=max(abs(fract(trim.x/.36)-.5)*.36-.055,0.);
          float d=length(vec2(slot,trim.y));
          diffuseColor.rgb*=mix(.09,1.,smoothstep(.048,.048+max(fwidth(d),.0001),d));
        }`,
      )
  }
  return steel
}

function containment(add, rows, steel) {
  const glass = new T.MeshStandardMaterial({
    transparent: true,
    depthWrite: false,
    roughness: 0.09,
    opacity: 0.36,
    metalness: 0.48,
  })
  glass.onBeforeCompile = shader => {
    shader.fragmentShader = shader.fragmentShader.replace(
      '#include <opaque_fragment>',
      `
      float fresnel=pow(1.-abs(dot(normal,normalize(vViewPosition))),4.);
      diffuseColor.a+=.48*fresnel;
      outgoingLight+=vec3(.3,.45,.54)*fresnel;
      #include <opaque_fragment>`,
    )
  }
  for (let i = 1; i < rows.length; i++) {
    const center = rows[i].z + rowPitch / 2
    const span = Math.max(rows[i].width, rows[i - 1].width)
    const paint = rows[i].angle ? 0xd57d27 : 0x237ab3
    for (const side of [-1, 1]) {
      const x = side * (span / 2 + 0.25)
      add(steel, [x, 7.96, center], 0.45, 0.36, 5.8, 0x34404a)
      add(steel, [x, 7.68, center], 0.33, 0.2, 5.5, paint)
      add(steel, [x, 0.21, center], 0.22, 0.42, 5.5, 0x626b71)
      add(steel, [x, 4, center], 0.13, 7.2, 0.11, 0x34393d)
      for (const dir of [-1, 1]) {
        add(steel, [x, 3.9, center + dir * 2.73], 0.35, 7.8, 0.23, 0x939da0)
        add(glass, [x, 4, center + dir * 1.34], 0.07, 7.2, 2.59, 0x416a79)
        add(steel, [x, 4.2, center + dir * 0.28], 0.41, 1.58, 0.08, 0x2a343a)
        add(steel, [x, 4.88, center + dir * 1.34], 0.08, 0.1, 2.59, paint)
      }
    }
  }
}

export function installPlatforms(layer, plan, maps) {
  if (!plan.hall) return []
  const { width, depth, rows } = plan.hall
  const solids = [],
    batches = new Map()
  const box = new T.BoxGeometry()
  box.computeBoundingBox()
  const steel = new T.MeshStandardMaterial({ metalness: 0.66, roughness: 0.39 })
  const trim = metalwork(steel)
  const panel = foreground(steel.clone())
  // The visible tray bed can carry wire light even over a masked rack roof.
  const bed = metalwork(steel)
  bed.roughness = 0.62
  const bundle = cableBundles()
  for (const mat of [bed, bundle]) {
    mat.stencilWrite = true
    mat.stencilZPass = T.ReplaceStencilOp
  }

  function add(material, point, w, h, l, tint, item) {
    const matrix = new T.Matrix4().makeScale(w, h, l).setPosition(...point)
    // Match the instance buffer exactly, even at a grazing camera clearance.
    matrix.elements = matrix.elements.map(Math.fround)
    const bounds = box.boundingBox.clone().applyMatrix4(matrix)
    solids.push({ bounds, localBox: box.boundingBox, matrix })
    if (!batches.has(material)) batches.set(material, [])
    batches.get(material).push({ matrix, tint, item })
  }
  add(flooring(plan.hall, plan.spines[0], maps), [0, -0.38, 0], width, 0.76, depth, 0xffffff)
  solids[0].floor = true
  containment(add, rows, steel)

  // One longitudinal run per row, with a single crossing down the centre.
  const fibre = [0xc49821, 0x16817d, 0x252c32, 0x98532f]
  const length = rows[0].z - rows.at(-1).z + 4
  add(bed, [0, trayHeight - 0.33, 0], 2.2, 0.22, length, 0x415065)
  for (let i = 0; i < 8; i++)
    add(bundle, [(i - 3.5) * 0.24, trayHeight - 0.17, 0], 0.2, 0.1, length, fibre[i % 4])
  for (const side of [-1, 1]) add(trim, [side * 1.07, trayHeight - 0.2, 0], 0.1, 0.28, length, 0xb4c8cc)
  for (const p of rows) {
    const z = p.z + (p.angle ? -1.1 : 1.1)
    const span = p.width
    add(bed, [0, trayHeight - 0.24, z], span, 0.16, 3.2, 0x374454)
    for (let i = 0; i < 10; i++)
      add(bundle, [0, trayHeight - 0.1, z + (i - 4.5) * 0.29], span, 0.12, 0.21, fibre[i % 4])
    for (const side of [-1, 1]) add(trim, [0, trayHeight - 0.17, z + side * 1.58], span, 0.28, 0.08, 0x9cb1bc)
    for (let x = 3.75; x < span / 2; x += 10)
      for (const side of [-1, 1]) add(steel, [x * side, 8.64, z], 0.15, 1.3, 0.2, 0x849aa9)
  }

  // Blanking plates and a recessed telemetry panel in the network racks.
  for (const p of [...plan.pods, ...plan.spines]) {
    add(trim, place(p, 0, 3.18, 1.87), 1.92, 5.8, 0.18, 0x1c2935)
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
    mesh.name = material.name
    mesh.receiveShadow = !material.transparent
    mesh.castShadow = material === bed || material === steel
    // The glass tints the picker's backdrop but has no owner.
    if (material.transparent) mesh.renderOrder = -1
    else mesh.userData.items = parts.map(part => part.item)
    parts.forEach(({ matrix, tint }, i) => {
      mesh.setMatrixAt(i, matrix)
      mesh.setColorAt(i, color.set(tint))
    })
    layer.add(mesh)
  }
  return solids
}

// A physical duplex lead serves both directions. Use the real socket
// origins of the top bank. The measured directional paths stay separate.
function patchCords(layer, { spines, edges }) {
  const ports = new Map(spines.map(s => [s.index, new Map()]))
  for (const e of edges) {
    if (e.tx < 16) ports.get(e.source)?.set(e.tx, e.points[0])
    if (e.rx < 16) ports.get(e.target)?.set(e.rx, e.points.at(-1))
  }
  const strands = []
  for (const s of spines) {
    for (const [port, socket] of ports.get(s.index)) {
      const x = (socket[0] - s.x) * (s.angle ? -1 : 1)
      const side = Math.sign(x)
      const outer = side * 0.71 + x * 0.39
      const forward = 2.28 + Math.abs(x) * 0.22
      const path = new T.CatmullRomCurve3([
        new T.Vector3(...socket),
        new T.Vector3(...place(s, x, socket[1], 2.1)),
        new T.Vector3(...place(s, x, socket[1] + 0.05, forward)),
        new T.Vector3(...place(s, (x + outer) / 2, 6.92, forward + 0.16)),
        new T.Vector3(...place(s, outer, 7.5, forward)),
        new T.Vector3(...place(s, outer, 8.58, forward)),
        new T.Vector3(...place(s, x, trayHeight - 0.3, 2.06)),
      ])
      strands.push({ path, color: port & 4 ? 0xbb8a25 : 0x208273 })
    }
  }
  if (!strands.length) return
  const cords = patchBundle(strands, 0.018)
  cords.name = 'Spine fibre'
  layer.add(cords)
}

export function patchBundle(strands, radius, segments = 18) {
  const tubes = strands.map(({ path, color }) => {
    const tube = new T.TubeGeometry(path, segments, radius, 6)
    const dye = new T.Color(color)
    const rgb = new T.BufferAttribute(new Float32Array(tube.attributes.position.count * 3), 3)
    for (let i = 0; i < rgb.count; i++) rgb.setXYZ(i, dye.r, dye.g, dye.b)
    tube.setAttribute('color', rgb)
    return tube
  })
  const mat = new T.MeshStandardMaterial({ vertexColors: true, roughness: 0.39 })
  return new T.Mesh(mergeGeometries(tubes), mat)
}

// Columns, pipe supports and paired insulated supply/return mains are
// part of the perimeter cutaway, outside the rack and tray aisles.
function utilities(room, width, depth) {
  const frame = [],
    pipes = []
  const pose = new T.Object3D()
  function part(parts, x, y, z, w, h, l, color, across = false) {
    pose.position.set(x, y, z)
    pose.rotation.set(parts === pipes && !across ? Math.PI / 2 : 0, 0, across ? Math.PI / 2 : 0)
    pose.scale.set(w, h, l)
    pose.updateMatrix()
    parts.push({ matrix: pose.matrix.clone(), color })
  }
  for (const side of [-1, 1]) {
    const x = side * (width / 2 - 0.5)
    const z = side * (depth / 2 - 0.5)
    for (const [y, r, color] of [
      [10.2, 0.24, 0x6c8186],
      [11, 0.25, 0x4a636f],
      [12, 0.13, 0xa0402d],
      [15, 0.4, 0x899499],
    ]) {
      part(pipes, x, y, 0, r, depth, r, color)
      part(pipes, 0, y, z, r, width, r, color, true)
    }
    for (let u = -depth / 2 + 1; u < depth / 2; u += rowPitch) {
      part(frame, x, 10, u, 0.62, 20, 0.44, 0x66727b)
      part(frame, x, 9.65, u, 1.32, 0.15, 0.4, 0x2e3439)
    }
    for (let u = -width / 2 + 1; u < width / 2; u += rowPitch) {
      part(frame, u, 10, z, 0.44, 20, 0.62, 0x66727b)
      part(frame, u, 9.65, z, 0.4, 0.15, 1.32, 0x2e3439)
    }
  }
  const steel = new T.MeshStandardMaterial({
    metalness: 0.64,
    roughness: 0.44,
    transparent: true,
    depthWrite: false,
  })
  const tint = new T.Color()
  for (const parts of [frame, pipes]) {
    const geometry = parts === frame ? new T.BoxGeometry() : new T.CylinderGeometry(1, 1, 1, 12)
    const mesh = new T.InstancedMesh(geometry, steel, parts.length)
    parts.forEach(({ matrix, color }, i) => {
      mesh.setMatrixAt(i, matrix)
      mesh.setColorAt(i, tint.set(color))
    })
    mesh.frustumCulled = false
    mesh.renderOrder = parts === frame ? -9 : -8
    room.add(mesh)
  }
  return steel
}

// Keep a vertical flight path open to every rack. Treat the walls and
// luminous ceiling as an interior backdrop, fading out before crossing it.
export function hallInterior(layer, plan) {
  patchCords(layer, plan)
  return roomShell(layer, plan.hall)
}

export function roomShell(layer, { width, depth, rows }) {
  const finish = new T.MeshStandardMaterial({
    side: T.BackSide,
    transparent: true,
    depthWrite: false,
    roughness: 0.49,
    metalness: 0.29,
  })
  finish.onBeforeCompile = shader => {
    shader.uniforms.aisle = { value: rows[0].z + rowPitch / 2 }
    shader.vertexShader =
      'varying vec3 room;\n' +
      shader.vertexShader.replace(
        '#include <begin_vertex>',
        `#include <begin_vertex>
        room=position;
        if(normal.y>.5 && position.y<14.) room.y=-1.;`,
      )
    shader.fragmentShader =
      'varying vec3 room; uniform float aisle;\n' +
      shader.fragmentShader.replace(
        '#include <color_fragment>',
        `#include <color_fragment>
        if(room.y<0.){
          vec2 p=room.xz-vec2(0.,aisle);
          vec2 seam=abs(fract(p/2.4)-.5)*2.4;
          vec2 joint=smoothstep(vec2(.015),.015+fwidth(p),seam);
          float ribs=abs(fract(p.y/.32)-.5);
          float deck=mix(.62,1.,smoothstep(.01,.2,ribs))*(.45+.55*joint.x*joint.y);
          vec2 strip=abs(mod(p+4.8,9.6)-4.8);
          vec2 border=strip-vec2(4.,.4);
          float d=max(border.x,border.y);
          float fw=max(fwidth(d),.0001);
          float housing=1.-smoothstep(.105,.105+fw,d);
          float lamp=1.-smoothstep(-fw,fw,d);
          diffuseColor.rgb=mix(vec3(.19,.22,.245)*deck,vec3(.05,.06,.07),housing);
          totalEmissiveRadiance=vec3(.8,.915,1.)*(5.*lamp+.19*exp(-max(0.,d)*2.));
        }else{
          if(room.y<.001 || room.y>19.999) discard;
          float u=room.x+room.z;
          float join=abs(fract(u/3.2)-.5)*3.2;
          float panel=smoothstep(.014,.014+fwidth(u),join);
          float kick=step(1.12,room.y);
          float stripe=1.-smoothstep(.05,.05+fwidth(room.y),abs(room.y-1.2));
          diffuseColor.rgb=mix(vec3(.044,.061,.075),vec3(.21,.24,.25),kick);
          diffuseColor.rgb=mix(diffuseColor.rgb,vec3(.025,.17,.25),stripe);
          float grille=step(.28,join)*(1.-step(1.64,abs(room.y-7.1)));
          float vent=.32+.68*smoothstep(.21,.82,fract(room.y/.135));
          diffuseColor.rgb=mix(diffuseColor.rgb,vec3(.095,.109,.12)*vent,grille);
          diffuseColor.rgb*=1.-.72*smoothstep(12.,20.,room.y);
          diffuseColor.rgb*=(.51+.49*panel)*(.21+.79*smoothstep(0.,2.3,room.y));
        }`,
      )
  }
  const walls = new T.BoxGeometry(width, 20, depth).translate(0, 10, 0)
  const roof = new T.PlaneGeometry(width, depth).rotateX(-Math.PI / 2).translate(0, 13, 0)
  const room = new T.Mesh(walls, finish)
  const pipework = utilities(room, width, depth)
  const ceiling = new T.Mesh(roof, finish.clone())
  ceiling.name = 'Ceiling'
  ceiling.material.onBeforeCompile = finish.onBeforeCompile
  ceiling.renderOrder = -7
  ceiling.frustumCulled = false
  room.add(ceiling)
  room.name = 'Hall shell'
  room.renderOrder = -10
  // The room encloses the camera whenever visible.
  room.frustumCulled = false
  layer.add(room)
  return (eye, opacity) => {
    const edge = Math.min(20 - eye.y, width / 2 - Math.abs(eye.x), depth / 2 - Math.abs(eye.z))
    pipework.opacity = finish.opacity = (opacity ?? 1) * T.MathUtils.smoothstep(edge, 1.25, 3.2)
    // A closed site room screens distant routes behind its walls.
    finish.depthWrite = opacity === 1 && finish.opacity === 1
    ceiling.material.opacity = finish.opacity * (1 - T.MathUtils.smoothstep(eye.y, 11.5, 12.95))
    ceiling.visible = ceiling.material.opacity > 0
    room.visible = finish.opacity > 0
  }
}
