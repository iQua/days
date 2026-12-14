import * as T from 'three'
import { foreground, pickable } from './picking.js'
import { mergeGeometries } from 'three/addons/utils/BufferGeometryUtils.js'
import { colors, signalColors, signals, utilization } from './fabric.js'
import { dial, signalSites, place } from './world.js'

const palette = colors.map(c => new T.Color(c))
const ink = signalColors.map(c => new T.Color(c))

// In the floating-origin scene the centre of Earth is translated by -eye.
// Fade a crossing line at the tangent plane, before its far end can show
// as a bright fragment outside the limb. Narrow the fade near the ground.
const horizon = `
  float horizon(vec3 p){
    vec3 eye = -modelMatrix[3].xyz;
    float width = clamp((length(eye)-100.)*28.,1.,5400.);
    return smoothstep(0.,width,dot(eye,p)-100.*length(p));
  }`

// Extrude a continuous line in CSS pixels after projection. A second,
// broader Gaussian lobe adds bloom only to active paths. Compute the
// wave phase from a continuous accumulated distance, never packet counts.
function strips(layer, edges, uniforms, globe, dense) {
  const n = edges.reduce((n, e) => n + e.points.length - 1, 0)
  const geo = new T.InstancedBufferGeometry()
  const quad = new T.PlaneGeometry(1, 2)
  geo.setIndex(quad.index)
  geo.setAttribute('position', quad.attributes.position)
  function attribute(name, size) {
    const a = new T.InstancedBufferAttribute(new Float32Array(n * size), size)
    geo.setAttribute(name, a)
    return a
  }
  const a = attribute('a', 3),
    b = attribute('b', 3),
    prop = attribute('prop', 4)
  const state = attribute('state', 3).setUsage(T.DynamicDrawUsage)
  let j = 0
  for (const e of edges) {
    const m = e.points.length - 1
    e.offset = j
    for (let k = 0; k < m; k++, j++) {
      a.setXYZ(j, ...e.points[k])
      b.setXYZ(j, ...e.points[k + 1])
      prop.setXYZW(j, k / m, (k + 1) / m, e.pod ? 0 : e.lane, e.neutral ? (e.gpu ? -2 : -1) : e.peak ? 1 : 0)
    }
  }
  geo.instanceCount = n
  const mat = new T.ShaderMaterial({
    defines: globe ? { GLOBE: 1 } : dense ? { DENSE: 1 } : {},
    transparent: true,
    depthWrite: false,
    side: T.DoubleSide,
    forceSinglePass: true,
    stencilWrite: true,
    stencilFunc: T.EqualStencilFunc,
    stencilRef: 0,
    blending: T.AdditiveBlending,
    uniforms: { ...uniforms, ramp: { value: palette } },
    vertexShader: `
   #include <common>
   #include <logdepthbuf_pars_vertex>
   attribute vec3 a,b,state;
   attribute vec4 prop;
   uniform vec2 viewport;
   varying vec4 line;
   varying vec3 value;
   ${horizon}
   void main(){
     if(state.y<=0.) { gl_Position=vec4(0.,0.,2.,1.);return; }
     vec4 p=modelViewMatrix*vec4(a,1.),q=modelViewMatrix*vec4(b,1.);
     // Clip in view space before dividing by w at the camera plane.
     if(max(-p.z,-q.z)<.0001) { gl_Position=vec4(0.,0.,2.,1.);return; }
     if(p.z>-.0001)p=mix(p,q,(p.z+.0001)/(p.z-q.z));
     if(q.z>-.0001)q=mix(q,p,(q.z+.0001)/(q.z-p.z));
     p=projectionMatrix*p;
     q=projectionMatrix*q;
     vec2 axis=(q.xy/q.w-p.xy/p.w)*viewport;
     vec2 along=axis/max(.000001,length(axis));
     vec2 side=vec2(-along.y,along.x);
     float t=position.x+.5;
     gl_Position=mix(p,q,t);
     float radius=prop.w<0.?.83:7.+2.*state.x;
     float offset=position.y*radius;
     line=vec4(mix(prop.x,prop.y,t),offset,prop.w,gl_Position.w);
     value=state;
     float lane=prop.z*2.1;
     float extension=.84;
     #ifdef DENSE
       lane*=smoothstep(0.,.12,min(line.x,1.-line.x));
       extension=0.;
       value.y*=.47;
     #endif
     #ifdef GLOBE
       // Separated directions must converge again at the two physical ports.
       lane*=smoothstep(0.,.065,min(line.x,1.-line.x));
       value.y*=horizon(mix(a,b,t));
       // No additive overlap at each subdivision of a smooth arc.
       extension=0.;
     #endif
     gl_Position.xy+=(side*(offset+lane)+along*position.x*extension)*2./viewport*gl_Position.w;
     #include <logdepthbuf_vertex>
   }`,
    fragmentShader: `
   #include <logdepthbuf_pars_fragment>
   #define RIBBON
   uniform float animate;
   uniform vec3 ramp[5];
   varying vec4 line;
   varying vec3 value;
   void main(){
     #include <logdepthbuf_fragment>
     float t=line.x;
     float y=abs(line.y);
     if(line.z<0.){
       float fade=line.z< -1.?(1.-smoothstep(20.,68.,line.w))*.13:.125;
       gl_FragColor=vec4(.28,.64,.97,fade*(1.-smoothstep(.1,.88,y))*value.y);
       return;
     }
     float u=value.x;
     int k=min(3,int(u*4.));
     vec3 color=mix(ramp[k],ramp[k+1],u*4.-float(k));
     float phase=(line.z>0.?abs(t-.5):t)*4.-value.z;
     float wave=pow(.5+.5*cos(phase*6.2831853),6.)*animate*step(.00001,u);
     float width=(line.z>0.?.94:.45)+u*.55;
     #ifdef GLOBE
        width+=.16;
     #endif
     float core=1.-smoothstep(width-.5,width+.5,y);
     float bloom=(.23+.1*wave)*exp(-y*y*.15)+.072*exp(-y*y*.038);
     vec3 tint=mix(color,vec3(1.),wave*.46);
     #ifdef GLOBE
       tint+=vec3(.012,.055,.12)*(1.-u);
     #endif
     gl_FragColor=vec4(tint,value.y*(core*(.65+.22*u)+u*bloom));
     // Like the neutral strip and the site markers, emit display RGB.
     gl_FragColor=clamp(sRGBTransferOETF(gl_FragColor),0.,1.);
   }`,
  })
  const mesh = new T.Mesh(geo, pickable(mat))
  mesh.userData.edges = edges
  mesh.renderOrder = 2
  mesh.frustumCulled = false
  layer.add(mesh)
  return state
}
function indicators(layer, geometry, n) {
  const mesh = new T.InstancedMesh(geometry, new T.MeshBasicMaterial({ toneMapped: false }), n)
  mesh.frustumCulled = false
  foreground(mesh.material)
  mesh.userData.items = []
  layer.add(mesh)
  return mesh
}
const obj = new T.Object3D()
function show(mesh, item, xyz, color, w, h, l, yaw = 0) {
  obj.position.fromArray(xyz)
  obj.rotation.y = yaw
  obj.scale.set(w, h, l)
  obj.updateMatrix()
  mesh.userData.items[mesh.count] = item
  mesh.setColorAt(mesh.count, color)
  mesh.setMatrixAt(mesh.count++, obj.matrix)
}

function markerSites(e, devices) {
  if (e.peak) {
    // A five-segment glyph at the centre of the strip. Never give a
    // group an ingress or egress identity, even for a shared fan.
    const a = new T.Vector3(...e.points[0])
    const b = new T.Vector3(...e.points.at(-1))
    const step = Math.min(0.15, 0.29 / a.distanceTo(b))
    return ink.map((_, i) => {
      const p = a.clone().lerp(b, 0.5 + (i - 2) * step)
      p.y += 0.19
      return p.toArray()
    })
  }
  const sites = signalSites(e)
  if (!e.geo) return sites
  // Give ECN/XOFF and pause/XON fixed slots. Stagger both height and
  // distance from the faceplate so a pair separates from above and in front.
  for (let k = 1; k < 5; k++) {
    const rx = k === 2 || k === 3
    const upper = k === 1 || k === 2
    const point = new T.Vector3(...sites[k])
    if (devices) {
      const frame = new T.Matrix4().extractRotation(devices[rx ? e.target : e.source].matrix)
      const offset = new T.Vector3(rx ? -0.006 : 0.006, upper ? 0.021 : -0.021, upper ? 0.025 : 0.067)
      point.add(offset.applyMatrix4(frame))
    } else point.setLength(point.length() + (upper ? 0.067 : 0.025))
    sites[k] = point.toArray()
  }
  return sites
}

// A smooth spline can miss the centre of a short socket lead entirely.
// The selected filament follows the actual polyline, including every bend.
function filament(e) {
  const segments = []
  const up = new T.Vector3(0, 1, 0)
  const radius = e.geo ? 0.009 : 0.066
  let a = new T.Vector3(...e.points[0])
  for (const xyz of e.points.slice(1)) {
    const b = new T.Vector3(...xyz)
    const delta = b.clone().sub(a)
    if (!delta.lengthSq()) continue
    const span = new T.CylinderGeometry(radius, radius, delta.length(), 8)
    span.applyQuaternion(new T.Quaternion().setFromUnitVectors(up, delta.normalize()))
    span.translate(...a.lerp(b, 0.5))
    segments.push(span)
    a = b
  }
  return mergeGeometries(segments)
}

export function network(layer, d, plan, uniforms) {
  const { edges } = plan
  for (const e of edges) {
    e.item = e.peak ? { type: 'row', index: e.row } : { type: 'link', index: e.index, row: e.row }
    if (e.port) e.meter = { ...e.item, panel: true }
  }
  const globe = plan.kind === 'globe'
  const state = strips(layer, edges, uniforms, globe, plan.kind === 'torus' || plan.kind === 'dragonfly')
  const visibility = globe && new Float32Array(plan.positions.length)
  const meters = edges.filter(e => !e.neutral && !e.part)
  const blocks = indicators(layer, new T.BoxGeometry(), meters.length * 25)
  const events = indicators(layer, new T.OctahedronGeometry(1), meters.length * 4)
  const phase = new Float64Array(meters.length)
  const indices = meters.map(e => markerSites(e, plan.devices))
  let path
  function highlight(active, focus) {
    if (path) {
      path.removeFromParent()
      for (const m of path.children) m.geometry.dispose()
      path.children[0]?.material.dispose()
      path = null
    }
    if (!active?.links.size) return
    const strip = focus?.type === 'row' && edges.find(e => e.peak && e.row === focus.index)
    if (!strip && active.links.size > 32) return
    // The selected direction has a physical core, exactly following
    // the straight spans of the wire. Neighbour glows are additive.
    const core = strip || (active.links.size === 1 && focus?.type !== 'node' && !focus?.panel)
    path = new T.Group()
    const mat = new T.MeshBasicMaterial({
      color: 0xb9ffef,
      toneMapped: false,
      transparent: true,
      opacity: core ? 0.78 : 0.48,
      depthWrite: !!core,
    })
    if (!core) {
      mat.stencilWrite = true
      mat.stencilFunc = T.EqualStencilFunc
      mat.stencilRef = 0
    }
    if (globe)
      mat.onBeforeCompile = shader => {
        shader.vertexShader =
          horizon +
          '\nvarying float fade;\n' +
          shader.vertexShader.replace(
            '#include <begin_vertex>',
            '#include <begin_vertex>\nfade=horizon(position);',
          )
        shader.fragmentShader =
          'varying float fade;\n' +
          shader.fragmentShader.replace(
            '#include <color_fragment>',
            '#include <color_fragment>\ndiffuseColor.a*=fade;',
          )
      }
    if (core) foreground(mat)
    else pickable(mat)
    for (const e of edges)
      if (strip ? e === strip : active.links.has(e.index)) {
        const tube =
          core || plan.hall
            ? filament(e)
            : new T.TubeGeometry(
                new T.CatmullRomCurve3(e.points.map(v => new T.Vector3(...v))),
                Math.max(e.points.length * 2, 24),
                e.geo ? 0.009 : 0.066,
                8,
                false,
              )
        const mesh = new T.Mesh(tube, mat)
        if (!core) mesh.renderOrder = 1
        mesh.userData.edge = e
        mesh.userData.item = e.item
        path.add(mesh)
      }
    layer.add(path)
  }
  function update(rows, width, active, dt, animate, followed) {
    blocks.count = events.count = 0
    if (globe) {
      const { x, y, z } = layer.position
      const fade = T.MathUtils.clamp((layer.position.length() - 100) * 28, 1, 1100)
      for (let i = 0; i < visibility.length; i++) {
        const p = plan.positions[i]
        visibility[i] = T.MathUtils.smoothstep(-x * p[0] - y * p[1] - z * p[2] - 10000, 0, fade)
      }
    }
    let j = 0
    for (const e of edges) {
      const r = rows?.[e.row]
      const u = e.neutral ? 0 : utilization(r, width)
      // Shared trays stack several directions on a single pixel. Limit
      // additive light there so the activity colours remain distinct.
      let alpha = plan.hall ? (e.neutral ? 0.18 : 0.42) : 1
      if (active) {
        const selected = e.peak ? d.groups[e.row].some(i => active.links.has(i)) : active.links.has(e.index)
        if (!selected) alpha *= 0.24
        else if (e.neutral) alpha = 3 // Brighter neutral ink, without a utilisation colour.
      }
      if (globe) {
        // Only the hop under the camera can show a crest without a visible
        // owner. Its strip and highlight still clip per vertex at the limb.
        if (followed == null || e.index !== followed)
          alpha *= Math.max(visibility[e.source], visibility[e.target])
        e.visible = alpha > 0
      }
      const meter = !e.neutral && !e.part
      if (meter && animate && u) phase[j] = (phase[j] + dt * (0.24 + u * 1.24)) % 1
      const travel = meter ? phase[j] : 0
      const last = e.offset + e.points.length - 2
      for (let i = e.offset; i <= last; i++) state.setXYZ(i, u, alpha, travel)
      // A socket lead projects onto its own arc in orbit. Fade its bends
      // with the rack so they don't add light twice under the locator.
      if (e.leadSegments && e.index !== followed && !active?.links.has(e.index)) {
        const tx = plan.owners[e.source].coverage ?? 1
        const rx = plan.owners[e.target].coverage ?? 1
        for (let i = 0; i < e.leadSegments; i++) {
          state.setY(e.offset + i, alpha * tx)
          state.setY(last - i, alpha * rx)
        }
      }
      if (!meter) continue
      const sites = indices[j++]
      if (!r || e.visible === false) continue
      const outgoing = e.port?.tx
      const values = signals(r)
      if (e.peak) {
        for (let k = 0; k < values.length; k++) {
          show(blocks, e.item, sites[k], values[k] ? ink[k] : palette[0], 0.2, values[k] ? 0.32 : 0.07, 0.2)
        }
        continue
      }
      if (e.port) {
        const rx = !outgoing
        const link = d.links[e.index]
        const level = rx ? u : link.limit_unit === 2 ? Number(r.wait) / Number(link.limit) : values[0]
        for (let k = 0; k < dial.count; k++) {
          const fill = T.MathUtils.clamp(level * dial.count - k, 0, 1)
          const pos = place(e.pod, e.port.x, dial.first + dial.step * k, dial.depth)
          show(
            blocks,
            e.meter,
            pos,
            fill ? (rx ? palette[2] : ink[0]) : palette[0],
            e.port.pitch * 0.82,
            0.035 * (fill || 0.21),
            0.028,
            e.pod.angle,
          )
        }
      }
      if (!e.geo && values[0]) {
        const [x, y, z] = sites[0]
        const h = values[0] * 1.1
        show(blocks, e.item, [x, y + h / 2, z], ink[0], 0.065, h, 0.055)
      }
      for (let k = 1; k < 5; k++)
        if (values[k]) {
          if (globe && !visibility[k === 2 || k === 3 ? e.target : e.source]) continue
          const [x, y, z] = sites[k]
          const size = e.geo ? 0.015 : 0.18
          const pos = e.geo ? sites[k] : [x, y + size * (k + 1), z]
          show(events, e.item, pos, ink[k], size, size * 1.3, size)
        }
    }
    if (globe && path) {
      for (const m of path.children) m.visible = m.userData.edge.visible
    }
    state.needsUpdate = true
    for (const mesh of [blocks, events]) {
      mesh.instanceMatrix.needsUpdate = true
      if (mesh.instanceColor) mesh.instanceColor.needsUpdate = true
    }
  }
  return { highlight, update }
}
