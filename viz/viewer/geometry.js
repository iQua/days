import * as T from 'three'
import { colors, signalColors, signals, utilization } from './fabric.js'
import { signalSites, place } from './world.js'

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
     #include <colorspace_fragment>
   }`,
  })
  const mesh = new T.Mesh(geo, mat)
  mesh.renderOrder = 2
  mesh.frustumCulled = false
  layer.add(mesh)
  return state
}
function indicators(layer, geometry, n) {
  const mesh = new T.InstancedMesh(geometry, new T.MeshBasicMaterial({ toneMapped: false }), n)
  mesh.frustumCulled = false
  layer.add(mesh)
  return mesh
}
const obj = new T.Object3D()
function show(mesh, xyz, color, w, h, l, yaw = 0) {
  obj.position.fromArray(xyz)
  obj.rotation.y = yaw
  obj.scale.set(w, h, l)
  obj.updateMatrix()
  mesh.setColorAt(mesh.count, color)
  mesh.setMatrixAt(mesh.count++, obj.matrix)
}

export function network(layer, d, plan, uniforms) {
  const { edges } = plan
  const globe = plan.kind === 'globe'
  const state = strips(layer, edges, uniforms, globe, plan.kind === 'torus' || plan.kind === 'dragonfly')
  const visibility = globe && new Float32Array(plan.positions.length)
  const meters = edges.filter(e => !e.neutral && !e.part)
  const blocks = indicators(layer, new T.BoxGeometry(), meters.length * 25)
  const events = indicators(layer, new T.OctahedronGeometry(1), meters.length * 4)
  const phase = new Float64Array(meters.length)
  const indices = meters.map(e => signalSites(e))
  let path
  function highlight(active) {
    if (path) {
      path.removeFromParent()
      for (const m of path.children) m.geometry.dispose()
      path.children[0]?.material.dispose()
      path = null
    }
    if (!active?.links.size || active.links.size > 32) return
    path = new T.Group()
    const mat = new T.MeshBasicMaterial({
      color: 0xb9ffef,
      toneMapped: false,
      transparent: true,
      opacity: 0.48,
      depthWrite: false,
    })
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
    for (const e of edges)
      if (active.links.has(e.index)) {
        const curve = new T.CatmullRomCurve3(e.points.map(v => new T.Vector3(...v)))
        const tube = new T.TubeGeometry(
          curve,
          Math.max(e.points.length * 2, 24),
          e.geo ? 0.009 : 0.066,
          8,
          false,
        )
        const mesh = new T.Mesh(tube, mat)
        if (globe) mesh.userData.edge = e
        path.add(mesh)
      }
    layer.add(path)
  }
  function update(rows, width, active, dt, animate) {
    blocks.count = events.count = 0
    if (globe) {
      // A long arc can crest into view even when both sites are on the far
      // side. Require at least one visible owner, independently of its lift.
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
      let alpha = 1
      if (active) {
        const selected = active.links.has(e.index) || (e.peak && active.links.has(d.groups?.[e.row]?.[0]))
        if (!selected) alpha = 0.24
        else if (e.neutral) alpha = 3 // Brighter neutral ink, without a utilisation colour.
      }
      if (globe) {
        alpha *= Math.max(visibility[e.source], visibility[e.target])
        e.visible = alpha > 0
      }
      const meter = !e.neutral && !e.part
      if (meter && animate && u) phase[j] = (phase[j] + dt * (0.24 + u * 1.24)) % 1
      const travel = meter ? phase[j] : 0
      for (let i = e.offset; i < e.offset + e.points.length - 1; i++) state.setXYZ(i, u, alpha, travel)
      if (!meter) continue
      const sites = indices[j++]
      if (!r || e.visible === false) continue
      const outgoing = e.port && e.source === e.pod.index
      const values = signals(r)
      if (e.port) {
        const rx = !outgoing
        const link = d.links[e.index]
        const level = rx ? u : link.limit_unit === 2 ? Number(r.wait) / Number(link.limit) : values[0]
        for (let k = 0; k < 20; k++) {
          const fill = T.MathUtils.clamp(level * 20 - k, 0, 1)
          const pos = place(e.pod, rx ? -1.47 : 1.35, 3.498 + 0.108 * k, 2.207)
          show(
            blocks,
            pos,
            fill ? (rx ? palette[2] : ink[0]) : palette[0],
            0.89,
            0.079 * (fill || 0.21),
            0.063,
            e.pod.angle,
          )
        }
      }
      if (!outgoing && !e.geo && values[0]) {
        const [x, y, z] = sites[0]
        const h = values[0] * (e.peak ? 0.98 : 1.1)
        show(blocks, [x, y + h / 2, z], ink[0], 0.065, h, 0.055)
      }
      for (let k = 1; k < 5; k++)
        if (values[k]) {
          if (globe && !visibility[k === 2 || k === 3 ? e.target : e.source]) continue
          const [x, y, z] = sites[k]
          // The tip touches the measured socket, even on a co-located host.
          const size = e.geo ? 0.037 : e.peak ? 0.15 : 0.18
          const offset = 1 + size * 0.007
          const pos = e.geo ? [x * offset, y * offset, z * offset] : [x, y + size * (k + 1), z]
          show(events, pos, ink[k], size, size * 1.3, size)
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
