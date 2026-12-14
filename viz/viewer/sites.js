import * as T from 'three'
import { foreground, pickable } from './picking.js'
import { RoundedBoxGeometry } from 'three/addons/geometries/RoundedBoxGeometry.js'
import { sunlight } from './earth-surface.js'
import { utilization } from './fabric.js'

const V = T.Vector3
export function basis(p) {
  const up = new V(...p).normalize()
  const east = new V(up.z, 0, -up.x)
  if (east.lengthSq() < 1e-16) east.set(1, 0, 0)
  east.normalize()
  return new T.Matrix4().makeBasis(east, up, new V().crossVectors(east, up))
}

// Project a soft chassis footprint onto the tangent plane. Only mounted
// panels need a shadow. Negative order keeps it in the picker's backdrop.
function siteShadow(frame) {
  const localSun = sunlight.clone().transformDirection(frame.clone().invert())
  const material = new T.ShaderMaterial({
    transparent: true,
    depthWrite: false,
    uniforms: { light: { value: localSun }, fade: { value: 1 } },
    vertexShader: `
      #include <common>
      #include <logdepthbuf_pars_vertex>
      varying vec2 p;
      void main() {
        p = position.xy;
        gl_Position = projectionMatrix*modelViewMatrix*vec4(p.x,.003,p.y,1.);
        #include <logdepthbuf_vertex>
      }`,
    side: T.DoubleSide,
    forceSinglePass: true,
    fragmentShader: `
      #include <logdepthbuf_pars_fragment>
      varying vec2 p;
      uniform vec3 light;
      uniform float fade;
      void main() {
        #include <logdepthbuf_fragment>
        vec2 q = p+.48*light.xz/max(.35,light.y);
        vec2 d = abs(q)-vec2(.68,.53);
        float sun = smoothstep(.0,.3,light.y)*(1.-smoothstep(-.08,.14,max(d.x,d.y)));
        float contact = 1.-smoothstep(1.06,1.35,length(p));
        gl_FragColor = vec4(.003,.008,.019,fade*max(.74*contact,.55*sun));
      }`,
  })
  const mesh = new T.Mesh(new T.PlaneGeometry(4.6, 4.6), material)
  mesh.renderOrder = -4
  return mesh
}

// A real site location is a surface normal. Both the compact locator and
// the detailed port panel use this frame, including at the antimeridian.
export function installSites(layer, d, plan, label) {
  const { sites } = plan
  layer.userData.siteCount = sites.length
  const halos = new T.InstancedMesh(
    new T.PlaneGeometry(2, 2),
    new T.ShaderMaterial({
      transparent: true,
      depthWrite: false,
      blending: T.AdditiveBlending,
      vertexShader: `
     #include <common>
     #include <logdepthbuf_pars_vertex>
     varying vec2 p;
     void main(){
       vec4 v=modelViewMatrix*instanceMatrix*vec4(0.,0.,0.,1.);
       v.xy+=position.xy*clamp(-v.z*.009,.82,3.5)*min(1.,length(instanceMatrix[0].xyz)*2.);
       p=uv*2.-1.;
       gl_Position=projectionMatrix*v;
       #include <logdepthbuf_vertex>
     }`,
      fragmentShader: `
     #include <logdepthbuf_pars_fragment>
     varying vec2 p;
     void main(){
       #include <logdepthbuf_fragment>
       float d=length(p);
       float l=.46*exp(-5.*d*d)+.58*(1.-smoothstep(.1,.28,d))+.65*(1.-smoothstep(.0,max(.025,fwidth(d)),abs(d-.72)));
       gl_FragColor=vec4(.15,.86,1.,l);
     }`,
    }),
    sites.length,
  )
  pickable(halos.material)
  halos.userData.items = []
  const sitesLayer = new T.Group()
  layer.add(sitesLayer, halos)
  const compact = sites.length > 100 ? 0.56 : 1
  const near = sites.length > 100 ? 6 : 20
  const far = near + 8
  for (const site of sites) {
    site.point = new V(...site.position)
    site.lens = site.frame.clone().multiply(new T.Matrix4().makeTranslation(0, 0.655, 0))
  }
  const dark = 0x0b1b30,
    edge = 0x51728a
  const ice = 0x7bfff4,
    warm = 0xffbc4d
  // Create detailed panels only for sites close to the camera. Keep a small
  // pool when touring a much larger network and reuse the geometry.
  const cube = new T.BoxGeometry(),
    rounded = new RoundedBoxGeometry(1, 1, 1, 1, 0.06)

  const models = new Map()
  function detail(site) {
    const shell = pickable(new T.MeshStandardMaterial({ metalness: 0.64, roughness: 0.4 })),
      surface = foreground(new T.MeshStandardMaterial({ metalness: 0.45, roughness: 0.36 })),
      lights = foreground(new T.MeshBasicMaterial({ toneMapped: false }))
    shell.color.set(0x374251)
    const g = new T.Group()
    g.matrixAutoUpdate = false
    g.matrix.copy(site.frame)
    sitesLayer.add(g)
    const parts = [],
      fittings = []
    const dummy = new T.Object3D(),
      color = new T.Color()
    function part(x, y, z, w, h, l, tint, glow = false, item) {
      dummy.position.set(x, y, z)
      dummy.scale.set(w, h, l)
      dummy.updateMatrix()
      const destination = glow ? fittings : parts
      destination.push([dummy.matrix.clone(), tint, item])
    }
    function batch(geometry, material, parts) {
      const mesh = new T.InstancedMesh(geometry, material, parts.length)
      mesh.userData.items = parts.map(part => part[2])
      parts.forEach(([m, c], i) => {
        mesh.setMatrixAt(i, m)
        mesh.setColorAt(i, color.set(c))
      })
      g.add(mesh)
      return mesh
    }
    const base = new T.Mesh(new T.CylinderGeometry(1.05, 1.13, 0.075, 48), shell)
    base.position.y = 0.042
    const shadow = siteShadow(site.frame)
    g.add(base, shadow)
    for (let i = 0; i < 90; i++) {
      const a = (i * Math.PI) / 45
      part(0.94 * Math.cos(a), 0.081, 0.94 * Math.sin(a), 0.014, 0.007, 0.014, i % 5 === 0 ? warm : ice, true)
    }
    // The host and router are the actual Blender meshes. The illuminated
    // console on the platform below them shows the outgoing links in
    // physical socket order. Its labels are wire IDs.
    const title = d.placement.nodes[site.index].name
    const name = label(
      g,
      [0, 0.624, 0.298],
      title,
      Math.min(0.078, 1.47 / Math.max(1, title.length)),
      0,
      0x071a30,
    )
    name.rotation.x = -Math.PI / 2
    const n = site.ports.length
    const pitch = site.ports[0]?.pitch
    part(0, 0.195, 0.602, 1.49, 0.265, 0.188, dark)
    part(0, 0.317, 0.605, 1.52, 0.029, 0.215, edge)
    part(0, 0.331, 0.615, 1.48, 0.006, 0.022, ice, true)
    const bays = site.ports.map(e => {
      const x = e.bayX
      const item = e.neutral ? undefined : { type: 'link', index: e.index, row: e.row, panel: true }
      part(x, 0.203, 0.699, pitch * 0.96, 0.217, 0.025, edge, false, item)
      part(x, 0.203, 0.714, pitch * 0.9, 0.205, 0.013, dark, false, item)
      const caption = label(g, [x, 0.271, 0.724], 'L' + d.links[e.index].id, Math.min(0.042, pitch * 0.25))
      caption.color = e.neutral ? 0x8798b4 : 0xcbf9ff
      return { e, x, item }
    })
    batch(rounded, surface, parts)
    batch(cube, lights, fittings)
    const shelf = site.access.filter(e => !e.neutral)
    const bars = new T.InstancedMesh(cube, lights, n * 12 + shelf.length)
    bars.frustumCulled = false
    bars.userData.items = []
    g.add(bars)
    const labels = g.children.filter(o => o.isTroikaText)
    const materials = [shell, surface, lights]
    // Dissolve the depth-writing panel by coverage. A fully transparent
    // part of a crossfade must leave both the colour and the ID behind it.
    for (const mat of materials) mat.alphaHash = true
    function update(rows, width, opacity) {
      shadow.material.uniforms.fade.value = opacity
      for (const mat of materials) mat.opacity = opacity
      for (const t of labels) t.fillOpacity = opacity
      bars.count = 0
      for (const { e, x, item } of bays) {
        if (e.neutral || !rows) continue
        const r = rows[e.row],
          link = d.links[e.index]
        const level =
          link.limit_unit === 2 ? Number(r.wait) / Number(link.limit) : Math.log2(1 + Number(r.wait)) / 24
        const u = utilization(r, width)
        for (let j = 0; j < 12; j++) {
          const queue = j >= 2
          const progress = queue ? level : u
          const fill = queue ? Math.max(0, Math.min(1, progress * 10 - j + 2)) : u
          dummy.position.set(x, queue ? 0.147 + (j - 2) * 0.0102 : 0.127 - j * 0.009, 0.725)
          dummy.scale.set(pitch * (queue ? 0.65 : 0.34 * fill), 0.0063 * (fill || 0.2), 0.005)
          dummy.updateMatrix()
          bars.setMatrixAt(bars.count, dummy.matrix)
          bars.userData.items[bars.count] = item
          bars.setColorAt(bars.count++, color.set(fill ? (queue ? warm : ice) : edge))
        }
      }
      if (rows)
        shelf.forEach((e, i) => {
          const value = rows[e.row].wait
          if (!value) return
          const link = d.links[e.index]
          const level =
            link.limit_unit === 2
              ? Number(value) / Number(link.limit)
              : Math.min(1, Math.log2(1 + Number(value)) / 24)
          const span = 1.3 / shelf.length
          dummy.position.set(-0.65 + span * (i + level * 0.5), 0.343, 0.683)
          dummy.scale.set(span * level, 0.019, 0.007)
          dummy.updateMatrix()
          bars.setMatrixAt(bars.count, dummy.matrix)
          bars.userData.items[bars.count] = { type: 'link', index: e.index, row: e.row }
          bars.setColorAt(bars.count++, color.set(warm))
        })
      bars.instanceMatrix.needsUpdate = true
      if (bars.instanceColor) bars.instanceColor.needsUpdate = true
    }
    function release() {
      g.removeFromParent()
      g.traverse(o => {
        if (o.isInstancedMesh) o.dispose()
        if (o.isTroikaText) {
          for (const mat of [o.material].flat()) mat.dispose()
          o.dispose()
        }
      })
      base.geometry.dispose()
      shadow.geometry.dispose()
      shadow.material.dispose()
      for (const mat of materials) mat.dispose()
    }
    return { g, update, release }
  }
  const matrix = new T.Matrix4(),
    s = new V()
  return (eye, rows, width) => {
    let count = 0
    for (const site of sites) {
      const distance = eye.distanceTo(site.point)
      if (distance > far + 6 && eye.dot(site.point) < 10000 && !models.has(site)) continue
      const amount = T.MathUtils.smoothstep(distance, near, far)
      if (distance < far + 2 && !models.has(site)) models.set(site, detail(site))
      const m = models.get(site)
      if (m) {
        if (distance > far + 5) {
          m.release()
          models.delete(site)
        } else {
          m.g.visible = 1 - amount >= 1 / 255
          if (m.g.visible) {
            m.update(rows, width, 1 - amount)
          }
        }
      }
      if (amount === 0) continue
      s.setScalar(compact * amount)
      halos.userData.items[count] = plan.devices[site.index].item
      halos.setMatrixAt(count++, matrix.copy(site.lens).scale(s))
    }
    halos.count = count
    halos.instanceMatrix.needsUpdate = true
    halos.frustumCulled = false
  }
}

// Native vector callouts share the projected camera. Hide far-side names
// and keep their hit targets out of the sky when the globe rotates.
export function callouts(layer, sites, d, choose) {
  const svg = 'http://www.w3.org/2000/svg'
  const pool = []
  function make() {
    const g = document.createElementNS(svg, 'g')
    g.innerHTML = '<path/><circle r="3"/><text/>'
    g.onclick = () => choose({ type: 'node', index: g.site.index }, true)
    layer.append(g)
    return g
  }
  const v = new V(),
    screen = new V()
  const names = new Map()
  const sides = new Map()
  const sample = sites.length > 40 ? sites.filter((_, i) => i % Math.ceil(sites.length / 32) === 0) : sites
  return (eye, camera, focus) => {
    const width = innerWidth,
      height = innerHeight
    let count = 0
    const occupied = []
    const current = focus?.type === 'node' ? sites.find(s => s.members.includes(focus.index)) : null
    const visible = current ? [current, ...sample.filter(s => s !== current)] : sample
    for (const site of visible) {
      const { index, point } = site
      if (eye.dot(point) < 10000 || count > 15) continue
      const distance = v.copy(point).sub(eye).length()
      if (distance < 4) continue
      screen.copy(point).multiplyScalar(1.005).sub(eye).applyMatrix4(camera.matrixWorldInverse)
      if (screen.z >= 0) continue
      screen.applyMatrix4(camera.projectionMatrix)
      const x = ((1 + screen.x) * width) / 2,
        y = ((1 - screen.y) * height) / 2
      if (x < 8 || x > width - 8 || y < 46 || y > height - 60) continue
      const name = d.placement.nodes[index].name
      let w = names.get(name)
      if (!w) {
        w = Math.max(45, name.length * 8)
        names.set(name, w)
      }
      if (!sides.has(index)) sides.set(index, [x > width * 0.5 ? 1 : -1, y > height * 0.5 ? 1 : -1])
      const [side, high] = sides.get(index)
      const r = Math.min(68, 26 + (height / distance) * 0.7)
      let slot
      for (const [sx, sy] of [
        [side, high],
        [-side, high],
        [side, -high],
        [-side, -high],
        [side, 2 * high],
        [-side, -2 * high],
      ]) {
        const cx = x + sx * (r + 0.5 * w),
          cy = y + sy * r * 0.8
        if (cx - w * 0.5 < 12 || cx + w * 0.5 > width - 12 || cy < 80 || cy > height - 105) continue
        if (occupied.every(b => Math.abs(b.cx - cx) > (b.w + w) / 2 + 14 || Math.abs(b.cy - cy) > 24)) {
          slot = { sx, cx, cy, w }
          break
        }
      }
      if (!slot) continue
      occupied.push(slot)
      const g = (pool[count] ??= make())
      count++
      const [path, dot, text] = g.children
      const { sx, cx, cy } = slot
      const tx = cx - sx * 0.5 * w
      if (g.site !== site) {
        g.site = site
        text.textContent = name
      }
      g.style.opacity = String(T.MathUtils.smoothstep(distance, 4, 8))
      g.style.pointerEvents = 'auto'
      g.classList.toggle('tracked', site === current)
      dot.setAttribute('cx', x)
      dot.setAttribute('cy', y)
      path.setAttribute('d', 'M' + x + ' ' + y + ' L' + (tx - sx * 9) + ' ' + cy + ' H' + tx)
      text.setAttribute('text-anchor', sx > 0 ? 'start' : 'end')
      text.setAttribute('x', tx + sx * 5)
      text.setAttribute('y', cy + 4)
    }
    for (let i = count; i < pool.length; i++) {
      pool[i].style.opacity = '0'
      pool[i].style.pointerEvents = 'none'
    }
  }
}
