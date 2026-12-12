import * as T from 'three'
import { RoundedBoxGeometry } from 'three/addons/geometries/RoundedBoxGeometry.js'
import { metal } from './atmosphere.js'
import { utilization } from './fabric.js'

const V = T.Vector3
export function basis(p) {
  const up = new V(...p).normalize()
  const east = new V(up.z, 0, -up.x)
  if (east.lengthSq() < 1e-16) east.set(1, 0, 0)
  east.normalize()
  return new T.Matrix4().makeBasis(east, up, new V().crossVectors(east, up))
}

// A real site location is a surface normal. Both the compact locator and
// the detailed port panel use this frame, including at the antimeridian.
export function installSites(layer, d, plan, label) {
  const { sites } = plan
  const shell = metal()
  shell.color.set(0x132e53)
  const locators = new T.InstancedMesh(new T.CylinderGeometry(0.45, 0.66, 0.41, 12), shell, sites.length)
  const lenses = new T.InstancedMesh(
    new T.CylinderGeometry(0.25, 0.28, 0.15, 12),
    new T.MeshBasicMaterial({ color: 0xa9ffff, toneMapped: false }),
    sites.length,
  )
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
  const sitesLayer = new T.Group()
  layer.add(sitesLayer, locators, lenses, halos)
  const compact = sites.length > 100 ? 0.56 : 1
  const near = sites.length > 100 ? 6 : 20
  const far = near + 8
  for (const site of sites) {
    site.point = new V(...site.position)
    site.frame = basis(site.position).setPosition(site.point)
    const q = new T.Matrix4()
    site.base = q
      .copy(site.frame)
      .multiply(new T.Matrix4().makeTranslation(0, 0.24, 0))
      .clone()
    site.lens = q
      .copy(site.frame)
      .multiply(new T.Matrix4().makeTranslation(0, 0.514, 0))
      .clone()
  }
  const dark = 0x0b1b30,
    edge = 0x51728a
  const ice = 0x7bfff4,
    warm = 0xffbc4d
  // Create detailed panels only for sites close to the camera. Keep a small
  // pool when touring a much larger network and reuse the geometry.
  const cube = new T.BoxGeometry(),
    rounded = new RoundedBoxGeometry(1, 1, 1, 1, 0.06)
  const surface = metal(),
    lights = new T.MeshBasicMaterial({ toneMapped: false })
  const models = new Map()
  function detail(site) {
    const g = new T.Group()
    g.matrixAutoUpdate = false
    g.matrix.copy(site.frame)
    sitesLayer.add(g)
    const parts = [],
      fittings = []
    const dummy = new T.Object3D(),
      color = new T.Color()
    function part(x, y, z, w, h, l, tint, glow = false) {
      dummy.position.set(x, y, z)
      dummy.scale.set(w, h, l)
      dummy.updateMatrix()
      const destination = glow ? fittings : parts
      destination.push([dummy.matrix.clone(), tint])
    }
    function batch(geometry, material, parts) {
      const mesh = new T.InstancedMesh(geometry, material, parts.length)
      parts.forEach(([m, c], i) => {
        mesh.setMatrixAt(i, m)
        mesh.setColorAt(i, color.set(c))
      })
      g.add(mesh)
      return mesh
    }
    const base = new T.Mesh(new T.CylinderGeometry(1.01, 1.1, 0.075, 32), surface)
    base.position.y = 0.042
    g.add(base)
    for (let i = 0; i < 90; i++) {
      const a = (i * Math.PI) / 45
      part(0.94 * Math.cos(a), 0.081, 0.94 * Math.sin(a), 0.014, 0.007, 0.014, i % 5 === 0 ? warm : ice, true)
    }
    part(0, 0.126, 0, 1.59, 0.1, 0.812, dark)
    part(0, 0.131, 0.408, 1.53, 0.012, 0.006, ice, true)
    part(0, 0.34, 0, 1.55, 0.315, 0.749, dark)
    part(0, 0.514, 0, 1.607, 0.047, 0.802, edge)
    part(0, 0.541, 0, 1.51, 0.018, 0.718, 0x15273c)
    for (const side of [-1, 1]) {
      part(side * 0.755, 0.348, 0.08, 0.081, 0.32, 0.689, edge)
      part(side * 0.76, 0.35, 0.425, 0.012, 0.237, 0.006, ice, true)
      for (let j = 0; j < 10; j++) part(side * (0.69 - j * 0.019), 0.555, -0.08, 0.01, 0.014, 0.411, edge)
    }
    const title = d.placement.nodes[site.index].name
    const name = label(g, [0, 0.558, 0.083], title, Math.min(0.104, 1.77 / Math.max(1, title.length)))
    name.rotation.x = -Math.PI / 2
    label(g, [0, 0.518, 0.406], 'ROUTER    /    ' + d.hardware[site.index].id, 0.034)
    const n = site.ports.length
    const pitch = 1.374 / Math.max(2, n)
    const bays = site.ports.map((e, i) => {
      const x = pitch * (i - (n - 1) * 0.5)
      part(x, 0.351, 0.385, pitch * 0.95, 0.293, 0.032, edge)
      part(x, 0.351, 0.405, pitch * 0.89, 0.271, 0.021, dark)
      part(x, 0.276, 0.42, pitch * 0.66, 0.039, 0.012, 0x365572)
      part(x, 0.275, 0.432, pitch * 0.45, 0.019, 0.018, 0x020913)
      e.bay = new V(x, 0.353, 0.436).applyMatrix4(site.frame)
      e.pitch = pitch
      const caption = label(g, [x, 0.457, 0.421], 'L' + d.links[e.index].id, Math.min(0.044, pitch * 0.233))
      caption.color = 0xcbf9ff
      for (let j = 0; j < 7; j++)
        part(x - pitch * 0.36 + j * pitch * 0.12, 0.23, 0.42, pitch * 0.056, 0.008, 0.003, ice, true)
      return { e, x }
    })
    // The co-located host access shelf shares the router’s tangent frame.
    if (site.members.some(i => !d.hardware[i].kind)) {
      for (let j = 0; j < 16; j++) part((j - 7.5) * 0.083, 0.129, 0.417, 0.068, 0.037, 0.009, edge)
      for (const s of [-1, 1]) part(0.721 * s, 0.129, 0.419, 0.065, 0.014, 0.009, ice, true)
    }
    batch(rounded, surface, parts)
    batch(cube, lights, fittings)
    const shelf = site.access.filter(e => !e.neutral)
    const bars = new T.InstancedMesh(cube, lights, n * 12 + shelf.length)
    bars.frustumCulled = false
    g.add(bars)
    function update(rows, width) {
      bars.count = 0
      for (const { e, x } of bays) {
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
          dummy.position.set(x, queue ? 0.316 + (j - 2) * 0.0115 : 0.281 - j * 0.012, 0.444)
          dummy.scale.set(pitch * (queue ? 0.65 : 0.34 * fill), 0.0063 * (fill || 0.2), 0.005)
          dummy.updateMatrix()
          bars.setMatrixAt(bars.count, dummy.matrix)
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
          dummy.position.set(-0.65 + span * (i + level * 0.5), 0.129, 0.43)
          dummy.scale.set(span * level, 0.019, 0.007)
          dummy.updateMatrix()
          bars.setMatrixAt(bars.count, dummy.matrix)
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
    }
    return { g, update, release }
  }
  const matrix = new T.Matrix4(),
    s = new V()
  return (eye, rows, width) => {
    let count = 0
    for (const site of sites) {
      const distance = eye.distanceTo(site.point)
      const amount = T.MathUtils.smoothstep(distance, near, far)
      if (distance < far + 2 && !models.has(site)) models.set(site, detail(site))
      const m = models.get(site)
      if (m) {
        if (distance > far + 5) {
          m.release()
          models.delete(site)
        } else {
          m.g.visible = amount < 1
          if (m.g.visible) {
            m.g.matrix.copy(site.frame).scale(s.setScalar(1 - amount))
            m.g.matrixWorldNeedsUpdate = true
            m.update(rows, width)
          }
        }
      }
      if (amount === 0) continue
      s.setScalar(compact * amount)
      locators.setMatrixAt(count, matrix.copy(site.base).scale(s))
      lenses.setMatrixAt(count, matrix.copy(site.lens).scale(s))
      halos.setMatrixAt(count++, matrix.copy(site.lens).scale(s))
    }
    for (const m of [locators, lenses, halos]) {
      m.count = count
      m.instanceMatrix.needsUpdate = true
      m.frustumCulled = false
    }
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
