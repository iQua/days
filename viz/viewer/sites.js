import * as T from 'three'
import { foreground, pickable } from './picking.js'
import { RoundedBoxGeometry } from 'three/addons/geometries/RoundedBoxGeometry.js'
import { roomLights } from './lighting.js'
import { flooring, patchBundle, roomShell } from './assets.js'
import { colors, queueScale, signalColors, utilization } from './fabric.js'

const V = T.Vector3
export function basis(p) {
  const up = new V(...p).normalize()
  const east = new V(up.z, 0, -up.x)
  if (east.lengthSq() < 1e-16) east.set(1, 0, 0)
  east.normalize()
  return new T.Matrix4().makeBasis(east, up, new V().crossVectors(east, up))
}

// One cutaway room follows the closest landing. In orbit the installed
// racks are still in geographic space, but no room or shadow pass runs.
function machineRoom(layer, maps, shadowSize) {
  const room = new T.Group()
  room.matrixAutoUpdate = false
  room.visible = false
  layer.add(room)
  roomLights(room, 3.3, shadowSize, 0.002)
  const shell = new T.Group()
  shell.scale.setScalar(0.45)
  room.add(shell)
  const walls = roomShell(shell, { width: 24, depth: 24, rows: [{ z: -4.8 }] })

  const row = { z: 0, width: 3.7 }
  const floor = flooring({ rows: [row] }, row, maps)
  floor.roughness = maps?.roughnessMap ? 0.93 : 0.55
  floor.transparent = true
  const tiles = new T.InstancedMesh(new T.BoxGeometry(), floor, 1)
  const matrix = new T.Matrix4().makeScale(24, 0.08, 24).setPosition(0, -0.038, 0)
  tiles.setMatrixAt(0, matrix)
  tiles.receiveShadow = true
  tiles.renderOrder = -8
  shell.add(tiles)
  const local = new V()
  return (site, eye, amount) => {
    room.visible = amount > 0
    if (!room.visible) return
    room.matrix.copy(site.frame)
    room.matrixWorldNeedsUpdate = true
    floor.opacity = amount
    local.copy(eye).applyMatrix4(matrix.copy(site.frame).invert()).divideScalar(shell.scale.x)
    walls(local, amount)
  }
}

const palette = colors.map(c => new T.Color(c))
const ink = signalColors.map(c => new T.Color(c))
const idle = new T.Color(0x30404a)
function loadColor(color, busy) {
  const k = Math.min(3, Math.floor(busy * 4))
  return color.copy(palette[k]).lerp(palette[k + 1], busy * 4 - k)
}

// Duplex patch leads follow the mounted socket centres. One short jumper
// connects the host. Trunk jackets turn into the side cable manager.
function patchLeads(site, devices, part) {
  const inverse = site.frame.clone().invert()
  const strands = []
  const occupied = new Set()
  function plug(point, color, offset) {
    const p = new V(...point).applyMatrix4(inverse)
    p.x += offset
    const { x, y } = p
    part(x, y, 0.721, 0.06, 0.031, 0.026, 0xa2a7a6)
    part(x, y, 0.746, 0.044, 0.025, 0.036, 0x194456)
    part(x, y, 0.779, 0.029, 0.023, 0.044, color)
    for (let i = 0; i < 4; i++) part(x, y, 0.765 + i * 0.008, 0.032, 0.026, 0.004, 0x29333a)
    return p.setZ(0.798)
  }
  for (const e of site.ports) {
    if (occupied.has(e.tx)) continue
    occupied.add(e.tx)
    const color = e.local ? 0x248f87 : e.tx & 2 ? 0xb58932 : 0x328dad
    const start = plug(e.points[0], color, -devices[e.source].socketOffset)
    const { x, y } = start
    let points
    if (e.local) {
      const end = plug(e.points.at(-1), color, devices[e.target].socketOffset)
      points = [
        start,
        new V(x, y, 0.88),
        new V(x - 0.065, y - 0.12, 0.99),
        new V(end.x + 0.09, end.y + 0.005, 1.01),
        new V(end.x, end.y, 0.9),
        end,
      ]
    } else {
      const h = y - 0.145 + (e.tx % 6) * 0.019
      const z = 1.015 - (e.tx % 6) * 0.038
      points = [
        start,
        new V(x, y, 0.83),
        new V(x + 0.055, y - 0.035, z),
        new V(x + 0.25, h, z + 0.02),
        new V(0.77, h, 0.86),
        new V(0.88, h, 0.73),
        new V(0.87, h, 0.46),
        new V(0.85, h, -0.33),
      ]
    }
    strands.push({ path: new T.CatmullRomCurve3(points), color })
  }
  if (!strands.length) return
  // Split collars on the side tray retain the trunk bundle.
  for (const z of [-0.34, 0.33]) {
    part(0.84, site.top - 0.22, z, 0.104, 0.18, 0.048, 0x22282d)
    part(0.84, site.top - 0.22, z, 0.111, 0.17, 0.021, 0x50595e)
  }
  const cords = patchBundle(strands, 0.008, 60)
  cords.name = 'Site fibre'
  foreground(cords.material)
  cords.castShadow = cords.receiveShadow = true
  return cords
}

// Each side of a duplex cage owns its own signal lamps. A command is
// emitted at the receiving end, while marks and pause belong to the sender.
function socketLamps(site, group, cube, material) {
  const inverse = site.frame.clone().invert()
  const lamps = []
  for (const input of [false, true]) {
    // An oversubscribed cage has no single link colour or pick owner.
    // Those links still have their individual console meters.
    const unique = new Map()
    for (const edge of input ? site.incoming : [...site.ports, ...site.access]) {
      const id = input ? edge.target + '/' + edge.rx : edge.source + '/' + edge.tx
      unique.set(id, unique.has(id) ? null : edge)
    }
    for (const edge of unique.values()) {
      if (!edge || edge.neutral) continue
      const socket = new V(...edge.points.at(input ? -1 : 0)).applyMatrix4(inverse)
      const item = { type: 'link', index: edge.index, row: edge.row }
      lamps.push({ item, socket, input })
    }
  }
  const mesh = new T.InstancedMesh(cube, material, lamps.length * 3)
  mesh.name = 'Socket LEDs'
  mesh.userData.items = []
  mesh.frustumCulled = false
  group.add(mesh)
  const matrix = new T.Matrix4()
  const color = new T.Color()
  return (rows, span) => {
    mesh.count = 0
    if (!rows) return
    for (const { item, socket, input } of lamps) {
      const r = rows[item.row]
      const { x, y, z } = socket
      function led(dx, dy, w, tint) {
        matrix.makeScale(w, 0.009, 0.004).setPosition(x + dx, y + dy, z + 0.003)
        mesh.setMatrixAt(mesh.count, matrix)
        mesh.userData.items[mesh.count] = item
        mesh.setColorAt(mesh.count++, tint)
      }
      const busy = utilization(r, span)
      led(0, 0.024, 0.026, busy ? loadColor(color, busy) : idle)
      if (input ? r.xoff : r.marks) led(-0.007, -0.023, 0.011, ink[input ? 2 : 1])
      if (input ? r.xon : r.paused) led(0.007, -0.023, 0.011, ink[input ? 3 : 4])
    }
    mesh.instanceMatrix.needsUpdate = true
    if (mesh.instanceColor) mesh.instanceColor.needsUpdate = true
  }
}

// A real site location is a surface normal. Both the compact locator and
// the detailed port panel use this frame, including at the antimeridian.
export function installSites(layer, d, plan, label, floor, shadowSize) {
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
       // Keep the additive core below full scale so a crossing link
       // can still change its colour and win the same pixel in the ID pass.
       float l=.46*exp(-5.*d*d)+.29*(1.-smoothstep(.1,.28,d))+.65*(1.-smoothstep(.0,max(.025,fwidth(d)),abs(d-.72)));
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
  for (const site of sites) site.point = new V(...site.position)
  const room = machineRoom(layer, floor, shadowSize)
  const cube = new T.BoxGeometry()
  const rounded = new RoundedBoxGeometry(1, 1, 1, 2, 0.055)
  const models = new Map()

  function detail(site) {
    const g = new T.Group()
    g.matrixAutoUpdate = false
    g.matrix.copy(site.frame)
    sitesLayer.add(g)
    const steel = foreground(new T.MeshStandardMaterial({ metalness: 0.68, roughness: 0.4 }))
    const lights = foreground(new T.MeshBasicMaterial({ toneMapped: false }))
    const parts = []
    const matrix = new T.Matrix4()
    const color = new T.Color()
    const device = plan.devices[site.index]
    const node = device.item
    function part(x, y, z, w, h, l, tint, item = node) {
      parts.push({ matrix: new T.Matrix4().makeScale(w, h, l).setPosition(x, y, z), tint, item })
    }

    // Open four-post rack. Front uprights have folded channels and
    // three cage-nut positions per U. Keep the top open for inspection.
    const { top } = site
    for (const side of [-1, 1]) {
      const x = side * 0.77
      for (const z of [-0.636, 0.631]) {
        part(x, top / 2, z, 0.116, top, 0.122, 0x31363c)
        part(x, top / 2, z + 0.062, 0.091, top - 0.04, 0.013, 0x181e24)
      }
      part(x, 0.036, 0, 0.136, 0.07, 1.42, 0x3d464b)
      part(x, top - 0.032, 0, 0.122, 0.064, 1.42, 0x4a5158)
      part(side * 0.7, top / 2, 0.64, 0.09, top - 0.07, 0.04, 0x82888c)
      for (let u = 0; u < Math.round((top - 0.08) / 0.14); u++) {
        const y = 0.128 + u * 0.14
        part(x, y + 0.055, 0.703, 0.062, 0.006, 0.004, 0x8c9599)
        for (const dy of [-0.046, 0, 0.046]) part(x, y + dy, 0.702, 0.026, 0.026, 0.005, 0x06090c)
      }
    }
    // Rear tie and sliding rails support both short-depth chassis.
    part(0, top - 0.04, -0.636, 1.46, 0.065, 0.085, 0x40484f)
    for (const side of [-1, 1]) {
      for (const i of site.members) {
        const y = plan.devices[i].railY
        part(side * 0.676, y, 0, 0.061, 0.1, 1.26, 0x63686b)
      }
    }
    // A WAN with no attached host has a vented blank in that slot.
    if (site.blank) {
      part(0, 0.48, 0.652, 1.415, 0.255, 0.084, 0x171e24)
      for (let i = -3; i <= 3; i++) part(0, 0.48 + i * 0.028, 0.696, 1.25, 0.013, 0.019, 0x3c4449)
    }
    const title = d.placement.nodes[site.index].name
    const tagY = top - 0.161
    const tagX = device.id === 'host' ? 0 : -0.446
    part(tagX, tagY, 0.714, 0.287, 0.064, 0.009, 0xe3e6dd)
    label(g, [tagX, tagY, 0.72], title, Math.min(0.039, 0.42 / title.length), 0, 0x151b20)

    // Recess the readouts into a 2U faceplate. Socket order, LinkIds
    // and the independently selectable meter targets share the same pitch.
    const n = site.ports.length
    part(0, 0.2, 0.597, 1.418, 0.266, 0.198, 0x4b5259)
    for (const x of [-0.686, 0.686])
      for (const y of [0.107, 0.292]) part(x, y, 0.699, 0.025, 0.025, 0.013, 0x171a1d)
    const bays = site.ports.map(e => {
      const { bayX: x, pitch } = e
      const item = e.neutral ? node : { type: 'link', index: e.index, row: e.row, panel: true }
      part(x, 0.2, 0.697, pitch * 0.98, 0.234, 0.033, 0x101418, item)
      part(x, 0.2, 0.713, pitch * 0.93, 0.214, 0.014, 0x15222a, item)
      const caption = label(g, [x, 0.269, 0.724], 'L' + d.links[e.index].id, Math.min(0.039, pitch * 0.25))
      caption.color = e.neutral ? 0x8798a8 : 0xd5eff3
      return { e, x, item }
    })
    const cords = patchLeads(site, plan.devices, part)
    if (cords) {
      cords.material.alphaHash = true
      cords.userData.item = node
      g.add(cords)
    }
    const frame = new T.InstancedMesh(rounded, steel, parts.length)
    frame.castShadow = frame.receiveShadow = true
    frame.userData.items = parts.map(part => part.item)
    parts.forEach(({ matrix, tint }, i) => {
      frame.setMatrixAt(i, matrix)
      frame.setColorAt(i, color.set(tint))
    })
    g.add(frame)
    const shelf = site.access.filter(e => !e.neutral)
    const bars = new T.InstancedMesh(cube, lights, n * 12 + shelf.length)
    bars.frustumCulled = false
    bars.userData.items = []
    g.add(bars)
    const sockets = socketLamps(site, g, cube, lights)
    const labels = g.children.filter(o => o.isTroikaText)
    steel.alphaHash = lights.alphaHash = true

    function bar(x, y, w, h, tint, item) {
      matrix.makeScale(w, h, 0.004).setPosition(x, y, 0.724)
      bars.setMatrixAt(bars.count, matrix)
      bars.userData.items[bars.count] = item
      bars.setColorAt(bars.count++, tint)
    }
    function update(rows, width, opacity, active) {
      steel.opacity = lights.opacity = opacity
      if (cords) cords.material.opacity = opacity
      for (const t of labels) t.fillOpacity = opacity
      sockets(rows, width)
      bars.count = 0
      if (!rows) return
      for (const { e, x, item } of bays) {
        if (e.neutral) continue
        const r = rows[e.row]
        const u = utilization(r, width)
        const pitch = e.pitch
        const level = queueLevel(e, r)
        const selected = active?.links.has(e.index)
        bar(x, 0.104, pitch * 0.73, 0.004, selected ? color.set(0xb9ffef) : idle, item)
        bar(x, 0.123, pitch * Math.max(0.02, u * 0.73), 0.013, u ? loadColor(color, u) : idle, item)
        for (let j = 0; j < 10; j++) {
          const fill = T.MathUtils.clamp(level * 10 - j, 0, 1)
          bar(x, 0.145 + j * 0.0106, pitch * 0.73, 0.0065 * (fill || 0.25), fill ? ink[0] : idle, item)
        }
      }
      shelf.forEach((e, i) => {
        const level = queueLevel(e, rows[e.row])
        if (!level) return
        const pitch = 1.22 / shelf.length
        bar(-0.61 + pitch * (i + level / 2), 0.318, pitch * level, 0.01, ink[0], e.item)
      })
      bars.instanceMatrix.needsUpdate = true
      if (bars.instanceColor) bars.instanceColor.needsUpdate = true
    }
    function release() {
      g.removeFromParent()
      for (const o of g.children) {
        if (o.isInstancedMesh) o.dispose()
        if (o.isTroikaText) {
          for (const mat of [o.material].flat()) mat.dispose()
          o.dispose()
        }
      }
      cords?.geometry.dispose()
      cords?.material.dispose()
      steel.dispose()
      lights.dispose()
    }
    return { g, update, release }
  }
  function queueLevel(e, r) {
    const link = d.links[e.index]
    return link.limit_unit === 2 ? Number(r.wait) / Number(link.limit) : queueScale(r.wait)
  }
  const matrix = new T.Matrix4(),
    s = new V()
  return (eye, rows, width, active, target) => {
    let count = 0
    let closest,
      best = Infinity
    for (const site of sites) {
      const distance = eye.distanceTo(site.point) / site.scale
      site.distance = distance
      if (distance >= 6) continue
      // The camera can be nearer the next city than the rack in its sights.
      const score = distance + (target ? target.distanceTo(site.point) / site.scale : 0)
      if (score < best) {
        best = score
        closest = site
      }
    }
    const inside = 1 - T.MathUtils.smoothstep(closest?.distance ?? 6, 3.6, 6)
    const outside = 1 - T.MathUtils.smoothstep(inside, 0, 0.55)
    for (const site of sites) {
      const { distance } = site
      const amount = T.MathUtils.smoothstep(distance, near, far)
      site.coverage = (1 - amount) * (site === closest ? 1 : outside)
      if (distance < far + 2 && !models.has(site)) models.set(site, detail(site))
      const m = models.get(site)
      if (m) {
        if (distance > far + 5) {
          m.release()
          models.delete(site)
        } else {
          m.g.visible = site.coverage >= 1 / 255
          if (m.g.visible) {
            m.update(rows, width, site.coverage, active)
          }
        }
      }
      if (!amount || !outside) continue
      s.setScalar(compact * amount * outside)
      halos.userData.items[count] = plan.devices[site.index].item
      halos.setMatrixAt(count++, matrix.copy(site.lens).scale(s))
    }
    halos.count = count
    halos.instanceMatrix.needsUpdate = true
    halos.frustumCulled = false
    room(closest, eye, inside)
    return inside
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
  return (eye, camera, focus, inside = 0) => {
    const width = innerWidth,
      height = innerHeight
    let count = 0
    const occupied = []
    const current = focus?.type === 'node' ? sites.find(s => s.members.includes(focus.index)) : null
    const visible = current ? [current, ...sample.filter(s => s !== current)] : sample
    const opacity = 1 - inside
    for (const site of visible) {
      if (!opacity) break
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
      g.style.opacity = String(opacity * T.MathUtils.smoothstep(distance, 4, 8))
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
