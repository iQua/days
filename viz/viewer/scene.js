import * as T from 'three'
import { OrbitControls } from 'three/addons/controls/OrbitControls.js'
import { RoundedBoxGeometry } from 'three/addons/geometries/RoundedBoxGeometry.js'
import { tier } from './store.js'

const V = T.Vector3
const spread = (i, n, span) => ((i + 0.5) / n - 0.5) * span
const gradient = [0x435e78, 0x51a4ed, 0x52edd6, 0xffcb62].map(c => new T.Color(c))
const up = new V(0, 1, 0)

export function createScene(root, labelRoot, redraw) {
  const renderer = new T.WebGLRenderer({ alpha: true, antialias: true })
  renderer.setPixelRatio(Math.min(devicePixelRatio, 2))
  root.append(renderer.domElement)
  const scene = new T.Scene()
  const camera = new T.OrthographicCamera(-8, 8, 5, -5, 0.1, 100)
  const controls = new OrbitControls(camera, renderer.domElement)
  controls.minZoom = 0.5
  controls.maxZoom = 8
  controls.addEventListener('change', redraw)
  function home() {
    camera.position.set(4, 8, 27)
    camera.zoom = 1
    camera.updateProjectionMatrix()
    controls.target.set(0, 0, 0)
    controls.update()
  }
  const light = new T.DirectionalLight(0xf4faff, 2.3)
  light.position.set(-4, 10, 6)
  const grid = new T.GridHelper(44, 44, 0x4c718c, 0x426078)
  grid.material.transparent = true
  grid.material.opacity = 0.19
  grid.position.y = -3
  scene.add(grid, new T.HemisphereLight(0xb6dfff, 0x607792, 1.65), light)

  const fabric = new T.Group()
  scene.add(fabric)
  const labels = []
  const obj = new T.Object3D()
  const color = new T.Color()

  function instances(geometry, material, count) {
    const mesh = new T.InstancedMesh(geometry, material, count)
    mesh.frustumCulled = false
    fabric.add(mesh)
    return mesh
  }
  function boxBatch(boxes, geometry, material) {
    const mesh = instances(geometry, material, boxes.length)
    boxes.forEach(([pos, w, h, d, tint], i) => {
      obj.position.copy(pos)
      obj.scale.set(w, h, d)
      obj.quaternion.identity()
      obj.updateMatrix()
      mesh.setMatrixAt(i, obj.matrix)
      mesh.setColorAt(i, color.setHex(tint))
    })
  }
  function label(text, pos) {
    const el = document.createElement('div')
    el.className = 'label'
    el.textContent = text
    labelRoot.append(el)
    labels.push({ el, pos })
  }

  function hardware(d) {
    const levels = new Map()
    d.hardware.forEach((device, index) => {
      const level = device.kind ? (device.tier === 2 ? 2 : 1) : 0
      if (!levels.has(level)) levels.set(level, [])
      levels.get(level).push(index)
    })
    const nodes = []
    const shells = [],
      faces = [],
      ports = []
    for (const [levelIndex, level] of [...levels.keys()].sort().entries()) {
      const list = levels.get(level)
      const n = list.length
      const host = !level
      const dense = n > 32
      const sparse = n <= 4
      const cols = Math.min(n, dense ? 64 : 16)
      const rows = Math.ceil(n / cols)
      const span = Math.min(15, cols * (sparse ? 6.4 : 2.2))
      const w = Math.min(host ? 2.55 : 3, (span / cols) * (dense ? 0.85 : 0.76))
      const h = dense ? 0.065 : sparse ? 0.45 : 0.25
      const depth = dense ? 3.5 / rows : sparse ? 1.24 : 0.8
      const y = (levelIndex - (levels.size - 1) / 2) * (levels.size === 2 ? 2.8 : 2.05)
      const z = -y * 0.83
      const tint = host ? 0x71ecdb : level === 1 ? 0x65dafa : 0xadaeff
      list.forEach((index, i) => {
        // At scale fill columns first, keeping neighboring GPU IDs in one bank.
        const col = dense ? Math.floor(i / rows) : i % cols
        const row = dense ? i % rows : Math.floor(i / cols)
        const pos = new V(spread(col, cols, span), y, z + spread(row, rows, dense ? 4.4 : 1.8))
        nodes[index] = pos
        const offset = (x, y, z) => pos.clone().add(new V(x, y, z))
        shells.push([pos, w, h, depth, host ? 0x496582 : level === 1 ? 0x487390 : 0x62749c])
        if (dense) {
          ports.push([offset(0, h / 2, 0), w * 0.62, 0.01, depth * 0.58, 0x529f9f])
          return
        }
        faces.push([offset(0, 0, depth / 2), w * 0.94, h * 0.74, 0.04, 0x0b2134])
        const count = host ? 1 : sparse ? 12 : 5
        for (let j = 0; j < count; j++)
          ports.push([
            offset(spread(j, count, w * 0.83), 0, depth / 2 + 0.026),
            (w * 0.55) / count,
            h * 0.22,
            0.02,
            tint,
          ])
        if (host) {
          faces.push([offset(0, h / 2, 0), 0.86 * w, 0.04, depth * 0.75, 0x132c44])
          for (let j = 0; j < 8; j++)
            ports.push([offset(spread(j, 8, w * 0.72), h / 2 + 0.03, 0), 0.035, 0.025, 0.55, 0x799cb3])
        }
        const device = d.hardware[index]
        if (sparse) label(tier(device) + ' ' + device.id, offset(0, host ? -0.68 : 0.69, host ? 0.65 : -0.42))
      })
      if (!sparse) {
        const name = ['GPUs', list.every(i => d.hardware[i].tier === 1) ? 'leaves' : 'switches', 'spines'][
          level
        ]
        label(
          n.toLocaleString('en-US') + ' ' + name,
          new V(0, y + (host ? -0.55 : 0.55), z + (dense ? 2.1 : 0)),
        )
      }
    }
    boxBatch(
      shells,
      d.n_hw > 256 ? new T.BoxGeometry() : new RoundedBoxGeometry(1, 1, 1, 1, 0.09),
      new T.MeshStandardMaterial({ roughness: 0.6, metalness: 0.15 }),
    )
    boxBatch(faces, new T.BoxGeometry(), new T.MeshStandardMaterial())
    boxBatch(ports, new T.BoxGeometry(), new T.MeshBasicMaterial())
    return nodes
  }

  let edges, cables, arrows, marks, commands, pauses, radius
  function build(d, groups) {
    for (const mesh of fabric.children) {
      mesh.dispose?.()
      mesh.geometry.dispose()
      mesh.material.dispose()
    }
    fabric.clear()
    labelRoot.replaceChildren()
    labels.length = 0
    home()
    if (!d) return
    const nodes = hardware(d)
    const branches = []
    const wide = groups.length <= 16
    radius = wide ? 0.038 : groups.length <= 128 ? 0.022 : 0.009
    const center = set => [...set].reduce((sum, i) => sum.add(nodes[i]), new V()).divideScalar(set.size)
    const lanes = new Map()
    edges = groups.map((group, i) => {
      const sources = new Set(),
        targets = new Set()
      for (const j of group) {
        const link = d.links[j]
        sources.add(d.lps[link.sender].hw)
        targets.add(link.to)
      }
      let a = center(sources),
        b = center(targets)
      // A mixed group has no single owner or path. Keep connectivity neutral
      // and show a freestanding peak meter identified by the group's first ID.
      const meter = (sources.size > 1 && targets.size > 1) || a.equals(b)
      if (meter) {
        for (const j of group) {
          const link = d.links[j]
          branches.push(nodes[d.lps[link.sender].hw], nodes[link.to])
        }
        const cols = Math.min(groups.length, wide ? 4 : 10)
        const rows = Math.ceil(groups.length / cols)
        const x = spread(i % cols, cols, Math.min(14, cols * 5))
        const y = -0.14 - spread(Math.floor(i / cols), rows, Math.min(5, rows * (wide ? 1.2 : 0.6)))
        const half = Math.min(1.5, 6 / cols)
        a = new V(x - half, y, 2)
        b = new V(x + half, y, 2)
        if (wide)
          label((group.length === 1 ? 'L' : 'G') + d.links[group[0]].id + ' · peak', new V(x, y + 0.48, 2))
      } else {
        // Keep parallel links in dictionary order on one side of the
        // centerline. The reverse direction's normal points the other way.
        const key = a.toArray().join() + '/' + b.toArray().join()
        const lane = lanes.get(key) || 0
        lanes.set(key, lane + 1)
        const offset = b
          .clone()
          .sub(a)
          .cross(new V(0, 0, 1))
          .normalize()
        offset.multiplyScalar((wide ? 0.21 : 0.085) + lane * radius * 7)
        a.add(offset)
        b.add(offset)
        // Only the shared trunk carries the group color. Gray branches
        // identify potential members and never imply a particular winner.
        for (const [set, near, far] of [
          [sources, a, b],
          [targets, b, a],
        ]) {
          if (set.size < 2) continue
          near.lerp(far, 0.55)
          for (const index of set) branches.push(nodes[index], near)
        }
      }
      return { a, b, meter }
    })
    if (branches.length)
      fabric.add(
        new T.LineSegments(
          new T.BufferGeometry().setFromPoints(branches),
          new T.LineBasicMaterial({
            color: 0x658499,
            transparent: true,
            opacity: d.n_links > 256 ? 0.15 : 0.54,
          }),
        ),
      )
    const batch = (shape, n = groups.length) => instances(shape, new T.MeshBasicMaterial(), n)
    cables = batch(new T.CylinderGeometry(1, 1, 1, 8, 1, true))
    arrows = batch(new T.ConeGeometry(1, 1, 10))
    marks = batch(new T.OctahedronGeometry())
    commands = batch(new T.IcosahedronGeometry(1, 1), groups.length * 2)
    pauses = batch(new T.BoxGeometry(), groups.length * 2)
    edges.forEach(({ a, b, meter }, i) => {
      const delta = b.clone().sub(a)
      obj.position.lerpVectors(a, b, 0.5)
      obj.scale.set(radius, delta.length(), radius)
      obj.quaternion.setFromUnitVectors(up, delta.normalize())
      obj.updateMatrix()
      cables.setMatrixAt(i, obj.matrix)
      obj.position.lerpVectors(a, b, 0.53)
      obj.scale.setScalar(meter ? 0 : radius * 3)
      obj.scale.y *= 2.6
      obj.updateMatrix()
      arrows.setMatrixAt(i, obj.matrix)
    })
  }

  function update(samples, width, focus) {
    const size = radius * 3.3
    obj.quaternion.identity()
    marks.count = commands.count = pauses.count = 0
    function signal(mesh, edge, u, tint, dx = 0) {
      obj.position.lerpVectors(edge.a, edge.b, u)
      obj.position.x += size * dx
      obj.position.z += size * 0.75
      if (mesh === pauses) obj.scale.set(0.55 * size, 2 * size, 0.7 * size)
      else obj.scale.setScalar(mesh === marks ? size * 1.34 : size)
      obj.updateMatrix()
      mesh.setMatrixAt(mesh.count, obj.matrix)
      mesh.setColorAt(mesh.count++, color.setHex(tint))
    }
    edges.forEach((edge, i) => {
      const r = samples?.[i]
      const heat = r ? (3 * Number(r.busy)) / Number(width) : 0
      const k = Math.min(2, Math.floor(heat))
      color.copy(gradient[k]).lerp(gradient[k + 1], heat - k)
      if (focus != null && i !== focus) color.multiplyScalar(0.25)
      cables.setColorAt(i, color)
      arrows.setColorAt(i, color)
      if (!r || (focus != null && i !== focus)) return
      if (r.marks) signal(marks, edge, 0.35, 0xc291ff)
      if (r.xoff) signal(commands, edge, 0.73, 0xff884d)
      if (r.xon) signal(commands, edge, 0.63, 0x9cff8c)
      if (r.paused) {
        signal(pauses, edge, 0.21, 0xff72b1, -0.54)
        signal(pauses, edge, 0.21, 0xff72b1, 0.54)
      }
    })
    for (const mesh of [cables, arrows, marks, commands, pauses]) {
      if (mesh.instanceColor) mesh.instanceColor.needsUpdate = true
      if (mesh !== cables && mesh !== arrows) mesh.instanceMatrix.needsUpdate = true
    }
  }

  new ResizeObserver(() => {
    const w = root.clientWidth,
      h = root.clientHeight
    const aspect = w / h
    const height = Math.max(9.3, 16.8 / aspect)
    Object.assign(camera, {
      top: height / 2,
      bottom: -height / 2,
      left: (-height * aspect) / 2,
      right: (height * aspect) / 2,
    })
    camera.updateProjectionMatrix()
    renderer.setSize(w, h, false)
    redraw()
  }).observe(root)

  const projected = new V()
  function render() {
    renderer.render(scene, camera)
    for (const { el, pos } of labels) {
      projected.copy(pos).project(camera)
      el.style.left = (projected.x + 1) * 50 + '%'
      el.style.top = (1 - projected.y) * 50 + '%'
    }
  }
  home()
  return { build, update, render, home }
}
