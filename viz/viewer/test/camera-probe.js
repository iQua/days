import { Box3, Matrix4, Quaternion, Vector3 } from 'three'
import { basis } from '../sites.js'

// Independent envelopes for the lazy 2U console, blank and side frames.
export function siteBoxes({ members = [], blank }) {
  const top = 0.64 + 0.28 * (blank ? 1 : members.length - 1)
  const boxes = [['console', new Box3(new Vector3(-0.71, 0.067, 0.498), new Vector3(0.71, 0.333, 0.72))]]
  boxes.push([
    'rear tie',
    new Box3(new Vector3(-0.73, top - 0.073, -0.679), new Vector3(0.73, top - 0.007, -0.593)),
  ])
  if (blank) boxes.push(['blank', new Box3(new Vector3(-0.71, 0.352, 0.61), new Vector3(0.71, 0.608, 0.706))])
  for (const [a, b] of [
    [-0.845, -0.655],
    [0.655, 0.845],
  ])
    boxes.push(['rail', new Box3(new Vector3(a, 0, -0.71), new Vector3(b, top, 0.71))])
  return boxes
}

// Index by world X/Z, then test the eye in each candidate's own frame.
export function cameraProbe(layer, fleet, models, sites, margin = 0) {
  const grid = new Map()
  const solids = []
  let roof = -Infinity,
    shellSq = 0
  const cell = n => Math.floor(n / 2)
  const world = new Box3()
  function add(bounds, matrix, id) {
    if (margin) {
      const scale = new Vector3().setFromMatrixScale(matrix)
      bounds = bounds.clone().expandByVector(new Vector3().setScalar(margin).divide(scale))
    }
    world.copy(bounds).applyMatrix4(matrix)
    const solid = { bounds, matrix: matrix.clone(), inverse: matrix.clone().invert(), id }
    solids.push(solid)
    roof = Math.max(roof, world.max.y)
    if (sites) {
      const extent = k => Math.max(Math.abs(world.min[k]), Math.abs(world.max[k]))
      shellSq = Math.max(shellSq, extent('x') ** 2 + extent('y') ** 2 + extent('z') ** 2)
    }
    for (let x = cell(world.min.x); x <= cell(world.max.x); x++) {
      for (let z = cell(world.min.z); z <= cell(world.max.z); z++) {
        const key = x + ',' + z
        if (!grid.has(key)) grid.set(key, [])
        grid.get(key).push(solid)
      }
    }
  }

  const modelBounds = new Map()
  for (const { id, matrix } of fleet) {
    if (!modelBounds.has(id)) {
      const box = new Box3()
      for (const { bounds } of models[id].lods) {
        box.expandByPoint(new Vector3(...bounds.min))
        box.expandByPoint(new Vector3(...bounds.max))
      }
      modelBounds.set(id, box)
    }
    add(modelBounds.get(id), matrix, id)
  }
  for (const site of sites ?? []) {
    const frame = site.frame ?? basis(site.position).setPosition(...site.position)
    for (const [id, box] of siteBoxes(site)) add(box, frame, id)
  }
  const matrix = new Matrix4()
  for (const mesh of layer.children) {
    const geometry = mesh.geometry
    geometry.computeBoundingBox()
    for (let i = 0; i < mesh.count; i++) {
      mesh.getMatrixAt(i, matrix)
      add(geometry.boundingBox, matrix, geometry.type)
    }
  }

  const p = new Vector3()
  const rotation = new Quaternion()
  function obstacle(eye) {
    const candidates = grid.get(cell(eye.x) + ',' + cell(eye.z))
    if (!candidates) return
    for (const { bounds, inverse, id } of candidates) {
      p.copy(eye).applyMatrix4(inverse)
      if (bounds.containsPoint(p)) return id
    }
  }
  function probe({ eye, camera }, targets = []) {
    const inside = !!obstacle(eye)
    // The viewer translates the scene by -eye. Its camera only rotates.
    rotation.copy(camera.quaternion).invert()
    const visible = targets.every(target => {
      p.subVectors(target, eye).applyQuaternion(rotation)
      if (-p.z < camera.near || -p.z > camera.far) return false
      p.applyMatrix4(camera.projectionMatrix)
      return Math.abs(p.x) <= 1 && Math.abs(p.y) <= 1
    })
    return { inside, visible }
  }
  // Clip the segment to each local slab.
  const step = new Vector3()
  function crosses({ inverse, bounds }, a, b) {
    p.copy(a).applyMatrix4(inverse)
    step.copy(b).applyMatrix4(inverse).sub(p)
    let near = 0,
      far = 1
    for (const axis of ['y', 'x', 'z']) {
      if (step[axis] === 0) {
        if (p[axis] < bounds.min[axis] || p[axis] > bounds.max[axis]) return false
        continue
      }
      const u = (bounds.min[axis] - p[axis]) / step[axis]
      const v = (bounds.max[axis] - p[axis]) / step[axis]
      near = Math.max(near, Math.min(u, v))
      far = Math.min(far, Math.max(u, v))
      if (near > far) return false
    }
    return true
  }
  probe.segment = (a, b) => {
    if (Math.min(a.y, b.y) > roof) return
    if (sites) {
      step.subVectors(b, a)
      const t = Math.max(0, Math.min(1, -step.dot(a) / (step.lengthSq() || 1)))
      if (p.copy(a).addScaledVector(step, t).lengthSq() > shellSq) return
    }
    const lastX = cell(Math.max(a.x, b.x))
    const lastZ = cell(Math.max(a.z, b.z))
    for (let x = cell(Math.min(a.x, b.x)); x <= lastX; x++) {
      for (let z = cell(Math.min(a.z, b.z)); z <= lastZ; z++) {
        const candidates = grid.get(x + ',' + z)
        if (!candidates) continue
        for (const solid of candidates) if (crosses(solid, a, b)) return solid.id
      }
    }
  }
  probe.solids = solids
  probe.obstacle = obstacle
  return probe
}
