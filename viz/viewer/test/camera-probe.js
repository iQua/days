import { Box3, Matrix4, Quaternion, Vector3 } from 'three'
import { basis } from '../sites.js'

// Index by world X/Z, then test the eye in each candidate's own frame.
// A world-aligned box alone would fill the aisles of rotated pods.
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
  // Geographic panels are lazy in the renderer. Include their shells,
  // display faces and the circular base even when no labels are loaded.
  for (const { position } of sites ?? []) {
    const frame = basis(position).setPosition(...position)
    add(new Box3(new Vector3(-0.76, 0.0625, 0.4975), new Vector3(0.76, 0.334, 0.7205)), frame, 'console')
    add(
      new Box3(new Vector3(-1.13, 0.0045, -1.13), new Vector3(1.13, 0.0795, 1.13)),
      frame,
      'CylinderGeometry',
    )
  }
  const matrix = new Matrix4()
  for (const mesh of layer.children) {
    const geometry = mesh.geometry
    if (geometry.type === 'PlaneGeometry' || geometry.type === 'TorusGeometry') continue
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
      if (
        bounds.containsPoint(p) &&
        (id !== 'CylinderGeometry' || p.x * p.x + p.z * p.z <= bounds.max.x ** 2)
      )
        return id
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
  // Clip the segment to each local slab. For a circular base, minimize
  // the squared distance to its axis over the remaining interval.
  const step = new Vector3()
  function crosses({ inverse, bounds, id }, a, b) {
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
    if (id !== 'CylinderGeometry') return true
    const t = -(p.x * step.x + p.z * step.z) / (step.x ** 2 + step.z ** 2 || 1)
    p.addScaledVector(step, Math.max(near, Math.min(far, t)))
    return p.x ** 2 + p.z ** 2 <= bounds.max.x ** 2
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
