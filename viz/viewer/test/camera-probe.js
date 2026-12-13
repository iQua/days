import { Box3, Matrix4, Quaternion, Vector3 } from 'three'
import { basis } from '../sites.js'

// Index by world X/Z, then test the eye in each candidate's own frame.
// A world-aligned box alone would fill the aisles of rotated pods.
export function cameraProbe(layer, fleet, models, sites, margin = 0) {
  const grid = new Map()
  const cell = n => Math.floor(n / 2)
  const world = new Box3()
  function add(bounds, matrix, id) {
    if (margin) {
      const scale = new Vector3().setFromMatrixScale(matrix)
      bounds = bounds.clone().expandByVector(new Vector3().setScalar(margin).divide(scale))
    }
    world.copy(bounds).applyMatrix4(matrix)
    const solid = { bounds, inverse: matrix.clone().invert(), id }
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
  probe.obstacle = obstacle
  return probe
}
