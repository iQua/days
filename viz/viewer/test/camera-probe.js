import { Box3, Matrix4, Quaternion, Vector3 } from 'three'

// Index by world X/Z, then test the eye in each candidate's own frame.
// A world-aligned box alone would fill the aisles of rotated pods.
export function cameraProbe(layer, fleet, models) {
  const grid = new Map()
  const cell = n => Math.floor(n / 2)
  const world = new Box3()
  function add(bounds, matrix, geometryType) {
    world.copy(bounds).applyMatrix4(matrix)
    const solid = { bounds, inverse: matrix.clone().invert(), cylinder: geometryType === 'CylinderGeometry' }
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
    add(modelBounds.get(id), matrix)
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
  return ({ eye, camera }, targets = []) => {
    const candidates = grid.get(cell(eye.x) + ',' + cell(eye.z))
    const inside =
      candidates?.some(({ bounds, inverse, cylinder }) => {
        p.copy(eye).applyMatrix4(inverse)
        return bounds.containsPoint(p) && (!cylinder || p.x * p.x + p.z * p.z <= 1)
      }) ?? false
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
}
