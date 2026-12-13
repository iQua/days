import { Box3, Vector3 as V } from 'three'

// Certify an open exit independently of the viewer. A vertical clearance
// test alone would discard the very cases where the camera needs to turn.
export function* starts(raw, padded, radius, count, devices, gaps) {
  let state = 0x624
  function random() {
    state = (Math.imul(1664525, state) + 1013904223) >>> 0
    return state / 2 ** 32
  }
  const aim = eye =>
    new V(random() - 0.5, random() - 0.5, random() - 0.5).setLength(0.1 + 6 * random()).add(eye)
  const world = new Box3()
  let sky = -Infinity
  for (const { bounds, matrix } of padded.solids) {
    world.copy(bounds).applyMatrix4(matrix)
    const top = radius ? world.getCenter(new V()).length() + world.getSize(new V()).length() : world.max.y
    sky = Math.max(sky, top + 1)
  }
  const clear = point =>
    !padded.segment(point, radius ? point.clone().setLength(sky) : point.clone().setY(sky))
  function sideExit(point) {
    const up = radius ? point.clone().normalize() : new V(0, 1, 0)
    const side = new V().crossVectors(up, Math.abs(up.x) < 0.9 ? new V(1, 0, 0) : new V(0, 0, 1)).normalize()
    for (let i = 0; i < 12; i++) {
      side.applyAxisAngle(up, Math.PI / 6)
      for (const d of [0.06, 0.2, 0.5, 1.2, 3, 7, 15]) {
        const end = point.clone().addScaledVector(side, d)
        if (padded.segment(point, end)) break
        if (clear(end)) return true
      }
    }
    return false
  }

  for (let i = 0, attempts = 0; i < count; attempts++) {
    if (attempts > count * 1000) throw Error('Insufficient open free-flight positions')
    const { id, bounds, matrix } = raw.solids[Math.floor(random() * raw.solids.length)]
    const near = i % 4 === 0
    const overhead = i % 4 === 1
    const distance = near ? 0.0001 + random() * 0.0048 : 0.008 + random() ** 2
    const eye = bounds
      .getSize(new V())
      .multiply(new V(random(), random(), random()))
      .add(bounds.min)
    const normal = new V()
    if (id === 'CylinderGeometry') {
      const angle = random() * Math.PI * 2
      normal.set(Math.cos(angle), 0, Math.sin(angle))
      eye.x = normal.x * bounds.max.x
      eye.z = normal.z * bounds.max.x
    } else {
      const axis = ['x', 'y', 'z'][Math.floor(random() * 3)]
      normal[axis] = random() < 0.5 ? -1 : 1
      eye[axis] = normal[axis] < 0 ? bounds.min[axis] : bounds.max[axis]
    }
    normal.transformDirection(matrix)
    eye.applyMatrix4(matrix).addScaledVector(normal, distance)
    if ((radius && eye.length() <= radius + 0.006) || raw.obstacle(eye)) continue
    // A close start has an unpadded outward step to the open clearance
    // envelope. The entire remaining exit is proven outside the padding.
    if (near !== !!padded.obstacle(eye)) continue
    const point = near ? eye.clone().addScaledVector(normal, 0.008) : eye
    if (near && (raw.segment(eye, point) || padded.obstacle(point))) continue
    const under = !clear(point)
    if ((overhead && !under) || (under && !sideExit(point))) continue
    yield { eye, target: aim(eye), near, under, id, index: i++ }
  }

  // Also place the camera strictly between neighbouring chassis. Follow
  // the curvature of the surface between sites on the globe.
  const centers = devices.map(d => d.bounds.getCenter(new V()))
  for (let i = 0, tries = 0; i < gaps; tries++) {
    if (tries > gaps * 1000) throw Error('Insufficient open gaps')
    const a = centers[Math.floor(random() * centers.length)]
    let b,
      best = Infinity
    for (const other of centers) {
      const d = a.distanceToSquared(other)
      if (d && d < best) {
        b = other
        best = d
      }
    }
    const t = 0.25 + random() * 0.5
    const eye = a.clone().lerp(b, t)
    if (radius) eye.setLength(a.length() * (1 - t) + b.length() * t)
    if (padded.obstacle(eye)) continue
    const under = !clear(eye)
    if (under && !sideExit(eye)) continue
    yield { eye, target: aim(eye), near: false, under, id: 'gap', index: count + i++ }
  }
}
