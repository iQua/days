import { Box3, Ray, Vector3 as V } from 'three'

// Keep the camera outside each oriented box with a world-space cushion.
// sqrt(3) covers the projection of the local padding onto any world axis.
const margin = 0.005
const padding = Math.sqrt(3) * margin

// Keep the world boxes for rejection only. In particular the world box of
// a rotated row of racks fills in the service aisle between adjacent rows.
function index(items) {
  const bounds = new Box3()
  for (const item of items) bounds.union(item.bounds)
  if (items.length <= 12) return { bounds, items }
  const size = bounds.getSize(new V())
  const axis = size.x >= size.y && size.x >= size.z ? 'x' : size.y >= size.z ? 'y' : 'z'
  const middle = bounds.getCenter(new V())[axis]
  const a = [],
    b = []
  for (const item of items) {
    const { min, max } = item.bounds
    ;(min[axis] + max[axis] < 2 * middle ? a : b).push(item)
  }
  if (!a.length || !b.length) return { bounds, items }
  return { bounds, items: [index(a), index(b)] }
}

// Camera candidates are tested with a finite ray cast outwards from
// the selected surface. The first obstruction also gives the maximum
// range of a closer shot when none of the full-range candidates fit.
export function sightlines(plan, fleet, platforms = []) {
  const solids = [...fleet, ...platforms]
  for (const site of plan.sites ?? []) {
    const localBox = new Box3(new V(-0.76, 0.0625, 0.4975), new V(0.76, 0.334, 0.7205))
    solids.push({ localBox, matrix: site.frame, bounds: localBox.clone().applyMatrix4(site.frame) })
    // The site plinth supports the hardware. It obstructs movement but
    // is the ground itself when tracing a tour's geographic focus.
    const base = new Box3(new V(-1.13, 0.0045, -1.13), new V(1.13, 0.0795, 1.13))
    solids.push({
      localBox: base,
      matrix: site.frame,
      bounds: base.clone().applyMatrix4(site.frame),
      cylinder: true,
      floor: true,
    })
  }
  const root = index(solids)
  const center = plan.devices
    .reduce((sum, d) => sum.add(d.bounds.getCenter(new V())), new V())
    .divideScalar(plan.devices.length)
  const radius = plan.sites ? Math.hypot(...plan.positions[0]) : 0
  const altitude = eye => (radius ? eye.length() : eye.y)
  let ceiling = root.bounds.max.y
  if (radius) {
    ceiling = radius
    for (const {
      bounds: { min, max },
    } of solids) {
      const limit = key => Math.max(Math.abs(min[key]), Math.abs(max[key]))
      ceiling = Math.max(ceiling, Math.hypot(limit('x'), limit('y'), limit('z')))
    }
  }
  ceiling += 2 * padding
  const ray = new Ray(),
    local = new Ray()
  const point = new V(),
    span = new Box3()
  let lengthSq, destination, leaving

  function prepare(body) {
    body.inverse ??= body.matrix.clone().invert()
    body.padded ??= body.localBox
      .clone()
      .expandByVector(new V(margin, margin, margin).divide(new V().setFromMatrixScale(body.matrix)))
  }
  // A round plinth has no corners. Clip the segment against its two
  // caps, then find the closest point to the axis in that interval.
  const tip = new V()
  function obstructs(body) {
    if (leaving?.has(body)) return false
    prepare(body)
    const box = body.padded
    local.copy(ray).applyMatrix4(body.inverse)
    if (body.cylinder) {
      const a = local.origin
      const d = tip.copy(destination).applyMatrix4(body.inverse).sub(a)
      if (d.y === 0 && (a.y < box.min.y || a.y > box.max.y)) return false
      const low = d.y ? (box.min.y - a.y) / d.y : 0
      const high = d.y ? (box.max.y - a.y) / d.y : 1
      const t0 = Math.max(0, Math.min(low, high))
      const t1 = Math.min(1, Math.max(low, high))
      if (t0 > t1) return false
      const t = -(a.x * d.x + a.z * d.z) / (d.x * d.x + d.z * d.z || 1)
      point.copy(a).addScaledVector(d, Math.max(t0, Math.min(t1, t)))
      return point.x * point.x + point.z * point.z <= box.max.x ** 2
    }
    return (
      box.containsPoint(local.origin) ||
      (local.intersectBox(box, point) &&
        point.applyMatrix4(body.matrix).distanceToSquared(ray.origin) <= lengthSq)
    )
  }
  function blocked(node) {
    node.sweep ??= node.bounds.clone().expandByScalar(padding)
    if (!node.sweep.intersectsBox(span) || !ray.intersectsBox(node.sweep)) return false
    if (node.items) return node.items.some(blocked)
    if (node.parts) return node.parts.some(obstructs)
    return obstructs(node)
  }
  function passage(from, to, contacts) {
    destination = to
    leaving = contacts
    lengthSq = from.distanceToSquared(to)
    ray.origin.copy(from)
    ray.direction.subVectors(to, from).normalize()
    if (radius && !contacts?.has(null)) {
      const nearest = Math.max(0, Math.min(Math.sqrt(lengthSq), -ray.direction.dot(from)))
      if (ray.at(nearest, point).lengthSq() <= (radius + margin) ** 2) return false
    }
    span.makeEmpty().expandByPoint(from).expandByPoint(to)
    return !blocked(root)
  }
  function open(eye) {
    if (altitude(eye) >= ceiling) return true
    return passage(eye, radius ? eye.clone().setLength(ceiling) : eye.clone().setY(ceiling))
  }

  // Manual flight can leave the eye in the clearance shell. The nearest
  // surface point defines a separating plane for each convex solid.
  // The first step may leave those shells only on the open side of every
  // such plane. All other obstacles retain their full padding.
  function contactsAt(eye) {
    const contacts = new Map()
    function visit(node) {
      if (node.bounds && node.bounds.distanceToPoint(eye) > padding) return
      if (node.items) return node.items.forEach(visit)
      if (node.parts) return node.parts.forEach(visit)
      prepare(node)
      const p = point.copy(eye).applyMatrix4(node.inverse)
      if (!node.padded.containsPoint(p)) return
      if (node.cylinder) {
        const r = Math.hypot(p.x, p.z)
        if (r > node.padded.max.x) return
        if (r > node.localBox.max.x) {
          p.x *= node.localBox.max.x / r
          p.z *= node.localBox.max.x / r
        }
      }
      p.clamp(node.localBox.min, node.localBox.max).applyMatrix4(node.matrix)
      contacts.set(node, eye.clone().sub(p))
    }
    visit(root)
    if (radius && eye.length() <= radius + margin)
      contacts.set(null, eye.clone().setLength(Math.max(0, eye.length() - radius)))
    return contacts
  }

  function outward(axis, contacts) {
    for (const n of contacts.values()) if (axis.dot(n) < -1e-10) return false
    return true
  }

  // Check the complete withdrawal and the entire shaft before committing
  // to either. If the view faces the exit, the escape can be forward.
  function shaft(eye, normal, range, contacts) {
    const stop = new V()
    for (let step = range; step > 1e-5; step *= 0.5) {
      stop.copy(eye).addScaledVector(normal, step)
      if (passage(eye, stop) && open(stop)) return stop
    }
    if (open(eye)) return eye
    const up = radius ? eye.clone().normalize() : new V(0, 1, 0)
    const tangent = new V()
      .crossVectors(up, Math.abs(up.x) < 0.9 ? new V(1, 0, 0) : new V(0, 0, 1))
      .normalize()
    const limit = root.bounds.getSize(new V()).length()
    function along(axis) {
      if (contacts && !outward(axis, contacts)) return
      for (let step = 0.02; step < limit; step *= 1.4) {
        stop.copy(eye).addScaledVector(axis, step)
        if (!passage(eye, stop, contacts)) return
        if (open(stop)) return stop
      }
    }
    const direct = along(normal) ?? along(normal.clone().negate()) ?? (contacts && along(up))
    if (direct) return direct
    for (let i = 0; i < 24; i++) {
      const end = along(tangent.clone().applyAxisAngle(up, (i * Math.PI) / 12))
      if (end) return end
    }
  }

  function retreat({ eye, target }, distance) {
    const normal = new V().subVectors(eye, target)
    const range = Math.min(0.25 * normal.length(), 0.2 * distance, 1)
    normal.normalize()
    const contacts = contactsAt(eye)
    if (!contacts.size) {
      const stop = shaft(eye, normal, range)
      return stop && [stop]
    }
    const away = new V()
    for (const delta of contacts.values()) {
      if (delta.lengthSq() < 1e-18) return
      away.add(delta.normalize())
    }
    // A diagonal may need more travel to clear a corner. In a narrow
    // aisle the opposite face can instead limit how far we can move.
    if (away.lengthSq() && outward(away.normalize(), contacts)) {
      for (const step of [1.5 * margin, 2 * margin, margin, margin / 2]) {
        const p = eye.clone().addScaledVector(away, step)
        if (!passage(eye, p, contacts) || contactsAt(p).size) continue
        if (open(p)) return [p]
        const stop = shaft(p, normal, 0)
        if (stop) return [p, stop]
      }
    }
    // Overlapping margins can leave only a tangent to both surfaces.
    const exit = shaft(eye, normal, 0, contacts)
    return exit && [exit]
  }

  function intersection(body, exit = false) {
    body.inverse ??= body.matrix.clone().invert()
    local.copy(ray).applyMatrix4(body.inverse)
    const inside = body.localBox.containsPoint(local.origin)
    if (inside && !exit && body.id !== 'rack') return 0
    if (!local.intersectBox(body.localBox, point)) return Infinity
    // The open 42U frame surrounds its GPUs. Its rails start 219.5 mm
    // off axis and the roof and base start 936 mm above and below centre.
    if (
      inside &&
      body.id === 'rack' &&
      Math.max(Math.abs(point.x), Math.abs(local.origin.x)) < 0.2195 &&
      Math.max(Math.abs(point.y), Math.abs(local.origin.y)) < 0.936
    )
      return -point.applyMatrix4(body.matrix).distanceTo(ray.origin)
    if (inside && !exit) return 0
    return point.applyMatrix4(body.matrix).distanceTo(ray.origin)
  }
  let near, far
  function trace(node) {
    if (node.floor || !node.bounds.intersectsBox(span) || !ray.intersectsBox(node.bounds)) return
    if (node.items) {
      for (const child of node.items) trace(child)
    } else if (node.parts) {
      for (const part of node.parts) far = Math.min(far, intersection(part))
    } else {
      const t = intersection(node)
      if (t < 0) near = Math.max(near, -t)
      else far = Math.min(far, t)
    }
  }
  function interval(target, direction, distance, device) {
    ray.set(target, direction)
    const start = device ? intersection(device, true) + 1e-6 : 0
    ray.origin.addScaledVector(direction, start)
    near = 0
    far = Infinity
    span.makeEmpty().expandByPoint(ray.origin).expandByPoint(ray.at(distance, point))
    trace(root)
    near += start
    far += start
  }
  function clear(eye, target, device) {
    const direction = new V().subVectors(eye, target)
    const range = direction.length()
    interval(target, direction.normalize(), range, device)
    return range > near && range < far
  }
  function land(target, normal, distance, { device, face, accept } = {}) {
    const up = radius ? target.clone().normalize() : new V(0, 1, 0)
    let best,
      room = 0
    function tryDirection(direction) {
      if (!direction.lengthSq()) return
      direction.normalize()
      if (face && direction.dot(face) < 0.4) return
      if (radius && direction.dot(up) < -1e-6) return
      interval(target, direction, distance, device)
      if (distance <= near || far <= near + 1e-4) return
      const minRange = near + 1e-4
      let range = distance < far ? distance : far - Math.min(0.06 * far, (far - near) / 2)
      const eye = target.clone().addScaledVector(direction, range)
      // Keep the sightline and move in until the landing has an open
      // shaft for a vertical or radial descent.
      while (!open(eye)) {
        range *= 0.8
        if (range <= minRange) return
        eye.copy(target).addScaledVector(direction, range)
      }
      const gap = range - minRange
      if (radius && eye.dot(up) <= radius) return
      if (accept && !accept(eye)) return
      const pose = { eye, target }
      if (range === distance) return pose
      if (gap > room) {
        room = gap
        best = pose
      }
    }
    const out = new V().subVectors(target, center)
    let pose = tryDirection(normal.clone()) ?? tryDirection(out)
    if (pose) return pose
    if (device && radius) {
      // A shallow look along the shelf sees a recessed host between
      // the console lip and the router directly overhead.
      const front = new V(0, 0, 1).transformDirection(device.matrix)
      pose = tryDirection(front.addScaledVector(up, 0.18))
      if (pose) return pose
    }
    const side = new V().crossVectors(normal, up).normalize()
    if (!side.lengthSq()) side.set(1, 0, 0)
    const turns = face ? [30, -30, 45, -45, 15, -15, 60, -60] : [45, -45, 90, -90, 135, -135, 180]
    for (const axis of [up, side]) {
      for (const degrees of turns) {
        pose = tryDirection(normal.clone().applyAxisAngle(axis, (degrees * Math.PI) / 180))
        if (pose) return pose
      }
    }
    return best
  }
  return { land, clear, ceiling, retreat }
}
