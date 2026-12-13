import { Box3, Ray, Vector3 as V } from 'three'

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
    const localBox = new Box3(new V(-0.76, 0.06, 0.49), new V(0.76, 0.334, 0.7205))
    solids.push({ localBox, matrix: site.frame, bounds: localBox.clone().applyMatrix4(site.frame) })
  }
  const root = index(solids)
  const center = plan.devices
    .reduce((sum, d) => sum.add(d.bounds.getCenter(new V())), new V())
    .divideScalar(plan.devices.length)
  const radius = plan.sites ? Math.hypot(...plan.positions[0]) : 0
  const ray = new Ray(),
    local = new Ray()
  const point = new V(),
    span = new Box3()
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
    if (!node.bounds.intersectsBox(span) || !ray.intersectsBox(node.bounds)) return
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
      // The final descent is vertical. Keep the sightline and move in
      // until there is room to descend through a gap in the roofs.
      while (!radius && root.bounds.max.y > eye.y && !clear(eye.clone().setY(root.bounds.max.y + 1), eye)) {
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
  return { land, clear }
}
