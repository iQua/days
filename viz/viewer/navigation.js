import { Box3, MathUtils, Vector3 as V } from 'three'
import { globeApproach, sitePose } from './tour.js'
import { fit, viewOrientation } from './flight.js'
import { dial } from './world.js'
import { pointAt } from './fabric.js'

const up = new V(0, 1, 0)
const front = device => new V(0, 0, 1).transformDirection(device.matrix)
const center = box => box.getCenter(new V())

export function hit({ eye, target }) {
  const direction = eye.clone().sub(target)
  return { point: target, distance: direction.length(), direction: direction.normalize() }
}

// Keep each automatic landing open to the sky. A crossing can then climb
// out, clear the roofs between its endpoints and settle into the next aisle.
// Only flight planning visits the boxes, never the animation loop.
function overflight(solids, margin) {
  function clear(eye) {
    for (const { min, max } of solids)
      if (eye.x >= min.x && eye.x <= max.x && eye.z >= min.z && eye.z <= max.z)
        eye.y = Math.max(eye.y, max.y + margin)
    return eye
  }
  function approach(a, b) {
    const start = a.eye,
      end = b.eye
    const rotation = viewOrientation(b)
    const from = start.distanceTo(a.target),
      to = end.distanceTo(b.target)
    const sweep = new Box3().setFromPoints([start, end])
    let roof = -Infinity
    for (const { min, max } of solids)
      if (sweep.max.x >= min.x && sweep.min.x <= max.x && sweep.max.z >= min.z && sweep.min.z <= max.z)
        roof = Math.max(roof, max.y + margin)
    const lift = Math.max(0, roof - start.y)
    const drop = Math.max(0, roof - end.y)
    const length = Math.max(margin, start.distanceTo(end) + lift + drop)
    const takeoff = lift / length,
      landing = 1 - drop / length
    return t => {
      const u = MathUtils.smoothstep(t, takeoff, landing)
      const eye = new V().lerpVectors(start, end, u)
      eye.y +=
        (1 - u) * lift * MathUtils.smoothstep(t, 0, takeoff) +
        u * drop * (1 - MathUtils.smoothstep(t, landing, 1))
      if (!a.orientation) return { eye, target: new V().lerpVectors(a.target, b.target, u) }
      // Opposite port normals cancel at mid-flight. Turn the whole camera
      // frame, retaining the interpolated orbit range for manual takeover.
      const orientation = a.orientation.clone().slerp(rotation, t)
      const range = MathUtils.lerp(from, to, t)
      const target = new V(0, 0, -range).applyQuaternion(orientation).add(eye)
      return { eye, target, orientation }
    }
  }
  return { clear, approach }
}

export function navigation(plan, fleet, platforms, camera) {
  if (!fleet.length) return { overview: () => ({ eye: new V(0, 0, 1), target: new V() }) }
  if (plan.sites) return globe(plan, camera)
  const solids = platforms.concat(fleet.map(d => d.bounds))
  const bounds = new Box3()
  for (const box of solids) bounds.union(box)
  const size = bounds.getSize(new V())
  const { clear, approach } = overflight(solids, Math.max(camera.near * 4, size.length() * 0.001))

  function overview() {
    const target = center(bounds)
    if (plan.pods.length) {
      // Compose the stepped decks from their actual outer span. The lower
      // aim leaves foreground space for the nearest pod and its aisles.
      const span = Math.max(size.x, size.z) / 2
      const eye = new V(0.336, 0.824, 1).setLength(
        fit(camera, span) * 0.905 * MathUtils.clamp(1.47 / camera.aspect, 1, 1.47),
      )
      // Enter in the selected gateway's frame even if the first measured
      // link belongs to a rotated pod on the far side of the ring.
      if (port) eye.applyAxisAngle(up, port.pod.angle)
      target.y = -0.152 * span
      return { eye: clear(eye), target }
    }
    let radius = 0
    for (const { min, max } of solids) {
      const extent = axis => Math.max(max[axis] - target[axis], target[axis] - min[axis])
      radius = Math.max(radius, Math.hypot(extent('x'), extent('y'), extent('z')))
    }
    const eye = new V(0.3, 0.32, 1).setLength(fit(camera, radius) * 1.1).add(target)
    return { eye: clear(eye), target }
  }

  function frame(target, normal, radius, scale = 1, tilt = 0.32) {
    const offset = normal
      .clone()
      .addScaledVector(up, tilt)
      .setLength(fit(camera, radius) * scale)
    return { eye: clear(offset.add(target)), target }
  }
  function node(i, scale, pan = 0) {
    const device = plan.devices[i]
    return frame(
      center(device.bounds),
      front(device).applyAxisAngle(up, pan),
      device.dimensions.length() * 0.6,
      scale,
    )
  }
  function meter(e, scale, pan = 0) {
    const normal = front(plan.devices[e.pod.index]).applyAxisAngle(up, pan)
    return frame(new V(...e.port.point), normal, (dial.top - dial.bottom) * 0.69, scale, 0.065)
  }
  function edge(e) {
    if (e.port) return meter(e, 1.32)
    const target = new V(...pointAt(e.points, 0.5))
    const box = new Box3().setFromPoints(e.points.map(p => new V(...p)))
    const normal = e.peak ? new V(0, 1, 0.25) : front(plan.devices[e.source])
    return frame(target, normal, box.getSize(new V()).length() * 0.64)
  }
  function selection(nodes) {
    const box = new Box3()
    for (const i of nodes) box.union(plan.devices[i].bounds)
    if (!box.isEmpty()) return frame(center(box), new V(0.3, 0, 1), box.getSize(new V()).length() * 0.55)
  }
  const port = plan.edges.find(e => e.port?.tx)
  const device = port
    ? plan.devices[port.source]
    : plan.devices.reduce((a, b) => (b.bounds.max.z > a.bounds.max.z ? b : a))
  const subject = (scale, pan) => (port ? meter(port, scale, pan) : node(device.hw, scale, pan))
  return { overview, approach, node, edge, selection, port, device, subject }
}

function globe(plan, camera) {
  const axis = plan.positions.reduce((v, p) => v.add(new V(...p)), new V())
  if (!axis.lengthSq()) axis.z = 1
  axis.normalize()
  const radius = Math.hypot(...plan.positions[0])
  function overview() {
    return { eye: axis.clone().multiplyScalar(fit(camera, radius) * 1.18), target: new V() }
  }
  function region() {
    return {
      eye: axis.clone().multiplyScalar(radius + fit(camera, radius * 0.27)),
      target: axis.clone().multiplyScalar(radius),
    }
  }
  function node(i) {
    return sitePose(plan.positions[i], plan.devices[i], camera)
  }
  function edge(e, bay) {
    const device = plan.devices[e.source]
    if (bay && e.bay) {
      const { eye, target } = node(e.source)
      const range = fit(camera, Math.max(e.pitch, device.dimensions.y * 2) * 0.56)
      return { eye: eye.sub(target).setLength(range).add(e.bay), target: e.bay }
    }
    const target = new V(...pointAt(e.points, 0.5))
    const span = new V(...e.points[0]).distanceTo(new V(...e.points.at(-1)))
    const range = fit(camera, Math.max(device.dimensions.length(), span) * 0.55)
    return { eye: target.clone().setLength(target.length() + range), target }
  }
  return { overview, region, approach: globeApproach(plan), node, edge }
}
