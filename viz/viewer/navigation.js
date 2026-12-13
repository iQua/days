import { Box3, MathUtils, Vector3 as V } from 'three'
import { globeApproach, sitePose } from './tour.js'
import { fit, stages, viewOrientation } from './flight.js'
import { sightlines } from './sight.js'
import { dial, rowPitch } from './world.js'
import { focusFor, pointAt } from './fabric.js'

const up = new V(0, 1, 0)
const front = device => new V(0, 0, 1).transformDirection(device.matrix)
const center = box => box.getCenter(new V())

export function hit({ eye, target }) {
  const direction = eye.clone().sub(target)
  return { point: target, distance: direction.length(), direction: direction.normalize() }
}

// Picking and menu navigation share the same mapping. A cable and its
// meter have the same link ID but different geometry and face normals.
export function viewFor(item, plan, views, dict, groups) {
  const { type, index } = item
  if (type === 'node') return views.node(index)
  if (type === 'link' || type === 'row') {
    const link = type === 'link' ? index : groups[index].length === 1 ? groups[index][0] : null
    const edge = plan.edges.find(e => (link == null ? e.peak && e.row === index : e.index === link))
    // Mixed peaks without a reserved strip stay in the inspector.
    if (edge) return views.edge(edge, item.panel)
    return
  }
  const { nodes, links } = focusFor(dict, groups, item)
  return views.selection?.(nodes, links)
}

// Keep each automatic landing open to the sky. A crossing can then climb
// out, clear the roofs between its endpoints and settle into the next aisle.
// Only flight planning visits the boxes, never the animation loop.
function overflight(solids, margin, sight) {
  function clear(eye) {
    for (const { min, max } of solids)
      if (eye.x >= min.x && eye.x <= max.x && eye.z >= min.z && eye.z <= max.z)
        eye.y = Math.max(eye.y, max.y + margin)
    return eye
  }
  function approach(a, b) {
    const path = stages(a, b, sight)
    if (!path) return
    const { start, end, move, progress } = path
    const rotation = viewOrientation(b)
    const from = a.eye.distanceTo(a.target),
      to = b.eye.distanceTo(b.target)
    const sweep = new Box3().setFromPoints([start, end]).expandByScalar(margin)
    let roof = -Infinity
    for (const { min, max } of solids)
      if (sweep.max.x >= min.x && sweep.min.x <= max.x && sweep.max.z >= min.z && sweep.min.z <= max.z)
        roof = Math.max(roof, max.y + margin)
    const lift = Math.max(0, roof - start.y)
    const drop = Math.max(0, roof - end.y)
    const length = Math.max(margin, start.distanceTo(end) + lift + drop)
    // Even a very short lift has to finish before the first lateral
    // sample. Leave a full frame at each roof corner at 60 Hz.
    const settle = 0.02
    const takeoff = lift ? 0.06 + 0.8 * (lift / length) : 0
    const landing = drop ? 0.94 - 0.8 * (drop / length) : 1
    function travel(t) {
      const u = MathUtils.smoothstep(t, takeoff, landing)
      const eye = new V().lerpVectors(start, end, u)
      eye.y +=
        (1 - u) * lift * MathUtils.smoothstep(t, 0, takeoff - settle) +
        u * drop * (1 - MathUtils.smoothstep(t, landing + settle, 1))
      return eye
    }
    return t => {
      const eye = move(t, travel)
      if (!a.orientation) {
        const u = MathUtils.smoothstep(progress(t), takeoff, landing)
        return { eye, target: new V().lerpVectors(a.target, b.target, u) }
      }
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
  const sight = sightlines(plan, fleet, platforms)
  if (plan.sites) return globe(plan, camera, sight)
  const equipment = [...platforms, ...fleet]
  const solids = equipment.map(d => d.bounds)
  const bounds = new Box3()
  for (const body of equipment) if (!body.floor) bounds.union(body.bounds)
  const size = bounds.getSize(new V())
  const { clear, approach } = overflight(
    solids,
    Math.max(0.02, camera.near * 4, size.length() * 0.001),
    sight,
  )

  function overview() {
    const target = center(bounds)
    if (plan.pods.length) {
      // Fit the actual rectangular slab, including the nearer corners.
      const { width, depth } = plan.hall
      target.y -= depth * 0.12
      // Look into the measured face. Increase elevation for rows
      // deeper in the hall so the next tray can't hide the meter.
      const direction = port?.pod.angle ? -1 : 1
      const inset = port ? 0.5 - (direction * port.pod.z) / depth : 0
      const back = new V(-0.27, 0.8 + inset * 1.7, direction).normalize()
      const right = new V().crossVectors(up, back).normalize()
      const vertical = new V().crossVectors(back, right)
      const slope = Math.tan(MathUtils.degToRad(camera.fov / 2)) / camera.zoom
      let distance = 0
      for (const x of [-width / 2, width / 2])
        for (const y of [0, size.y])
          for (const z of [-depth / 2, depth / 2]) {
            const p = new V(x, y, z).sub(target)
            const extent = Math.max(Math.abs(p.dot(right)) / camera.aspect, Math.abs(p.dot(vertical)))
            distance = Math.max(distance, p.dot(back) + extent / slope)
          }
      return { eye: target.clone().addScaledVector(back, distance * 1.15), target }
    }
    let radius = 0
    for (const { min, max } of solids) {
      const extent = axis => Math.max(max[axis] - target[axis], target[axis] - min[axis])
      radius = Math.max(radius, Math.hypot(extent('x'), extent('y'), extent('z')))
    }
    const eye = new V(0.3, 0.32, 1).setLength(fit(camera, radius) * 1.1).add(target)
    return { eye: clear(eye), target }
  }

  function node(i, scale = 1, pan = 0) {
    const device = plan.devices[i]
    const normal = front(device).applyAxisAngle(up, pan)
    return sight.land(center(device.bounds), normal, fit(camera, device.dimensions.length() * 0.6) * scale, {
      device,
      face: front(device),
    })
  }
  function meter(e, scale, pan = 0) {
    const face = front(plan.devices[e.pod.index])
    const normal = face.clone().applyAxisAngle(up, pan).addScaledVector(up, 0.065).normalize()
    // Leave room to withdraw along the same normal before rising.
    const range = fit(camera, (dial.top - dial.bottom) * 0.69) * scale
    return sight.land(new V(...e.port.point), normal, Math.min(range, rowPitch - 2 * dial.face - 1), { face })
  }
  function edge(e, panel) {
    if (panel && e.port) return meter(e, 2.55)
    const box = new Box3().setFromPoints(e.points.map(p => new V(...p)))
    const range = fit(camera, box.getSize(new V()).length() * 0.64)
    const normal = plan.hall ? new V(0, 1, 0.25).normalize() : front(plan.devices[e.source])
    return along(e, point => sight.land(point, normal, range))
  }
  function selection(nodes, links) {
    const box = new Box3()
    for (const i of nodes) box.union(plan.devices[i].bounds)
    if (box.isEmpty()) return
    // Frame the whole route around an exposed point on one of its
    // actual cables. Its bounding-box centre can be empty space.
    const routes = plan.edges.filter(e => links.has(e.index))
    const mid = center(box)
    routes.sort(
      (a, b) =>
        new V(...pointAt(a.points, 0.5)).distanceToSquared(mid) -
        new V(...pointAt(b.points, 0.5)).distanceToSquared(mid),
    )
    const radius = box.getSize(new V()).length() * 0.55
    for (const e of routes) {
      const pose = along(e, point =>
        sight.land(point, new V(0.3, 0.6, 1).normalize(), fit(camera, radius + point.distanceTo(mid))),
      )
      if (pose) return pose
    }
  }
  const port = plan.edges.find(e => e.port?.tx)
  const device = port
    ? plan.devices[port.source]
    : plan.devices.reduce((a, b) => (b.bounds.max.z > a.bounds.max.z ? b : a))
  // A grouped recording can have no individual TX. Descend along an
  // already clear line to an aggregate, without singling out a member.
  const home = overview()
  const midpoint = e => new V(...pointAt(e.points, 0.5))
  const strip =
    !port &&
    plan.edges
      .filter(e => e.peak)
      .sort((a, b) => midpoint(b).y - midpoint(a).y)
      .find(e => sight.clear(home.eye, midpoint(e)))
  function subject(scale, pan) {
    if (port) return meter(port, scale, pan)
    if (!strip) return node(device.hw, scale, pan)
    const point = midpoint(strip)
    const normal = home.eye.clone().sub(point).normalize()
    const radius = point.distanceTo(new V(...strip.points[0]))
    return sight.land(point, normal, fit(camera, radius * 1.3) * scale)
  }
  return { overview, approach, node, edge, selection, port, strip, device, subject }
}

// Prefer the middle of a cable, then move along the same rendered
// polyline if that section passes through a housing or behind the limb.
function along(e, frame) {
  for (const fraction of [0.5, 0.4, 0.6, 0.25, 0.75, 0.15, 0.85, 0.05, 0.95]) {
    const pose = frame(new V(...pointAt(e.points, fraction)))
    if (pose) return pose
  }
  for (const p of e.points) {
    const pose = frame(new V(...p))
    if (pose) return pose
  }
}

function globe(plan, camera, sight) {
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
    const device = plan.devices[i]
    return sitePose(plan.positions[i], device, camera, sight)
  }
  function edge(e, bay) {
    const device = plan.devices[e.source]
    if (bay && e.bay) {
      const range = fit(camera, Math.max(e.pitch, device.dimensions.y * 2) * 0.56)
      return sight.land(e.bay, e.bayNormal, range, { face: e.bayNormal })
    }
    const span = new V(...e.points[0]).distanceTo(new V(...e.points.at(-1)))
    const range = fit(camera, Math.max(device.dimensions.length(), span) * 0.55)
    const a = new V(...plan.positions[e.source])
    const b = new V(...plan.positions[e.target])
    const accept = eye => Math.max(eye.dot(a), eye.dot(b)) > radius * radius
    return along(e, point => sight.land(point, point.clone().normalize(), range, { accept }))
  }
  return { overview, region, sight, approach: globeApproach(plan, sight), node, edge }
}
