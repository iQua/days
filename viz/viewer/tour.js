import { MathUtils, Quaternion, Ray, Sphere, Vector3 as V } from 'three'
import { sightlines } from './sight.js'
import { fit, viewOrientation } from './flight.js'

const vector = xyz => new V().fromArray(xyz)
const ease = t => MathUtils.smoothstep(t, 0, 1)
const bearing = p => Math.atan2(p.x, p.z)
const wrap = a => Math.atan2(Math.sin(a), Math.cos(a))

export function sitePose(xyz, device, camera, sight) {
  // Fit the sphere enclosing the oriented hardware, not its world-axis
  // extents, which would make identical routers change scale by longitude.
  const target = device.bounds.getCenter(new V())
  const range = fit(camera, 0.54 * device.dimensions.length())
  const front = new V(0, 0, 1).transformDirection(device.matrix)
  const right = new V(1, 0, 0).transformDirection(device.matrix)
  const base = vector(xyz)
  // The lower shelf projects behind the router. Approach its exposed side.
  const inset = new V().setFromMatrixPosition(device.matrix).sub(base).dot(front)
  if (inset < -1e-8 * device.dimensions.z) front.negate()
  const up = base.normalize()
  const offset = front.addScaledVector(up, 0.47).addScaledVector(right, 0.23).setLength(range)
  if (sight) return sight.land(target, offset.normalize(), range, { device })
  return { eye: target.clone().add(offset), target }
}

// Choose the router when the site includes both a host and a switch.
// Start at the network's rim, visit nearest neighbors, then uncross detours.
function itinerary(dict, positions) {
  const sites = new Map()
  dict.placement.nodes.forEach(({ lat, lon }, i) => {
    const key = [lat, Math.abs(lat) === 90 ? 0 : lon === 180 ? -180 : lon].join()
    if (!sites.has(key) || dict.hardware[i].kind) sites.set(key, i)
  })
  const order = [...sites.values()]
  const center = new V()
  for (const i of order) center.add(positions[i])
  if (center.lengthSq() < 1e-10) center.set(0, 0, 1)
  center.normalize()
  const opposite = center.clone().negate()
  const point = i => positions[order[i]]
  for (let i = 0; i < order.length; i++) {
    const last = i ? point(i - 1) : opposite
    let best = i
    for (let j = i + 1; j < order.length; j++) {
      if (last.dot(point(j)) > last.dot(point(best))) best = j
    }
    ;[order[i], order[best]] = [order[best], order[i]]
  }
  const gap = (i, j) => (j < order.length ? point(i).distanceTo(point(j)) : 0)
  for (let i = 1; i < order.length; i++) {
    for (let j = i + 1; j < order.length; j++) {
      if (gap(i - 1, j) + gap(i, j + 1) < gap(i - 1, i) + gap(j, j + 1))
        order.splice(i, j - i + 1, ...order.slice(i, j + 1).reverse())
    }
  }
  return { center, order }
}

// Use the same deterministic plane as layout.arc at antipodes.
function orbit(a, b) {
  const from = a.clone().normalize()
  const to = b.clone().normalize()
  const axis = new V().crossVectors(from, to)
  const angle = Math.atan2(axis.length(), from.dot(to))
  if (axis.lengthSq() < 1e-20) {
    const along = Math.abs(from.x) < Math.abs(from.z) ? new V(1, 0, 0) : new V(0, 0, 1)
    axis.crossVectors(from, along)
  }
  return { axis: axis.normalize(), angle }
}

function crossing(a, b, cable, radius, startHeight, endHeight, sight, source, destination, fallback) {
  const { axis, angle } = orbit(a, b)
  // Sample by length, including both socket leads, independently of the
  // spacing of subdivisions in the rendered cable.
  const points = cable?.map(vector)
  let total = 0
  const distances = points?.map((p, i) => (total += i ? p.distanceTo(points[i - 1]) : 0))
  function track(t) {
    const at = t * total
    let i = 1
    while (i < points.length - 1 && distances[i] < at) i++
    const f = (at - distances[i - 1]) / (distances[i] - distances[i - 1] || 1)
    return new V().lerpVectors(points[i - 1], points[i], f)
  }
  const yaw = wrap(bearing(b) - bearing(a))
  const rise = Math.min(0.47 * radius, a.distanceTo(b) * 0.24)
  function pose(t) {
    let target, focus
    if (points) {
      focus = track(t)
      // Ease between socket and chassis at each handoff. Keep the actual
      // point on the cable as the independent visibility target.
      const delta = t < 0.5 ? a.clone().sub(points[0]) : b.clone().sub(points.at(-1))
      target = focus.clone().addScaledVector(delta, 1 - ease(10 * Math.min(t, 1 - t)))
    } else {
      target = a
        .clone()
        .applyAxisAngle(axis, angle * t)
        .setLength(MathUtils.lerp(a.length(), b.length(), t))
      focus = target.clone().setLength(radius)
    }
    // Ease into a continuous heading near the poles.
    const up = target.clone().normalize()
    const heading = bearing(target)
    const east = new V(Math.cos(heading), 0, -Math.sin(heading))
    const south = new V().crossVectors(east, up)
    const polar = MathUtils.smoothstep(Math.abs(up.y), 0.86, 0.998)
    const pan = polar * wrap(bearing(a) + yaw * t - heading)
    const h = MathUtils.lerp(startHeight, endHeight, t) + rise * Math.sin(Math.PI * t) ** 2
    const offset = up
      .multiplyScalar(h)
      .addScaledVector(south, h * 0.52)
      .addScaledVector(east, h * 0.16)
    if (pan) offset.applyAxisAngle(new V(0, 1, 0), pan)
    return { eye: offset.add(target), target, focus }
  }

  function visibleCable(eye, t) {
    const step = Math.min(1 / 64, 0.1 / total)
    for (let i = 0; i <= 64; i++) {
      for (const at of [t - i * step, t + i * step]) {
        if (at < 0 || at > 1) continue
        const p = track(at)
        if (sight.clear(eye, p)) return p
      }
    }
  }

  // Choose both stops before interpolating. A route can arrive at a
  // lower shelf directly under another device, even at the same site.
  function correction(t, device) {
    const { eye, target } = pose(t)
    const range = eye.distanceTo(target)
    const axis = eye.clone().sub(target).normalize()
    const accept = points ? candidate => visibleCable(candidate, t) : undefined
    let stop = sight.land(target, axis, range, { device, accept })
    if (!stop && points) stop = sight.land(target, axis, range, { device })
    stop ??= fallback(device.hw)
    return stop?.eye.sub(eye)
  }
  const start = correction(0, source)
  const end = correction(1, destination)
  if (!start || !end) return
  return t => {
    const frame = pose(t)
    frame.eye.addScaledVector(start, 1 - ease(t * 2)).addScaledVector(end, ease(2 * t - 1))
    if (points && !sight.clear(frame.eye, frame.focus)) {
      // A connector can be recessed into its housing. Track the nearest
      // visible part of the same cable on the way into or out of the port.
      frame.focus = visibleCable(frame.eye, t) ?? frame.focus
    }
    return frame
  }
}

export function globeApproach(plan) {
  const radius = Math.hypot(...plan.positions[0])
  return (a, b) => approach(a, b, radius)
}

function approach(a, b, radius) {
  const from = a.eye.clone().setLength(radius)
  const to = b.eye.clone().setLength(radius)
  if (!from.lengthSq()) from.copy(to)
  const start = Math.max(1e-5 * radius, a.eye.length() - radius)
  const end = b.eye.length() - radius
  // Pull back over a long crossing before descending to socket altitude.
  const rise = Math.min(0.47 * radius, from.distanceTo(to) * 0.24)
  // Carry the gaze around the same great circle. A straight interpolation
  // of targets under the surface whips the view around just before landing.
  const { axis, angle } = orbit(from, to)
  const look = a.target.clone().sub(a.eye)
  const finish = b.target.clone().sub(b.eye).applyAxisAngle(axis, -angle)
  const range = look.length()
  const zoom = finish.length() / range
  const tilt = new Quaternion().setFromUnitVectors(look.normalize(), finish.normalize())
  // Carry the whole frame through vertical, where yaw is undefined. The
  // remaining rotation at arrival is a twist about the camera's own gaze.
  const initial = a.orientation ?? viewOrientation(a)
  const carry = t =>
    new Quaternion()
      .setFromAxisAngle(axis, angle * t)
      .multiply(new Quaternion().slerp(tilt, t))
      .multiply(initial)
  const twist = carry(1).invert().multiply(viewOrientation(b))
  return t => {
    const eye = from.clone().applyAxisAngle(axis, angle * t)
    const lift = rise * Math.sin(Math.PI * t) ** 2
    eye.setLength(radius + start * (end / start) ** t + lift)
    const orientation = carry(t).multiply(new Quaternion().slerp(twist, t))
    const aim = new V(0, 0, -1).applyQuaternion(orientation)
    return { eye, target: eye.clone().addScaledVector(aim, range * zoom ** t + lift), orientation }
  }
}

// At the start of a route a shallow sightline from a router can point
// into space as the eye climbs. Carry the ground track independently
// through the same great-circle rotation, and keep it under the reticle.
function entry(a, b, globe) {
  const sample = approach(a, b, globe.radius)
  const { axis, angle } = orbit(a.eye, b.eye)
  const sight = new Ray(a.eye, a.target.clone().sub(a.eye).normalize())
  const start = sight.intersectSphere(globe, new V()) ?? a.eye.clone().setLength(globe.radius)
  const end = b.target.clone().applyAxisAngle(axis, -angle)
  return t => {
    const { eye, target, orientation } = sample(t)
    const aim = start
      .clone()
      .lerp(end, t)
      .applyAxisAngle(axis, angle * t)
    const turn = new Quaternion().setFromUnitVectors(
      target.sub(eye).normalize(),
      aim.clone().sub(eye).normalize(),
    )
    return {
      eye,
      target: aim,
      orientation: orientation.premultiply(turn),
      focus: aim.clone().setLength(globe.radius),
    }
  }
}

export class Tour {
  running = false
  paused = false
  legs = []
  index = 0
  duration = 0

  constructor(flight, dict, plan, sight = sightlines(plan, plan.devices)) {
    this.sight = sight
    this.plan = plan
    this.flight = flight
    this.dict = dict
    this.positions = plan.positions.map(vector)
    this.globe = new Sphere(new V(), this.positions[0].length())
    this.centers = plan.devices.map(device => device.bounds.getCenter(new V()))
  }

  crossing({ from, to, link }) {
    const { devices, edges } = this.plan
    const cable = link == null ? null : edges.find(e => e.index === link).points
    const radius = this.globe.radius
    const height = i =>
      Math.max(radius * (cable ? 0.09 : 0.16), fit(this.flight.camera, devices[i].dimensions.length()))
    const fallback = i => sitePose(this.plan.positions[i], devices[i], this.flight.camera, this.sight)
    return crossing(
      this.centers[from],
      this.centers[to],
      cable,
      radius,
      height(from),
      height(to),
      this.sight,
      devices[from],
      devices[to],
      fallback,
    )
  }

  get current() {
    return this.legs[this.index]?.to
  }
  get link() {
    return this.legs[this.index]?.link
  }
  get count() {
    return this.legs.length
  }
  get step() {
    return this.count ? this.index + 1 : 0
  }

  start() {
    const { center, order } = itinerary(this.dict, this.positions)
    const legs = order.map((to, i) => {
      const from = order[i - 1] ?? to
      const length = this.positions[from].distanceTo(this.positions[to])
      return { from, to, seconds: i ? 4.1 + Math.min(4, length / (0.36 * this.globe.radius)) : 0 }
    })
    const home = this.flight.origin?.[0] ?? this.flight.eye
    const distance = Math.max(home.length(), fit(this.flight.camera, this.globe.radius))
    this.begin(legs, { eye: center.multiplyScalar(distance), target: new V() }, 8.6, 8.4)
  }

  follow(indices) {
    const legs = indices.map(link => {
      const { sender, to } = this.dict.links[link]
      const from = this.dict.lps[sender].hw
      const angle = this.positions[from].angleTo(this.positions[to])
      return { link, from, to, seconds: angle < 0.0001 ? 2.2 : 3.6 + 4.6 * angle }
    })
    const { eye, target, camera } = this.flight
    const initial = { eye: eye.clone(), target: target.clone(), orientation: camera?.quaternion.clone() }
    this.begin(legs, initial, 4, 0)
  }

  begin(legs, initial, intro, outro) {
    this.stop()
    this.near = null
    this.legs = legs
    this.index = 0
    this.duration = 0
    if (!this.count) return
    this.duration = intro + outro + legs.reduce((s, leg) => s + leg.seconds, 0)
    this.intro = intro
    this.outro = outro
    this.time = 0
    this.running = true
    this.frame = this.crossing(legs[0])
    if (!this.frame) return this.stop()
    this.entry = entry(initial, this.frame(0), this.globe)
    this.departure = this.centers.findIndex(p => p.distanceTo(initial.target) < 1e-5)
    this.update(0)
  }

  stop() {
    this.running = this.paused = false
  }

  skip() {
    if (!this.running) return
    const paused = this.paused
    this.paused = false
    this.update(this.span - this.time)
    this.paused = paused && this.running
  }

  trackGround(pose, at, sample, from, to) {
    const { eye, focus } = pose
    // At a station the destination is its chassis, not the ground below
    // the platform. Keep the departure in view until the flight moves on.
    for (const i of at < 0.5 ? [from, to] : [to, from]) {
      const device = this.plan.devices[i]
      if (!device || focus.distanceTo(this.centers[i]) > device.dimensions.length()) continue
      if (!this.sight.clear(eye, this.centers[i], device)) continue
      pose.focus = this.centers[i]
      this.focusDevice = i
      return
    }
    if (this.sight.clear(eye, focus)) return
    // During transit another station can cross the ground track. Frame
    // the closest exposed part of that same track, in either direction.
    for (let delta = 0.001; delta < 1; delta *= 1.5) {
      for (const t of [at + delta, at - delta]) {
        if (t < 0 || t > 1) continue
        const p = sample(t).focus
        if (this.sight.clear(eye, p)) {
          pose.focus = p
          return
        }
      }
    }
  }

  update(dt) {
    if (!this.running || this.paused) return
    this.time += dt
    while (this.running) {
      const leg = this.legs[this.index]
      const last = this.step === this.count
      const intro = this.index ? 0 : this.intro
      this.span = intro + leg.seconds + (last ? this.outro : 0)
      if (this.time >= this.span - 1e-9 && !last) {
        this.time = Math.max(0, this.time - this.span)
        this.index++
        this.frame = null
        continue
      }
      this.frame ??= this.crossing(leg)
      if (!this.frame) return this.stop()
      const t = this.time - intro
      let pose
      if (t < 0) pose = this.entry(ease(this.time / intro))
      else if (t < leg.seconds) pose = this.frame(ease(t / leg.seconds))
      else if (this.outro) {
        // Descend logarithmically, tilting up toward the front panel.
        const q = ease((t - leg.seconds) / 7)
        const near = (this.near ??= sitePose(
          this.plan.positions[leg.to],
          this.plan.devices[leg.to],
          this.flight.camera,
          this.sight,
        ))
        if (!near) return this.stop()
        const far = this.frame(1)
        const a = far.eye.sub(far.target),
          b = near.eye.clone().sub(near.target)
        const distance = a.length() * (b.length() / a.length()) ** q
        const eye = a.normalize().lerp(b.normalize(), q).setLength(distance).add(near.target)
        pose = { eye, target: near.target, focus: this.centers[leg.to] }
      } else pose = this.frame(1)
      this.focusDevice = undefined
      if (t < 0 || leg.link == null) {
        const at = t < 0 ? ease(this.time / intro) : leg.seconds ? ease(t / leg.seconds) : 1
        const sample = t < 0 ? this.entry : this.frame
        const from = t < 0 ? this.departure : leg.from
        const to = t < 0 ? leg.from : leg.to
        this.trackGround(pose, at, sample, from, to)
      }
      this.focus = pose.focus
      this.flight.pose(pose.eye, pose.target, pose.orientation)
      if (this.time >= this.span - 1e-9) this.stop()
      return
    }
  }
}
