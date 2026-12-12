import { MathUtils, Quaternion, Vector3 as V } from 'three'
import { viewOrientation } from './flight.js'
import { arc } from './layout.js'
import { accessRadii } from './world.js'

const vector = xyz => new V().fromArray(xyz)
const ease = t => MathUtils.smoothstep(t, 0, 1)
const bearing = p => Math.atan2(p.x, p.z)
const wrap = a => Math.atan2(Math.sin(a), Math.cos(a))

function view(site, height, south, east, pan = 0) {
  const up = site.clone().normalize()
  const heading = bearing(site)
  const right = new V(Math.cos(heading), 0, -Math.sin(heading))
  const north = new V().crossVectors(up, right)
  const target = site.clone().addScaledVector(up, 0.28)
  const offset = up.multiplyScalar(height).addScaledVector(north, -south).addScaledVector(right, east)
  if (pan) offset.applyAxisAngle(new V(0, 1, 0), pan)
  return { eye: offset.add(target), target }
}

export function sitePose(xyz) {
  return view(vector(xyz), 1.03, 2.18, 0.5)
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

// Sample the renderer's exact great-circle path, including its choice of
// plane at antipodes.
function path(a, b, port = false) {
  const points = arc(a.toArray(), b.toArray(), false, { port })[0].map(vector)
  return t => {
    const at = (points.length - 1) * t
    const i = Math.min(points.length - 2, Math.floor(at))
    return new V().lerpVectors(points[i], points[i + 1], at - i)
  }
}

function crossing(a, b, follow, fromRouter, cable) {
  const local = follow && a.distanceToSquared(b) < 1e-12
  const sample = local ? () => a.clone() : path(a, b, follow)
  const points = cable?.map(vector)
  let total = 0
  const distances = points?.map((p, i) => (total += i ? p.distanceTo(points[i - 1]) : 0))
  function track(t) {
    // Follow the rendered polyline by distance, including both socket
    // leads. Ease into the site centre at a handoff between two ports.
    const at = t * total
    let i = 1
    while (i < points.length - 1 && distances[i] < at) i++
    const f = (at - distances[i - 1]) / (distances[i] - distances[i - 1] || 1)
    const aim = new V().lerpVectors(points[i - 1], points[i], f)
    return aim.setLength(aim.length() - 0.28)
  }
  const [start, end] = accessRadii(fromRouter)
  const yaw = wrap(bearing(b) - bearing(a))
  const rise = Math.min(47, a.distanceTo(b) * 0.24)
  return t => {
    const p = sample(t)
    if (!follow) p.setLength(100)
    else {
      // view() offsets the aim by .28. Ease to a common site frame at
      // each junction while tracking the directed fibre between sites.
      const radius = local ? MathUtils.lerp(start, end, t) : p.length()
      const blend = ease(10 * Math.min(t, 1 - t))
      if (points) p.setLength(100).lerp(track(t), blend)
      else p.setLength(100 + (radius - 100.28) * blend)
    }
    // Longitude becomes singular at the poles. Ease into a continuously
    // interpolated heading there, retaining local north on the rest of Earth.
    const polar = MathUtils.smoothstep(Math.abs(p.y) / p.length(), 0.86, 0.998)
    const pan = polar * wrap(bearing(a) + yaw * t - bearing(p))
    const h = (follow ? 9 : 16) + rise * Math.sin(Math.PI * t) ** 2
    return view(p, h, h * 0.52, h * 0.16, pan)
  }
}

export function approach(a, b) {
  const from = a.eye.clone().setLength(100)
  const to = b.eye.clone().setLength(100)
  if (!from.lengthSq()) from.copy(to)
  const sample = path(from, to)
  const start = Math.max(0.001, a.eye.length() - 100)
  const end = b.eye.length() - 100
  // Pull back over a long crossing before descending to socket altitude.
  const rise = Math.min(47, from.distanceTo(to) * 0.24)
  // Carry the gaze around the same great circle. A straight interpolation
  // of targets under the surface whips the view around just before landing.
  const axis = from.clone().cross(sample(0.5)).normalize()
  const angle = from.angleTo(to)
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
    const eye = sample(t)
    const lift = rise * Math.sin(Math.PI * t) ** 2
    eye.setLength(100 + start * (end / start) ** t + lift)
    const orientation = carry(t).multiply(new Quaternion().slerp(twist, t))
    const aim = new V(0, 0, -1).applyQuaternion(orientation)
    return { eye, target: eye.clone().addScaledVector(aim, range * zoom ** t + lift), orientation }
  }
}

export class Tour {
  running = false
  paused = false
  legs = []
  index = 0
  duration = 0

  constructor(flight, dict, positions, edges = []) {
    this.edges = edges
    this.flight = flight
    this.dict = dict
    this.positions = positions.map(vector)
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
      return { from, to, seconds: i ? 4.1 + Math.min(4, length / 36) : 0 }
    })
    this.begin(legs, { eye: center.multiplyScalar(314), target: new V() }, 8.6, 8.4)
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
    this.legs = legs
    this.index = 0
    this.duration = 0
    if (!this.count) return
    this.duration = intro + outro + legs.reduce((s, leg) => s + leg.seconds, 0)
    this.intro = intro
    this.outro = outro
    this.time = 0
    this.running = true
    const { from, to, link } = legs[0]
    this.frame = crossing(
      this.positions[from],
      this.positions[to],
      link != null,
      this.dict.hardware?.[from]?.kind,
      link == null ? null : this.edges.find(e => e.index === link)?.points,
    )
    this.entry = approach(initial, this.frame(0))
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
      const site = this.positions[leg.to]
      this.frame ??= crossing(
        this.positions[leg.from],
        site,
        leg.link != null,
        this.dict.hardware?.[leg.from]?.kind,
        leg.link == null ? null : this.edges.find(e => e.index === leg.link)?.points,
      )
      const t = this.time - intro
      let pose
      if (t < 0) pose = this.entry(ease(this.time / intro))
      else if (t < leg.seconds) pose = this.frame(ease(t / leg.seconds))
      else if (this.outro) {
        // Descend logarithmically, tilting up toward the front panel.
        const q = ease((t - leg.seconds) / 7)
        const near = sitePose(site.toArray())
        const far = this.frame(1)
        const a = far.eye.sub(far.target),
          b = near.eye.sub(near.target)
        const distance = a.length() * (b.length() / a.length()) ** q
        const eye = a.normalize().lerp(b.normalize(), q).setLength(distance).add(near.target)
        pose = { eye, target: near.target }
      } else pose = this.frame(1)
      this.flight.pose(pose.eye, pose.target, pose.orientation)
      if (this.time >= this.span - 1e-9) this.stop()
      return
    }
  }
}
