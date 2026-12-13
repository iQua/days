import { Euler, MathUtils, Quaternion, Vector3 as V } from 'three'

const keys = new Set([
  'KeyW',
  'KeyA',
  'KeyS',
  'KeyD',
  'KeyQ',
  'KeyE',
  'ArrowUp',
  'ArrowLeft',
  'ArrowDown',
  'ArrowRight',
  'ShiftLeft',
  'ShiftRight',
])
const interactive = 'input,select,textarea,button,a,dialog,table,[contenteditable],[role=dialog]'
const yaw = v => Math.atan2(v.x, v.z)
const pitch = v => Math.atan2(v.y, Math.hypot(v.x, v.z))
const direction = (y, p) => new V().setFromSphericalCoords(1, Math.PI / 2 - p, y)

// Distance from the centre of a bounding sphere to fit the narrower
// dimension of the viewport, including the portion nearest the eye.
export function fit(camera, radius) {
  const slope = (Math.tan(MathUtils.degToRad(camera.fov / 2)) * Math.min(1, camera.aspect)) / camera.zoom
  return radius * Math.hypot(1, 1 / slope)
}

export function viewOrientation({ eye, target }, roll = 0) {
  const axis = eye.clone().sub(target)
  return new Quaternion().setFromEuler(new Euler(-pitch(axis), yaw(axis), roll, 'YXZ'))
}

// Keep the first and last movement on the viewing normals. Callers plan
// the middle leg between these two open shafts, in sky or globe space.
export function stages(a, b, sight) {
  const span = a.eye.distanceTo(b.eye)
  const departure = sight ? sight.retreat(a, span) : [a.eye]
  const arrival = sight ? sight.retreat(b, span) : [b.eye]
  if (!departure || !arrival) return
  const start = departure.at(-1)
  const end = arrival.at(-1)
  const leave = start === a.eye ? 0 : 0.035 * departure.length
  const arrive = end === b.eye ? 1 : 1 - 0.035 * arrival.length
  function withdraw(eye, stops, t) {
    const u = t * stops.length
    const i = Math.min(Math.floor(u), stops.length - 1)
    // Settle at the bend for a sample so the segment between rendered
    // positions cannot cut diagonally across an overhanging chassis.
    return new V().lerpVectors(i ? stops[i - 1] : eye, stops[i], MathUtils.smoothstep(u - i, 0, 0.65))
  }
  function progress(t) {
    return MathUtils.clamp((t - leave) / (arrive - leave), 0, 1)
  }
  function move(t, travel) {
    if (t < leave) return withdraw(a.eye, departure, t / leave)
    if (t > arrive) return withdraw(b.eye, arrival, (1 - t) / (1 - arrive))
    return travel(progress(t))
  }
  return { start, end, move, progress }
}

function valid(eye, target) {
  const r2 = eye.distanceToSquared(target)
  return r2 > 0 && Number.isFinite(r2)
}

// All positions in this controller are world-space doubles. The actual
// perspective camera only rotates, always looking down its local -Z axis.
export class Flight {
  mode = 'Orbit'
  eye = new V(0, 0, 1)
  target = new V()
  velocity = new V()
  pressed = new Set()
  fingers = new Map()
  zoom = 0
  bookmarkAge = Infinity

  constructor(camera, canvas, { pick, change }) {
    this.camera = camera
    this.canvas = canvas
    this.pick = pick
    this.change = change
    this.doc = canvas.ownerDocument
    this.win = this.doc.defaultView
    camera.position.set(0, 0, 0)
    this.listeners = new AbortController()
    const on = (node, name, fn) =>
      node.addEventListener(name, fn, { signal: this.listeners.signal, passive: false })
    this.touchAction = canvas.style.touchAction
    canvas.style.touchAction = 'none'
    on(canvas, 'contextmenu', e => e.preventDefault())
    on(canvas, 'pointerdown', e => this.down(e))
    on(canvas, 'pointermove', e => this.move(e))
    on(canvas, 'pointerup', e => this.up(e))
    on(canvas, 'lostpointercapture', e => this.fingers.delete(e.pointerId))
    on(canvas, 'pointercancel', e => this.fingers.delete(e.pointerId))
    on(canvas, 'wheel', e => {
      if (this.blocked) return
      e.preventDefault()
      const pixels =
        e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? this.canvas.getBoundingClientRect().height : 1
      const delta = MathUtils.clamp(e.deltaY * pixels * (e.ctrlKey ? 0.012 : 0.002), -0.7, 0.7)
      if (delta) this.dolly(e.clientX, e.clientY, delta)
    })
    on(this.win, 'keydown', e => {
      if (
        this.mode !== 'Fly' ||
        !keys.has(e.code) ||
        e.defaultPrevented ||
        e.altKey ||
        e.metaKey ||
        e.ctrlKey
      )
        return
      if (this.blocked || e.target.closest?.(interactive) || this.doc.activeElement?.closest?.(interactive))
        return
      e.preventDefault()
      this.pressed.add(e.code)
      this.path = null
    })
    on(this.win, 'keyup', e => this.pressed.delete(e.code))
    on(this.win, 'blur', () => this.stop())
  }

  get blocked() {
    return this.doc.body.dataset.blocked === 'true'
  }

  get distance() {
    return this.eye.distanceTo(this.target)
  }

  dispose() {
    this.listeners.abort()
    this.canvas.style.touchAction = this.touchAction
    this.stop()
  }

  stop() {
    this.pressed.clear()
    this.fingers.clear()
    this.velocity.set(0, 0, 0)
    this.path = null
    this.zoom = 0
  }

  toggle() {
    this.stop()
    this.mode = this.mode === 'Orbit' ? 'Fly' : 'Orbit'
    this.dirty = true
  }

  home(eye, target, approach) {
    if (!valid(eye, target)) return
    const first = !this.origin
    this.approach = approach
    this.origin = [eye.clone(), target.clone()]
    this.pose(eye, target)
    if (!first) return
    const params = new URLSearchParams(this.win.location.hash.slice(1))
    const parts = params.get('camera')?.split(',')
    if (parts?.length !== 6 || !parts.every(s => s.trim() && Number.isFinite(+s))) return
    const coords = parts.map(Number)
    const a = new V().fromArray(coords),
      b = new V().fromArray(coords, 3)
    if (!valid(a, b)) return
    if (params.get('mode') === 'Fly') this.mode = 'Fly'
    const roll = Number(params.get('roll'))
    const orientation =
      roll && Number.isFinite(roll) ? viewOrientation({ eye: a, target: b }, roll) : undefined
    this.pose(a, b, orientation)
  }

  remember() {
    const params = new URLSearchParams(this.win.location.hash.slice(1))
    params.set('camera', [...this.eye.toArray(), ...this.target.toArray()].join(','))
    params.set('mode', this.mode)
    // Eye and aim alone lose the roll of a flight interrupted near vertical.
    if (this.carried) {
      const { z, w } = viewOrientation(this).invert().multiply(this.camera.quaternion)
      params.set('roll', 2 * Math.atan2(z, w))
    } else params.delete('roll')
    this.win.history.replaceState(this.win.history.state, '', '#' + params)
    this.bookmarkAge = 0
    this.dirty = false
  }

  pose(eye, target, orientation) {
    if (!valid(eye, target)) return
    this.stop()
    this.eye.copy(eye)
    this.target.copy(target)
    this.orient(orientation)
  }

  orient(orientation) {
    this.carried = !!orientation
    this.camera.quaternion.copy(orientation ?? viewOrientation(this))
    this.camera.updateMatrixWorld()
    this.dirty = true
  }

  reset() {
    if (this.origin) this.travel(...this.origin, 1.5)
  }

  flyTo(point, distance, duration = 1.5, axis = this.eye.clone().sub(this.target)) {
    if (!(distance > 0)) return
    const eye = point.clone().addScaledVector(axis.clone().normalize(), distance)
    this.travel(eye, point.clone(), duration, distance)
  }

  travel(eye, target, duration, end = eye.distanceTo(target)) {
    if (!valid(eye, target)) return
    this.stop()
    if (duration <= 0) return this.pose(eye, target)
    const sample = this.approach
      ? this.approach(
          { eye: this.eye.clone(), target: this.target.clone(), orientation: this.camera.quaternion.clone() },
          { eye, target },
        )
      : this.geodesic(eye, target, end)
    if (!sample) return
    let elapsed = 0
    this.path = dt => {
      elapsed += dt
      if (elapsed >= duration - 1e-9) return this.pose(eye, target)
      const next = sample(MathUtils.smoothstep(elapsed / duration, 0, 1))
      if (!valid(next.eye, next.target)) return
      this.target.copy(next.target)
      this.eye.copy(next.eye)
      this.orient(next.orientation)
    }
  }

  geodesic(eye, target, end) {
    const from = this.target.clone()
    const a = this.eye.clone().sub(from),
      b = eye.clone().sub(target)
    const start = a.length()
    const turn = yaw(b) - yaw(a)
    const angle = Math.atan2(Math.sin(turn), Math.cos(turn))
    // A geodesic in (focus position, range) gives exponential zoom for
    // aligned targets and pulls back naturally on long lateral journeys.
    const span = from.distanceTo(target) / this.slope()
    const length = Math.max(
      1e-8,
      2 * Math.asinh(Math.hypot(span, start - end) / (2 * Math.sqrt(start * end))),
    )
    return t => {
      const u = Math.sinh((1 - t) * length) / start
      const v = Math.sinh(t * length) / end
      const r = Math.sinh(length) / (u + v)
      const axis = direction(yaw(a) + angle * t, MathUtils.lerp(pitch(a), pitch(b), t))
      const pivot = new V().lerpVectors(from, target, v / (u + v))
      return { eye: pivot.clone().addScaledVector(axis, r), target: pivot }
    }
  }

  slope() {
    return Math.tan((this.camera.fov * Math.PI) / 360) / this.camera.zoom
  }

  translate(by) {
    const eye = this.eye.clone().add(by)
    const target = this.target.clone().add(by)
    if (!valid(eye, target)) return
    this.eye.copy(eye)
    this.target.copy(target)
    this.dirty = true
  }

  pan(dx, dy) {
    const scale = (2 * this.slope() * this.distance) / this.canvas.getBoundingClientRect().height
    this.translate(new V(-dx, dy, 0).multiplyScalar(scale).applyQuaternion(this.camera.quaternion))
  }

  rotate(dx, dy) {
    const v = this.eye.clone().sub(this.target)
    const scale = (this.mode === 'Orbit' ? Math.PI : 2) / this.canvas.getBoundingClientRect().height
    const limit = Math.PI / 2 - 1e-5
    // On takeover, drag in the carried camera frame. World yaw becomes
    // singular near vertical and would reverse the drag after a roll.
    const orientation = this.carried
      ? this.camera.quaternion
          .clone()
          .multiply(new Quaternion().setFromEuler(new Euler(-dy * scale, -dx * scale, 0, 'YXZ')))
          .normalize()
      : undefined
    const axis = orientation
      ? new V(0, 0, 1).applyQuaternion(orientation)
      : direction(yaw(v) - dx * scale, MathUtils.clamp(pitch(v) + dy * scale, -limit, limit))
    const orbit = this.mode === 'Orbit'
    const pivot = orbit ? this.target : this.eye
    const moving = orbit ? this.eye : this.target
    const next = pivot.clone().addScaledVector(axis, orbit ? v.length() : -v.length())
    if (!valid(next, pivot)) return
    moving.copy(next)
    this.orient(orientation)
  }

  dolly(x, y, amount) {
    this.path = null
    const box = this.canvas.getBoundingClientRect()
    const sx = (2 * (x - box.left)) / box.width - 1
    const sy = 1 - (2 * (y - box.top)) / box.height
    const ray = new V(sx * this.slope() * this.camera.aspect, sy * this.slope(), -1)
    ray.applyQuaternion(this.camera.quaternion)
    // Use the hit's depth, not its center. This keeps the pixel under the
    // cursor anchored even for a coarse pick on a large switch.
    const hit = this.pick(x, y)
    const depth = hit && hit.point.clone().sub(this.eye).dot(this.camera.getWorldDirection(new V()))
    this.anchor = this.eye.clone().addScaledVector(ray, depth > 0 ? depth : this.distance)
    this.zoom = MathUtils.clamp(this.zoom + amount, -3, 3)
  }

  down(e) {
    if (this.blocked) return
    this.path = null
    this.zoom = 0
    this.canvas.setPointerCapture(e.pointerId)
    this.fingers.set(e.pointerId, new V(e.clientX, e.clientY, 0))
    this.panning = e.button !== 0 || (e.shiftKey && this.mode === 'Orbit')
    this.dragged = this.panning || this.fingers.size > 1
  }

  move(e) {
    const p = this.fingers.get(e.pointerId)
    if (!p || this.blocked) return
    const next = new V(e.clientX, e.clientY, 0)
    if (!this.dragged && next.distanceTo(p) < 4) return
    this.dragged = true
    this.path = null
    const dx = next.x - p.x,
      dy = next.y - p.y
    if (this.fingers.size === 2) {
      const other = [...this.fingers.values()].find(f => f !== p)
      const change = Math.log(Math.max(1, p.distanceTo(other)) / Math.max(1, next.distanceTo(other)))
      this.pan(dx / 2, dy / 2)
      this.dolly((next.x + other.x) / 2, (next.y + other.y) / 2, change)
    } else if (this.fingers.size === 1) {
      this.zoom = 0
      if (this.panning) this.pan(dx, dy)
      else this.rotate(dx, dy)
    }
    p.copy(next)
  }

  up(e) {
    const start = this.fingers.get(e.pointerId)
    if (!this.fingers.delete(e.pointerId) || this.dragged || this.blocked) return
    if (Math.hypot(start.x - e.clientX, start.y - e.clientY) >= 4) return
    const hit = this.pick(e.clientX, e.clientY) ?? null
    this.change(hit)
    if (hit) this.flyTo(hit.point, hit.distance, 1.5, hit.direction)
  }

  drive(dt) {
    const held = (...codes) => Number(codes.some(c => this.pressed.has(c)))
    const x = held('KeyD', 'ArrowRight') - held('KeyA', 'ArrowLeft')
    const z = held('KeyS', 'ArrowDown') - held('KeyW', 'ArrowUp')
    const y = held('KeyE') - held('KeyQ')
    const speed = this.distance * (held('ShiftLeft', 'ShiftRight') ? 2.4 : 0.6)
    const desired = new V(x, y, z).setLength(speed).applyQuaternion(this.camera.quaternion)
    // Integrate the damped velocity analytically, independent of frame rate.
    const gain = 1 - Math.exp(-10 * dt)
    const delta = this.velocity
      .clone()
      .sub(desired)
      .multiplyScalar(gain / 10)
      .addScaledVector(desired, dt)
    this.translate(delta)
    this.velocity.lerp(desired, gain)
    if (this.velocity.length() < speed * 1e-6) this.velocity.set(0, 0, 0)
  }

  update(dt) {
    if (this.blocked) this.stop()
    if (this.path) this.path(dt)
    if (this.zoom) {
      const step = Math.abs(this.zoom) < 1e-8 ? this.zoom : this.zoom * (1 - Math.exp(-18 * dt))
      const weight = -Math.expm1(step)
      const eye = this.eye.clone().lerp(this.anchor, weight)
      const target = this.target.clone().lerp(this.anchor, weight)
      // At extreme scales one more step can round both positions to
      // exactly the same floating-point value.
      if (valid(eye, target)) {
        this.eye.copy(eye)
        this.target.copy(target)
        this.zoom -= step
        this.dirty = true
      } else this.zoom = 0
    }
    if (this.pressed.size || this.velocity.lengthSq()) {
      if (this.doc.activeElement?.closest?.(interactive)) this.stop()
      else this.drive(Math.min(dt, 0.1))
    }
    this.bookmarkAge += dt
    if (this.origin && this.dirty && this.bookmarkAge > 0.4) this.remember()
  }
}
