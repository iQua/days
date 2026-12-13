import { MathUtils } from 'three'

// The subject is the same placed object used for picking and fly-to.
// Approach along its service normal, then pull back out of the aisle.
export class Descent {
  constructor(flight, views) {
    this.flight = flight
    this.views = views
    this.duration = 38
  }
  start() {
    const { overview, subject, approach } = this.views
    const home = overview()
    // Sweep from one side of the aisle to the other. Angles are relative
    // to the face, and travel distances are multiples of its fitted range.
    const entry = subject(2.8, -0.17)
    const near = subject(1, -0.11)
    const exit = subject(3.6, 0.055)
    if (!entry || !near || !exit) return this.stop()
    this.focus = near.target
    this.legs = [
      [0, 13, approach(home, entry)],
      [13, 20.5, approach(entry, near)],
      [20.5, 27, approach(near, exit)],
      [27, this.duration, approach(exit, home)],
    ]
    this.time = 0
    this.running = true
    this.paused = false
    this.update(0)
  }
  update(dt) {
    if (!this.running || this.paused) return
    this.time += dt
    if (this.time >= this.duration - 1e-9) this.time = this.duration
    const [start, end, sample] = this.legs.find(([, end]) => this.time <= end)
    const { eye, target } = sample((this.time - start) / (end - start))
    // Lock on before descending and release only once back at altitude.
    const lock = Math.min(this.time, this.duration - this.time)
    target.lerp(this.focus, MathUtils.smoothstep(lock, 0, 6))
    this.flight.pose(eye, target)
    this.running = this.time < this.duration
  }
  stop() {
    this.running = false
  }
}
