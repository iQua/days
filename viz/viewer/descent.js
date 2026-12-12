import { CatmullRomCurve3, Vector3 } from 'three'

// One continuous orbit, descent through the service aisle and pull-out.
// Times are uniform between control points, slowing naturally at the port.
export class Descent {
  constructor(flight) {
    this.flight = flight
    this.duration = 38
  }
  start() {
    const [eye, target] = this.flight.origin.map(v => v.toArray())
    const curve = points => new CatmullRomCurve3(points.map(p => new Vector3(...p)))
    this.eyes = curve([
      eye,
      [79, 83, 104],
      [51, 48, 99],
      [4, 23, 82],
      [-1.9, 8.6, 68],
      [0.25, 5.7, 59],
      [-0.8, 4.97, 54.4],
      [0.72, 4.87, 52.46],
      [2.55, 5.18, 53.65],
      [4.5, 9.4, 61],
      [17, 27, 79],
      [3, 66, 101],
      [-19, 95, 112],
      eye,
    ])
    this.targets = curve([
      target,
      [0, -6, 0],
      [0, 3, 12],
      [0, 6, 41],
      [0, 5, 46],
      [0, 4.36, 46.2],
      [1, 4.45, 47.28],
      [1.42, 4.54, 47.28],
      [1.42, 4.54, 47.28],
      [0, 4.87, 46],
      [0, 4, 31],
      [0, 1, 4],
      [0, -8, 0],
      target,
    ])
    this.time = 0
    this.running = true
    this.paused = false
  }
  update(dt) {
    if (!this.running || this.paused) return
    this.time = Math.min(this.duration, this.time + dt)
    const t = this.time / this.duration
    this.flight.pose(this.eyes.getPoint(t), this.targets.getPoint(t))
    this.running = t < 1
  }
  stop() {
    this.running = false
  }
}
