import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { Group, Line3, PerspectiveCamera, Vector3 as V } from 'three'
import { installPlatforms } from '../assets.js'
import { Flight } from '../flight.js'
import { equipment } from '../hardware.js'
import { layout } from '../layout.js'
import { hit, navigation, viewFor } from '../navigation.js'
import { manifest } from '../server.js'
import { projection } from '../store.js'
import { worldPlan } from '../world.js'
import { cameraProbe } from './camera-probe.js'
import { raycast } from './raycast.js'

export const { models } = JSON.parse(readFileSync(manifest))

export function onCable(points, target) {
  const segment = new Line3()
  const nearest = new V()
  segment.end.fromArray(points[0])
  for (let i = 1; i < points.length; i++) {
    segment.start.copy(segment.end)
    segment.end.fromArray(points[i])
    segment.closestPointToPoint(target, true, nearest)
    if (nearest.distanceTo(target) < 1e-6) return true
  }
  return false
}

export function landingRig(dict, podIndex = 0, clearance = 0) {
  const groups = projection(dict, false)
  const plan = worldPlan(dict, groups, layout(dict))
  const fleet = equipment(plan, dict, models)
  if (podIndex) {
    // The first measured link need not belong to the camera-facing pod.
    const i = plan.edges.findIndex(e => e.port?.tx && e.pod === plan.pods[podIndex])
    assert.ok(i >= 0)
    plan.edges.unshift(...plan.edges.splice(i, 1))
  }
  const layer = new Group()
  const platforms = installPlatforms(layer, plan)
  const probe = cameraProbe(layer, fleet, models, clearance ? plan.sites : undefined, clearance)
  const firstHit = raycast(layer, fleet, models, plan.sites)
  const camera = new PerspectiveCamera(44, 1440 / 900, 1e-5, 1e11)
  const views = navigation(plan, fleet, platforms, camera)
  const home = views.overview()
  const win = new EventTarget()
  win.location = { hash: '' }
  win.history = { replaceState() {} }
  const canvas = new EventTarget()
  canvas.style = {}
  canvas.setPointerCapture = () => {}
  canvas.ownerDocument = { defaultView: win, body: { dataset: {} } }

  // Inject the pick so the landing check can include every object, even
  // those hidden from the home pose. Use the real pointer and flight path.
  let pick, selected
  const flight = new Flight(camera, canvas, { pick: () => pick, change: value => (selected = value) })
  flight.home(home.eye, home.target, views.approach)
  function land(item, method) {
    flight.pose(home.eye, home.target)
    const view = viewFor(item, plan, views, dict, groups)
    assert.ok(view, 'missing landing for ' + JSON.stringify(item))
    pick = { item, ...hit(view) }
    if (method === 'click') {
      const event = { clientX: 720, clientY: 450, pointerId: 1, button: 0 }
      flight.down(event)
      flight.up(event)
      assert.equal(selected, pick)
    } else flight.flyTo(pick.point, pick.distance, 1.5, pick.direction)
    flight.update(1.5)
    assert.equal(flight.path, null)
    assert.ok([...flight.eye, ...flight.target, ...camera.quaternion].every(Number.isFinite))
  }
  return { plan, views, firstHit, flight, probe, home, land, layer, fleet }
}
