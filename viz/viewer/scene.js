import * as T from 'three'
import { Text, configureTextBuilder } from 'troika-three-text'
import { Tour } from './tour.js'
import { hit as cameraHit, navigation } from './navigation.js'
import { installSites, callouts } from './sites.js'
import { Descent } from './descent.js'
import { Flight } from './flight.js'
import { layout } from './layout.js'
import { worldPlan, dial, place } from './world.js'
import { projection } from './store.js'
import { earth } from './earth.js'
import { atmosphere } from './atmosphere.js'
import { installPlatforms } from './assets.js'
import { library, mount, prepare, locators } from './models.js'
import { equipment } from './hardware.js'
import { network } from './geometry.js'
import { focusFor } from './fabric.js'
import { localFonts } from './fonts.js'

const { reader, fonts: subsets, localLabel } = await localFonts()
const font = '/node_modules/@fontsource/ibm-plex-sans/files/ibm-plex-sans-'
configureTextBuilder({ sdfGlyphSize: 128 })
const V = T.Vector3
const vector = p => new V(...p)
const $ = id => document.getElementById(id)
const smooth = T.MathUtils.smoothstep

function label(parent, position, value, size, yaw = 0, color = 0xe3ffff) {
  const t = new Text()
  t.font = font + 'latin-500-normal.woff'
  t.text = localLabel(value)
  const styles = {}
  for (let k = 0; k < t.text.length; k++)
    if (!reader.U.codeToGlyph(subsets[0], t.text.codePointAt(k))) {
      styles[k] = { font: font + 'latin-ext-500-normal.woff' }
      styles[k + 1] = null
    }
  if (Object.keys(styles).length) t.styleRanges = styles
  t.anchorX = 'center'
  t.anchorY = 'middle'
  t.color = color
  t.fontSize = size
  t.position.fromArray(position)
  t.rotation.y = yaw
  t.gpuAccelerateSDF = false
  t.material = new T.MeshBasicMaterial({ depthWrite: false, toneMapped: false })
  t.renderOrder = 6
  parent.add(t)
  t.sync()
  return t
}

function signage(layer, plan, d, nameOf) {
  const moving = []
  const near = []
  // Delay text shaping and atlas work until a pod can be read. The
  // threshold precedes the fade so glyphs are ready on approach.
  const stations = plan.pods.map(p => vector(plan.positions[p.index]))
  function markPod(p, i) {
    const id = String(i + 1).padStart(2, '0')
    label(layer, place(p, 0, -0.79, 20.86), 'P O D    ' + id, 1.04, p.angle)
    label(layer, place(p, 0, 6.32, 2.14), 'L E A F    /    ' + d.hardware[p.index].id, 0.195, p.angle)
    const t = label(layer, place(p, 0, 8.15, 0), 'POD  ' + id, 0.96)
    t.outlineWidth = '12%'
    t.outlineColor = 0x021424
    moving.push(t)
    for (const { index, x, pitch, tx } of [...p.rx, ...p.tx]) {
      const id = d.links[index].id
      const caption = (tx ? 'TX / L' : 'RX / L') + id
      const size = Math.min(0.21, (pitch * 1.86) / caption.length)
      near.push(
        label(layer, place(p, x, dial.top, dial.face), caption, size, p.angle, tx ? 0xffcf78 : 0x73ffff),
      )
    }
    for (const bank of [p.tx, p.rx]) {
      if (!bank.length) continue
      const tx = bank === p.tx
      near.push(
        label(
          layer,
          place(p, tx ? 1.42 : -1.42, dial.bottom, dial.face),
          tx ? 'EGRESS    /    B' : 'BUSY    /    %',
          0.143,
          p.angle,
        ),
      )
    }
  }
  const cores = plan.spines.map(p => vector(plan.positions[p.index]))
  if (!plan.pods.length && !plan.sites && d.n_hw <= 24) {
    const names = new Set()
    plan.positions.forEach((point, i) => {
      if (names.has(nameOf(i))) return
      names.add(nameOf(i))
      const t = label(layer, [...point], nameOf(i), 1.17)
      t.material.fog = false
      if (plan.kind === 'globe') t.position.multiplyScalar(1.05)
      t.position.y += 5.1
      t.outlineWidth = '12%'
      t.outlineColor = 0x021424
      moving.push(t)
    })
  }
  return (camera, eye) => {
    stations.forEach((point, i) => {
      if (!point || point.distanceTo(eye) > 77) return
      markPod(plan.pods[i], i)
      stations[i] = null
    })
    cores.forEach((point, i) => {
      if (!point || point.distanceTo(eye) > 70) return
      const p = plan.spines[i]
      label(layer, place(p, 0, 19.15, 3.19), 'S   ' + String(i + 1).padStart(2, '0'), 0.56, p.angle)
      cores[i] = null
    })
    for (const t of moving) {
      const distance = t.position.distanceTo(eye)
      t.quaternion.copy(camera.quaternion)
      t.scale.setScalar(Math.max(1, distance * (plan.pods.length ? 0.009 : 0.013)))
      t.fillOpacity = t.outlineOpacity = plan.pods.length
        ? smooth(distance, 17, 28) * (1 - smooth(distance, 40, 64))
        : 1
      t.visible = t.fillOpacity > 0
    }
    for (const t of near) {
      t.fillOpacity = 1 - smooth(t.position.distanceTo(eye), 28, 50)
      t.visible = t.fillOpacity > 0
    }
  }
}

function dispose(group) {
  group.traverse(m => {
    if (m.userData.shared) {
      m.dispose()
      return
    }
    m.geometry?.dispose()
    for (const mat of [m.material].flat()) mat?.dispose()
    if (m instanceof Text || m.isInstancedMesh) m.dispose()
  })
  group.clear()
}

export async function createScene(root, { tick, choose, nameOf, busyLabel }) {
  const models = await library()
  const renderer = new T.WebGLRenderer({
    powerPreference: 'high-performance',
    antialias: true,
    logarithmicDepthBuffer: true,
  })
  renderer.toneMapping = T.ACESFilmicToneMapping
  renderer.toneMappingExposure = 1.14
  const canvas = renderer.domElement

  const world = new T.Scene(),
    camera = new T.PerspectiveCamera(44, 1, 0.00001, 1e11)
  let tour, lastStep, sites, planet, views, portItem, tags, hardware, settled
  function stopTour() {
    tour?.stop()
    $('travel').hidden = true
    root.dataset.touring = 'false'
  }
  canvas.addEventListener('pointerdown', stopTour)
  canvas.addEventListener('wheel', stopTour)
  const flight = new Flight(camera, canvas, { pick, change: hit => choose(hit?.item) })
  const sky = atmosphere(world, camera)
  const layer = new T.Group()
  world.add(layer)
  const uniforms = { viewport: { value: new T.Vector2() }, animate: { value: 1 } }
  let width, height, dict, groups, plan, job, graphic, signs, updated
  let rows,
    span,
    active,
    focus,
    hover,
    pointer,
    animate = true,
    last = 0,
    ready = false
  const ray = new T.Raycaster(),
    ndc = new T.Vector2()
  function resize() {
    width = root.clientWidth
    height = root.clientHeight
    camera.aspect = width / height
    camera.updateProjectionMatrix()
    renderer.setPixelRatio(devicePixelRatio)
    renderer.setSize(width, height, false)
    uniforms.viewport.value.set(width, height)
    tick()
  }
  await prepare(renderer, camera, world, models)
  root.append(canvas)
  window.addEventListener('resize', resize)
  resize()

  function install() {
    dispose(layer)
    // The inspector can regroup full measurements. Physical edges always
    // keep the wire row, including when several leaves share a tier.
    plan = worldPlan(dict, projection(dict, false), job)
    const fleet = equipment(plan, dict, models)
    hardware = mount(layer, models, fleet)
    window.onVizLayout?.(plan)
    let platforms = []
    if (plan.sites) {
      sites = installSites(layer, dict, plan, label)
      tags = callouts($('sites'), plan.sites, dict, choose)
    } else if (plan.pods.length) platforms = installPlatforms(layer, plan)
    else locators(layer, plan, dict)
    const initial = !views
    if (tour?.running) stopTour()
    views = navigation(plan, fleet, platforms, camera)
    const { eye, target } = views.overview()
    if (initial) flight.home(eye, target, views.approach)
    else {
      // A force-layout refinement replaces the geometry under the camera.
      flight.origin = [eye, target]
      flight.approach = views.approach
    }
    const e = views.port
    portItem = e ? { type: 'link', index: e.index, row: e.row } : null
    tour = !fleet.length ? null : plan.sites ? new Tour(flight, dict, plan) : new Descent(flight, views)
    graphic = network(layer, dict, plan, uniforms)
    signs = signage(layer, plan, dict, nameOf)
    if (active) graphic.highlight(active)
    ready = plan.kind !== 'globe'
    if (!ready) {
      const now = plan
      earth()
        .then(result => {
          if (now === plan) {
            planet = result
            layer.add(result.group)
            ready = true
          } else dispose(result.group)
        })
        .catch(error => {
          if (now === plan) {
            $('error').hidden = false
            $('error').textContent = error.message
          }
        })
    }
  }
  function build(d, inspectorGroups) {
    groups = inspectorGroups
    // Changing inspector detail must not reset a camera or rebuild the
    // physical links. Only the selection-to-members mapping has changed.
    if (d && dict === d) return
    stopTour()
    $('sites').replaceChildren()
    portItem = sites = planet = views = tour = tags = null
    job?.stop?.()
    updated = settled = false
    ready = false
    root.dataset.settled = root.dataset.ready = 'false'
    root.dataset.effects = 'true'
    hardware = focus = active = hover = pointer = rows = plan = graphic = signs = null
    $('tooltip').hidden = true
    dict = d
    dispose(layer)
    if (!dict) {
      root.dataset.layout = ''
      return
    }
    job = layout(d, {
      onUpdate: (_, final) => {
        // Coalesce intermediate worker updates to at most one build per paint.
        updated = true
        settled = final
      },
    })
    updated = false
    settled = !job.stop
    root.dataset.layout = job.kind
    install()
  }
  function hitFor(item) {
    if (!plan || !item) return
    let { type, index } = item
    if (type === 'node') return { item, ...cameraHit(views.node(index)) }
    if (type === 'link' || type === 'row') {
      const link = type === 'link' ? index : groups[index].length === 1 ? groups[index][0] : null
      const edge = plan.edges.find(e => (link == null ? e.peak && e.row === index : e.index === link))
      if (!edge) {
        // Mixed peaks have no physical centre. Keep the view, isolate the
        // contributing directions, and show the row's exact values on HUD.
        return
      }
      const view = views.edge(edge, item.bay)
      return { item, ...cameraHit(view) }
    }
    const view = views.selection?.(focusFor(dict, groups, item).nodes)
    if (view) return { item, ...cameraHit(view) }
  }
  function pick(x, y) {
    if (!plan) return
    ndc.set((x / width) * 2 - 1, 1 - (y / height) * 2)
    ray.setFromCamera(ndc, camera)
    const r = ray.ray
    r.origin.copy(flight.eye)
    let nearest = Infinity,
      hit
    const a = new V(),
      b = new V(),
      point = new V()
    const pixel = (2 * Math.tan((camera.fov * Math.PI) / 360)) / height
    const test = (pos, size, type, index, row) => {
      const distance = pos.distanceTo(r.origin)
      if (distance > nearest || r.distanceToPoint(pos) > size + pixel * distance * 5) return
      if (plan.kind === 'globe' && r.origin.dot(pos) < 9960) return
      nearest = distance
      hit = { type, index, row }
    }
    if (plan.sites) {
      for (const site of plan.sites) {
        if (r.origin.distanceTo(site.point) > 6) continue
        for (const e of site.ports)
          if (e.bay && !e.neutral) test(e.bay, Math.min(0.163, e.pitch * 0.48), 'link', e.index, e.row)
      }
      if (hit) return hitFor({ ...hit, bay: true })
    }
    // Intersect the flat dial face. A sphere would overlap adjacent ports
    // and could give the label and the lower queue bars different owners.
    for (const pod of plan.pods) {
      const normal = a.set(Math.sin(pod.angle), 0, Math.cos(pod.angle))
      const facing = r.direction.dot(normal)
      if (facing >= 0) continue
      const distance = (pod.radius + dial.face - r.origin.dot(normal)) / facing
      if (distance < 0 || distance >= Math.min(nearest, 40)) continue
      r.at(distance, point)
      if (point.y < 3.28 || point.y > 6.08) continue
      const x = point.x * normal.z - point.z * normal.x
      const port = (x > 0 ? pod.tx : pod.rx).find(p => Math.abs(x - p.x) <= p.pitch / 2)
      if (port) {
        nearest = distance
        hit = { type: 'link', index: port.index, row: port.row }
      }
    }
    if (hit) return hitFor(hit)
    if (plan.sites) {
      const localRay = new T.Ray(),
        box = new T.Box3(),
        inverse = new T.Matrix4()
      for (const site of plan.sites) {
        if (r.origin.distanceToSquared(site.point) > 100) {
          test(site.point, 0.8, 'node', site.index)
          continue
        }
        for (const hw of site.members) {
          const f = plan.devices[hw],
            { min, max } = models[f.id].lods[0].bounds
          box.min.fromArray(min)
          box.max.fromArray(max)
          localRay.copy(r).applyMatrix4(inverse.copy(f.matrix).invert())
          if (!localRay.intersectBox(box, point)) continue
          const distance = point.applyMatrix4(f.matrix).distanceTo(r.origin)
          if (distance < nearest) {
            nearest = distance
            hit = { type: 'node', index: hw }
          }
        }
      }
    } else
      for (let i = 0; i < plan.positions.length; i++)
        test(
          a.fromArray(plan.positions[i]),
          plan.units?.[i]?.index === i ? 3 : plan.pods.length ? 0.52 : 1.52,
          'node',
          i,
        )
    if (hit) return hitFor(hit)
    for (const edge of plan.edges) {
      if (edge.visible === false) continue
      const { points } = edge
      a.fromArray(points[0])
      if (edge.gpu && a.distanceTo(r.origin) > 65) continue
      for (let i = 1; i < points.length; i++) {
        b.fromArray(points[i])
        const dist = r.distanceSqToSegment(a, b, null, point)
        const range = point.distanceTo(r.origin)
        if (range < nearest && dist < (pixel * range * 4) ** 2) {
          if (plan.kind !== 'globe' || r.origin.dot(point) >= 100 * point.length()) {
            nearest = range
            hit = edge.peak
              ? { type: 'row', index: edge.row }
              : { type: 'link', index: edge.index, row: edge.row }
          }
        }
        a.copy(b)
      }
    }
    return hitFor(hit)
  }
  canvas.addEventListener('pointermove', e => {
    if (e.pointerType === 'mouse' && !e.buttons) pointer = [e.clientX, e.clientY]
    else pointer = null
  })
  canvas.addEventListener('pointerleave', () => {
    pointer = hover = null
    $('tooltip').hidden = true
  })
  const hoverEye = new V()
  const hoverRotation = new T.Quaternion()
  function tooltip() {
    if (pointer) {
      hoverEye.copy(flight.eye)
      hoverRotation.copy(camera.quaternion)
      hover = pick(...pointer)?.item
      $('tooltip').style.left = Math.min(width - 260, pointer[0] + 17) + 'px'
      $('tooltip').style.top = Math.min(height - 66, pointer[1] + 15) + 'px'
      pointer = null
    } else if (hover && (!hoverEye.equals(flight.eye) || !hoverRotation.equals(camera.quaternion))) {
      hover = null
    }
    $('tooltip').hidden = !hover
    if (!hover) return
    const { type, index } = hover
    const row = type === 'row' ? index : hover.row
    let title =
      type === 'node'
        ? nameOf(index)
        : type === 'row'
          ? 'Peak G' + dict.links[groups[row][0]].id + ' · ' + groups[row].length + ' links'
          : 'Link ' + dict.links[index].id
    if (row != null && rows) {
      if (type === 'link' && dict.mode && groups[row].length > 1) title += ' · Group peak'
      title += '  /  ' + busyLabel(rows[row].busy, span) + '  ·  ' + rows[row].wait + ' B'
    }
    if ($('tooltip').textContent !== title) $('tooltip').textContent = title
  }
  function select(item) {
    if (focus === item) return
    focus = item
    active = focusFor(dict, groups, item)
    graphic?.highlight(active)
  }
  function render(now) {
    if (updated) {
      updated = false
      install()
    }
    const dt = Math.min(0.1, Math.max(0, (now - last) / 1000))
    last = now
    if (tour?.running) {
      tour.update(dt)
      if (tour instanceof Descent) {
        const step = tour.time < 9 ? 0 : tour.time < 15 ? 1 : tour.time < 26 ? 2 : tour.time < 31 ? 1 : 0
        if (step !== lastStep) {
          lastStep = step
          const index = views.device.hw
          const node = { type: 'node', index }
          choose(step === 0 ? null : step === 2 && portItem ? portItem : node)
        }
      }
      if (tour instanceof Tour && tour.step !== lastStep) {
        lastStep = tour.step
        const link = tour.link
        const item = link == null ? { type: 'node', index: tour.current } : { type: 'link', index: link }
        choose(item)
        select(item)
        $('tourStatus').textContent = (link == null ? 'Site ' : 'Hop ') + tour.step + ' / ' + tour.count
        root.dataset.visiting = String(tour.current)
      }
      if (!tour.running) stopTour()
    }
    flight.update(dt)
    camera.updateMatrixWorld()
    layer.position.copy(flight.eye).negate()
    const globe = plan?.kind === 'globe'
    sky(flight.eye, globe)
    planet?.update(flight.eye, camera)
    hardware?.(camera, flight.eye, height, rows, span)
    sites?.(flight.eye, rows, span)
    signs?.(camera, flight.eye)
    graphic?.update(rows, span, active, dt, animate, tour?.running ? tour.link : undefined)
    window.onVizGpuBegin?.(renderer.getContext())
    renderer.render(world, camera)
    window.onVizGpuEnd?.()
    if (settled && ready && root.dataset.settled !== 'true') root.dataset.settled = 'true'
    if (ready && root.dataset.ready !== 'true') root.dataset.ready = 'true'
    // Submit before updating DOM overlays so a tooltip error cannot block a draw.
    tags?.(flight.eye, camera, focus)
    tooltip()
    const dir = camera.getWorldDirection(new V())
    if (globe) {
      const axis = flight.eye.clone().normalize()
      const east = new V(axis.z, 0, -axis.x).normalize()
      const north = axis.cross(east)
      const up = new V(0, 1, 0).applyQuaternion(camera.quaternion)
      dir.set(up.dot(east), 0, -up.dot(north))
    }
    const heading = Math.round((Math.atan2(dir.x, -dir.z) * 180) / Math.PI + 360) % 360
    const angle = String(heading).padStart(3, '0') + '°'
    if ($('heading').textContent !== angle) $('heading').textContent = angle
    $('needle').style.transform = 'rotate(' + -heading + 'deg)'
    if ($('pilot').textContent !== flight.mode) $('pilot').textContent = flight.mode
    return ready
  }
  function go(item, duration) {
    stopTour()
    if (tour instanceof Tour && (item?.type === 'route' || item?.type === 'reverse')) {
      playTour(dict.routes[item.index][item.type === 'route' ? 'forward' : 'reverse'])
      return
    }
    const hit = hitFor(item)
    if (hit) flight.flyTo(hit.point, hit.distance, duration, hit.direction)
  }
  function port() {
    return portItem
  }
  function playTour(links) {
    if (!tour) return
    choose(null)
    lastStep = null
    if (links) tour.follow(links)
    else tour.start()
    $('travel').hidden = false
    $('tourStatus').textContent = portItem ? 'Port approach' : 'Device approach'
    $('tourPause').textContent = 'Pause tour'
    $('skip').hidden = tour instanceof Descent
    root.dataset.touring = 'true'
    root.dataset.duration = tour.duration
  }
  return {
    build,
    render,
    flight,
    go,
    port,
    playTour,
    stopTour,
    get tour() {
      return tour
    },
    home() {
      stopTour()
      flight.reset()
    },
    region() {
      if (views?.region) {
        stopTour()
        const { eye, target } = views.region()
        flight.travel(eye, target, 1.85)
      }
    },
    device(i) {
      return plan?.devices[i]
    },
    get sites() {
      return plan?.sites
    },
    animate(flag) {
      animate = flag
      uniforms.animate.value = Number(flag)
    },

    update(samples, width, item) {
      rows = samples
      span = width
      select(item)
    },
  }
}
