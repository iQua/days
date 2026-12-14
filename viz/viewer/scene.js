import * as T from 'three'
import { Text, configureTextBuilder } from 'troika-three-text'
import { Tour } from './tour.js'
import { hit as cameraHit, navigation, viewFor } from './navigation.js'
import { installSites, callouts } from './sites.js'
import { Descent } from './descent.js'
import { Flight } from './flight.js'
import { createPicker } from './picking.js'
import { layout } from './layout.js'
import { worldPlan, dial, place } from './world.js'
import { projection } from './store.js'
import { earth } from './earth.js'
import { atmosphere } from './atmosphere.js'
import { pipeline, qualitySettings } from './rendering.js'
import { hallMaps, hallLights } from './lighting.js'
import { installPlatforms, hallInterior } from './assets.js'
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
  // Shape the small rack labels only on approach.
  const stations = [...plan.pods, ...plan.spines].map(p => vector(plan.positions[p.index]))
  function markPod(p, i) {
    const id = String(i + 1).padStart(2, '0')
    near.push(label(layer, place(p, 0, 7.28, 2.04), 'LEAF  ' + id, 0.27, p.angle))
    near.push(
      label(layer, place(p, 0, 5.91, 2.04), 'L E A F    /    ' + d.hardware[p.index].id, 0.14, p.angle),
    )
    for (const rack of p.racks) {
      const point = place(p, 0, 7.49, 2.04)
      point[0] = plan.positions[rack[0]][0]
      near.push(label(layer, point, 'SERVER  ' + d.hardware[rack[0]].server, 0.18, p.angle))
    }
    for (const { index, x, pitch, tx } of [...p.rx, ...p.tx]) {
      const id = d.links[index].id
      const caption = (tx ? 'TX / L' : 'RX / L') + id
      const size = Math.min(0.102, (pitch * 1.8) / caption.length)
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
          place(p, tx ? dial.offset : -dial.offset, dial.bottom, dial.face),
          tx ? 'EGRESS    /    B' : 'BUSY    /    %',
          0.084,
          p.angle,
        ),
      )
    }
  }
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
      if (!point || point.distanceTo(eye) > 58) return
      if (i < plan.pods.length) markPod(plan.pods[i], i)
      else {
        const j = i - plan.pods.length
        const p = plan.spines[j]
        near.push(
          label(layer, place(p, 0, 7.28, 2.04), 'S  ' + String(j + 1).padStart(2, '0'), 0.33, p.angle),
        )
      }
      stations[i] = null
    })
    for (const t of moving) {
      const distance = t.position.distanceTo(eye)
      t.quaternion.copy(camera.quaternion)
      t.scale.setScalar(Math.max(1, distance * 0.013))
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
    m.shadow?.dispose()
    m.geometry?.dispose()
    for (const mat of [m.material].flat()) mat?.dispose()
    if (m instanceof Text || m.isInstancedMesh) m.dispose()
  })
  group.clear()
}

export async function createScene(root, { tick, choose, nameOf, busyLabel }) {
  const quality = qualitySettings(new URLSearchParams(location.search).get('quality'))
  const renderer = new T.WebGLRenderer({
    powerPreference: 'high-performance',
    antialias: false,
    stencil: true,
    logarithmicDepthBuffer: true,
  })
  // Rebuild once per displayed frame as the floating origin moves.
  // All picker passes must see the displayed shadows even when they
  // hide unowned geometry, including the shadow-only cabinet proxies.
  renderer.shadowMap.autoUpdate = false
  renderer.toneMapping = T.ACESFilmicToneMapping
  renderer.toneMappingExposure = 1.14
  const [models, maps] = await Promise.all([library(), hallMaps(renderer)])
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
  const studio = new T.Group()
  studio.add(...world.children)
  world.add(studio)
  const fog = world.fog
  const mist = new T.FogExp2(0x9baeba, 0.007)
  const backdrop = new T.Color(0x151b22)
  let interior
  const composer = pipeline(renderer, world, camera, quality)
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
  const readPick = createPicker(renderer, layer, camera)
  function resize() {
    width = root.clientWidth
    height = root.clientHeight
    camera.aspect = width / height
    camera.updateProjectionMatrix()
    renderer.setPixelRatio(devicePixelRatio)
    renderer.setSize(width, height, false)
    composer.resize(canvas.width, canvas.height)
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
    composer.setPhysical(!!plan.hall || plan.kind === 'globe')
    const fleet = equipment(plan, dict, models)
    hardware = mount(layer, models, fleet)
    window.onVizLayout?.(plan)
    let platforms = []
    if (plan.sites) {
      sites = installSites(layer, dict, plan, label, maps.floor, quality.shadowSize)
      tags = callouts($('sites'), plan.sites, dict, choose)
    } else if (plan.hall) {
      platforms = installPlatforms(layer, plan, maps.floor)
      interior = hallInterior(layer, plan)
      hallLights(layer, plan.hall, fleet, quality.shadowSize)
    } else locators(layer, plan, dict)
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
    portItem = e ? { type: 'link', index: e.index, row: e.row, panel: true } : null
    tour = !fleet.length
      ? null
      : plan.sites
        ? new Tour(flight, dict, plan, views.sight)
        : new Descent(flight, views)
    graphic = network(layer, dict, plan, uniforms)
    signs = signage(layer, plan, dict, nameOf)
    window.onVizPicker?.({
      pick: readPick,
      renderer,
      layer,
      camera,
      world,
      plan,
      flight,
      render,
      draw: composer.draw,
    })
    if (active) graphic.highlight(active, focus)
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
    interior = null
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
    const view = viewFor(item, plan, views, dict, groups)
    if (view) return { item, ...cameraHit(view) }
  }
  function pick(x, y) {
    if (!plan) return
    const item = readPick(x, y)
    if (item) return hitFor({ ...item })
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
    graphic?.highlight(active, focus)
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
          const item = views.strip
            ? { type: 'row', index: views.strip.row }
            : { type: 'node', index: views.device.hw }
          choose(step === 0 ? null : step === 2 && portItem ? portItem : item)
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
    const room = sites?.(flight.eye, rows, span, active, flight.target) ?? 0
    const indoor = interior ? 1 : room
    // Keep the sky behind the dissolving walls during the handoff.
    studio.visible = indoor < 1
    for (const child of studio.children) if (child.isLight) child.visible = !room
    world.background = interior ? backdrop : null
    world.environment = null
    world.environmentIntensity = T.MathUtils.lerp(1, 0.74, indoor)
    world.fog = interior ? mist : fog
    renderer.shadowMap.enabled = indoor > 0 && !!quality.shadowSize
    renderer.shadowMap.needsUpdate = renderer.shadowMap.enabled
    renderer.toneMappingExposure = T.MathUtils.lerp(1.14, 0.96, indoor)
    if (interior) {
      mist.density = 0.0016 + 0.006 * (1 - smooth(flight.eye.y, 8, 38))
      interior(flight.eye)
    } else if (studio.visible) sky(flight.eye, globe)
    if (indoor) world.environment = maps.environment
    planet?.update(flight.eye, camera)
    hardware?.(camera, flight.eye, height, rows, span)
    signs?.(camera, flight.eye)
    graphic?.update(rows, span, active, dt, animate, tour?.running ? tour.link : undefined)
    window.onVizGpuBegin?.(renderer.getContext())
    composer.draw()
    window.onVizGpuEnd?.()
    if (settled && ready && root.dataset.settled !== 'true') root.dataset.settled = 'true'
    if (ready && root.dataset.ready !== 'true') {
      root.dataset.ready = 'true'
      readPick(width / 2, height / 2, true)
    }
    // Submit before updating DOM overlays so a tooltip error cannot block a draw.
    tags?.(flight.eye, camera, focus, room)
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
    flight.stop()
    choose(null)
    lastStep = null
    if (links) tour.follow(links)
    else tour.start()
    if (!tour.running) return stopTour()
    $('travel').hidden = false
    $('tourStatus').textContent = portItem
      ? 'Port approach'
      : views.strip
        ? 'Group approach'
        : 'Device approach'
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
