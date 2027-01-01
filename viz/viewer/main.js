import { connect } from './source.js'
import { projection, reduceRows, tier } from './store.js'
import { createScene } from './scene.js'
import { firstForwardRoute, signalColors, signals } from './fabric.js'

const $ = id => document.getElementById(id)
const numbers = new Intl.NumberFormat('en-US')
const fmt = value => (value == null ? '—' : numbers.format(value))
const hash = value => '0x' + value.toString(16).padStart(16, '0')
const range = gap => '[' + gap.first + ', ' + gap.next + ')'
const backends = ['Synthetic', 'Serial', 'Multicore', 'Metal', 'CUDA', 'Partitioned']
function text(el, value) {
  if (el.textContent !== value) el.textContent = value
}

function busyLabel(busy, width) {
  if (dict?.version === 2) return busy ? 'In service at cut' : 'Idle at cut'
  const scaled = 100n * busy
  if (busy > 0n && scaled < width) return '<1%'
  if (busy < width && scaled > 99n * width) return '>99%'
  return (scaled + width / 2n) / width + '%'
}

function sampleLabel(r) {
  return (
    fmt(r.completed_bytes) + ' B completed · ' + fmt(r.wait) + ' B waiting · ' + fmt(r.waiting) +
    ' queued · ' + (r.in_service ? 'In service' : 'Idle') + ' at cut'
  )
}

let session, store, playing, nextAt, queued, failed
let dict, groups, local, grouped, focus, lastFrame
let scene, rowStart, dirty
const pageSize = 64
function redraw() {
  dirty = true
  tick()
}
function tick() {
  if (!queued) requestAnimationFrame(draw)
  queued = true
}

function layout(d) {
  const detail = $('detail')
  const sampled = d?.version === 2
  if (d !== dict) {
    detail.value = d?.mode ? 'wire' : d?.n_links > 1200 ? 'groups' : 'links'
    dict = d
    for (const id of ['exactHeader', 'exactHelp', 'decisions']) $(id).hidden = sampled
    for (const id of ['sampleHeader', 'sampleHelp', 'sampleLegend', 'completed']) $(id).hidden = !sampled
    for (const item of document.querySelectorAll('#legend .keys, #legend .scale')) item.hidden = sampled
    text($('flowLabel'), sampled ? 'In service at cut' : 'Utilisation')
    $('flow').title = sampled ? 'Animate links in service' : 'Animate utilisation'
    text($('roundLabel'), sampled ? 'Rounds' : 'Round')
    text($('timeLabel'), sampled ? 'Sample window' : 'Safe window')
    $('hist').ariaLabel = sampled ? 'Events per window' : 'Events per round'
    $('prev').ariaLabel = sampled ? 'Previous window' : 'Previous round'
    $('next').ariaLabel = sampled ? 'Next window' : 'Next round'
    $('node').length = $('route').length = 1

    for (const [i, r] of (d?.routes || []).entries()) {
      if (r.forward.length) $('route').add(new Option('Flow ' + r.flow + ' →', 'route:' + i))
      if (r.reverse.length) $('route').add(new Option('Flow ' + r.flow + ' ←', 'reverse:' + i))
    }
    $('route').hidden = $('route').length === 1
    document.querySelector('.find').hidden = !d?.n_hw
  }
  local = detail.value === 'groups'
  grouped = local || !!d?.mode
  groups = d ? projection(d, local) : []
  detail.disabled = !!d?.mode || !d?.n_links
  const counts = new Map()
  for (const device of d?.hardware || []) {
    const name = unit(device)
    counts.set(name, (counts.get(name) || 0) + 1)
  }
  const plurals = {
    Host: 'Hosts',
    Router: 'Routers',
    Leaf: 'Leaves',
    Switch: 'Switches',
    Spine: 'Spines',
    GPU: 'GPUs',
  }
  $('shape').textContent = [...counts]
    .map(([name, n]) => fmt(n) + ' ' + (n === 1 ? name : plurals[name]))
    .join(' · ')
  $('metadata').textContent = d
    ? `${backends[d.backend]} · Run ${d.run_id} · Attempt ${d.attempt} · ${fmt(d.n_links)} directions`
    : ''
  $('title').textContent = grouped ? (sampled ? 'Group samples' : 'Group peaks') : 'Directed links'
  $(sampled ? 'sampleOwner' : 'owner').textContent = grouped ? 'Group' : 'Link'
  $('description').textContent = grouped
    ? 'Busy time and wait use separate maxima. Counts sum across members. Masks combine paused priorities.'
    : 'ECN marks belong to the outgoing queue. XOFF and XON count commands on the controlled link. Mask shows paused priorities at the sender.'
  if (sampled)
    $('description').textContent = grouped
      ? 'Completed bytes sum across links. Queue columns show independent maxima. Service and pause include any member.'
      : 'Completed bytes cover the whole window. Queue, service and pause state are sampled at the end.'
  selectPage(0)
  scene.build(d, groups)
  const sites = scene.sites
  $('search').hidden = !sites?.length
  $('siteList').replaceChildren()
  for (const s of sites || []) $('siteList').append(new Option(nameOf(s.index), nameOf(s.index)))
  if (d && !$('tools').hidden) fillHardware()
  $('dive').hidden = !scene.port() && !sites?.length
  $('diveLabel').textContent = sites ? 'Dive to site' : 'Dive to port'
  $('tour').hidden = !scene.tour
  $('sourceName').textContent = d ? backends[d.backend] + '  /  Attempt ' + d.attempt : ''
}

// Building thousands of hidden options would block the first live frame.
function fillHardware() {
  if (!dict || $('node').length > 1) return
  const list = document.createDocumentFragment()
  dict.hardware.forEach((h, i) =>
    list.append(new Option(nameOf(i) + ' · ' + (h.kind ? 'Switch ' : 'Host ') + h.id, i)),
  )
  $('node').append(list)
  if (focus?.type === 'node') $('node').value = focus.index
}

function selectPage(start) {
  rowStart = start
  focus = null
  $('node').value = $('route').value = ''
  const n = groups.length
  const end = Math.min(n, start + pageSize)
  $('less').hidden = $('more').hidden = n <= pageSize
  $('less').disabled = start === 0
  $('more').disabled = end === n
  $('rowCount').textContent =
    n > pageSize ? fmt(start + 1) + '–' + fmt(end) + ' of ' + fmt(n) : n ? fmt(n) + ' rows' : ''
  $('rows').replaceChildren()
  document.querySelector('.scroll').scrollTop = 0
  redraw()
}

function unit(hw) {
  if (dict.placement) return hw.kind ? 'Router' : 'Host'
  return tier(hw)
}
function nameOf(index) {
  const hw = dict.hardware[index]
  return dict.placement?.nodes[index].name ?? unit(hw) + ' ' + hw.id
}

// Wire groups without a shared location (e.g. distant routers) still
// get the same five signal slots next to their group ID in the inspector.
function aggregateGlyph() {
  const glyph = document.createElement('span')
  glyph.className = 'aggregate'
  glyph.title = 'Group signals · wait, ECN, XOFF, XON, pause'
  for (const color of signalColors) {
    const slot = document.createElement('i')
    slot.style.color = color
    glyph.append(slot)
  }
  return glyph
}

function buildRows() {
  const body = $('rows')
  groups.slice(rowStart, rowStart + pageSize).forEach((members, index) => {
    const i = rowStart + index
    const tr = body.insertRow()
    const head = document.createElement('th')
    const first = dict.links[members[0]]
    head.textContent = (grouped ? 'G' : 'L') + first.id
    if (dict.version !== 2 && dict.mode && members.length > 1) head.append(aggregateGlyph())
    const info = document.createElement('small')
    info.textContent =
      members.length === 1
        ? nameOf(dict.lps[first.sender].hw) + ' → ' + nameOf(first.to)
        : fmt(members.length) + ' directions'
    head.append(info)
    tr.append(head)
    for (let col = 0; col < (dict.version === 2 ? 5 : 6); col++) tr.insertCell()
    tr.tabIndex = 0
    tr.title = info.textContent + ' · Select to isolate'
    tr.onclick = () => {
      choose({ type: 'row', index: i }, true)
    }
    tr.onkeydown = event => {
      if (event.key === 'Enter') tr.click()
    }
  })
}

function showRows(rows, width) {
  if ($('tools').hidden || $('panel').hidden) return
  const body = $('rows')
  if (!rows?.length) {
    body.replaceChildren()
    $('noRows').textContent = rows ? 'This image has no packet links.' : 'No measurements for this position.'
    $('inspect').textContent = ''
    return
  }
  $('noRows').textContent = ''
  if (!body.rows.length) buildRows()
  const selected = focus?.type === 'row' ? focus.index : focus?.row
  for (let index = 0; index < body.rows.length; index++) {
    const i = index + rowStart
    const row = rows[i]
    const tr = body.rows[index]
    tr.classList.toggle('selected', i === selected)
    const cells = tr.cells
    if (dict.version === 2) {
      text(cells[1], fmt(row.completed_bytes))
      text(cells[2], fmt(row.wait))
      text(cells[3], fmt(row.waiting))
      text(cells[4], row.in_service ? 'Yes' : 'No')
      text(cells[5], '0x' + row.paused.toString(16).padStart(2, '0'))
      continue
    }
    if (dict.mode && groups[i].length > 1) {
      const glyph = cells[0].firstElementChild
      signals(row).forEach((v, k) => glyph.children[k].classList.toggle('lit', !!v))
    }
    text(cells[1], busyLabel(row.busy, width))
    text(cells[2], fmt(row.wait))
    const values = [row.marks, row.xoff, row.xon, row.paused]
    values.forEach((v, j) => {
      const cell = cells[j + 3]
      text(cell, j === 3 ? (v ? '0x' + v.toString(16).padStart(2, '0') : '—') : String(v))
      cell.classList.toggle('lit', !!v)
    })
  }
  let note = dict.mode && dict.version !== 2 ? 'Group bars show wait, ECN, XOFF, XON and pause. ' : ''
  if (selected == null) note += 'Select a row to isolate it. Drag the fabric to orbit or scroll to zoom.'
  else {
    const r = rows[selected]
    const priorities = Array.from({ length: 8 }, (_, p) => p).filter(p => r.paused & (1 << p))
    const members = groups[selected]
    const ids = members
      .slice(0, 8)
      .map(i => dict.links[i].id)
      .join(', ')
    const paused = priorities.join(', ') || 'none'
    const summary = dict.version === 2 ? sampleLabel(r) : `${fmt(r.busy)} ns busy · ${fmt(r.wait)} B waiting`
    note =
      `Link IDs ${ids}${members.length > 8 ? '…' : ''} · ${summary}` +
      ` · Paused priorities ${paused}. Select again to clear.`
  }
  text($('inspect'), note)
}

function siteQueues(index, rows) {
  const site = scene.sites?.find(s => s.members.includes(index))
  if (!site) return ''
  // The site pin represents all co-located owners. A hardware pick on
  // the host shelf isolates that host. Never assign group peaks to ports.
  const measured = [...site.ports, ...site.access].filter(
    e => !e.neutral && !e.part && (index === site.index || e.source === index),
  )
  const labels = []
  for (const kind of [1, 0]) {
    const edges = measured.filter(e => dict.hardware[e.source].kind === kind)
    if (!edges.length) continue
    const total = edges.reduce((sum, e) => sum + rows[e.row].wait, 0n)
    const owner = kind ? 'Router' : 'Host'
    const ports =
      edges.length === 1 ? ' L' + dict.links[edges[0].index].id : ' · ' + edges.length + ' measured egresses'
    labels.push(owner + ports + ' · ' + fmt(total) + ' B queued')
  }
  return labels.join('  /  ')
}

function histogram() {
  if ($('tools').hidden) return
  const { length, cursor } = store
  const count = Math.min(240, length)
  const bins = new Float64Array(count)
  let max = 1
  for (let i = 0; i < length; i++) {
    const bin = Math.floor((i * count) / length)
    const r = store.at(i)
    if (r.type === 'gap') bins[bin] = -1
    else if (bins[bin] >= 0) {
      bins[bin] = Math.max(bins[bin], Number(r.events))
      max = Math.max(max, bins[bin])
    }
  }
  const paths = ['', '', '', '']
  const step = 1000 / count
  const pos = Math.floor((cursor * count) / length)
  for (let i = 0; i < count; i++) {
    const h = bins[i] < 0 ? 28 : Math.max(2, Math.round((bins[i] * 27) / max))
    paths[bins[i] < 0 ? 2 : i <= pos ? 0 : 1] +=
      'M' + Math.round(i * step) + ' 28v-' + h + 'h' + Math.max(1, Math.floor(step - 1)) + 'v' + h + 'Z'
  }
  if (length) paths[3] = 'M' + Math.round((pos + 0.5) * step) + ' 0v28h2V0Z'
  Array.from($('hist').children).forEach((el, i) => el.setAttribute('d', paths[i]))
}

function status() {
  const { pending, visible, invalidated, lastGap, evicted, end, live, following } = store
  const replay = invalidated || dict?.flags ? 'Protocol trace' : 'Recorded replay'
  const streaming = following && !end && visible && !failed && dict?.flags !== 0
  text($('mode'), !live ? replay : streaming ? 'Live' : 'Buffered')
  let state = dict ? 'Committed' : 'Waiting'
  if (pending) state = visible ? 'Tentative' : 'Awaiting commitment'
  if (end) state = live ? 'Confirmed' : 'Complete'
  if (failed) state = 'Incomplete'
  text($('status'), state)
  $('status').classList.toggle('pending', pending || failed)
  text($('headLabel'), end ? 'Final round' : pending && visible ? 'Tentative head' : 'Latest round')
  text($('head'), fmt(visible ? store.latest : null))
  const notes = []
  if (invalidated) {
    const reason = ['', 'capacity restart', 'execution or readback failure', 'recording failure'][
      invalidated.reason
    ]
    notes.push(`Attempt ${invalidated.attempt} invalidated · ${reason}`)
  }
  if (lastGap && visible) {
    const reason = ['', 'backpressure', 'decimation', 'late join'][lastGap.reason]
    const resumed = store.snapshot && store.snapshot.resume >= lastGap.next
    const check = resumed
      ? 'Digest resumes at snapshot ' + fmt(lastGap.next)
      : 'Digest verification interrupted'
    notes.push(`${fmt(store.missing)} rounds missing · Latest gap ${range(lastGap)} · ${reason} · ${check}`)
  }
  if (evicted && visible) notes.push(fmt(evicted) + ' older entries outside the viewer buffer')
  if (store.skipped && visible) {
    const cuts = store.skipped === 1n ? 'sample cut' : 'sample cuts'
    notes.push(`${fmt(store.skipped)} ${cuts} coalesced · All rounds counted`)
  }
  $('notice').hidden = !notes.length
  text($('notice'), notes.join('  /  '))
  $('endpoint').hidden = !end
  if (!end) return
  text($('resultTitle'), dict.backend ? 'Final state' : 'Synthetic endpoint')
  text($('image'), hash(dict.image_fnv))
  text($('imageBytes'), fmt(dict.image_bytes) + ' B')
  text($('result'), hash(end.result_fnv))
  text($('resultBytes'), fmt(end.result_bytes) + ' B')
  text($('digest'), hash(end.digest))
  text($('cut'), fmt(dict.end) + ' ns')
  text(
    $('total'),
    fmt(end.events_total) +
      (end.events_total === 1n ? ' event' : ' events') +
      ' · ' +
      fmt(end.messages_total) +
      (end.messages_total === 1n ? ' message' : ' messages'),
  )
}

function draw(now) {
  queued = false
  // Schedule first so a UI exception cannot terminate the animation loop.
  tick()
  if (!dirty && !playing) {
    scene.render(now)
    return
  }
  dirty = false
  if (playing && now >= nextAt) {
    store.seek(store.cursor + 1)
    if (store.current?.type === 'gap' || store.cursor === store.length - 1) playing = false
    nextAt = now + 700 / Number($('speed').value)
  }
  if (playing) redraw()
  if (dict !== store.dict) layout(store.dict)
  const current = store.current
  const sampled = current?.type === 'window'
  const r = sampled || current?.type === 'round' ? current : null
  const gap = current?.type === 'gap'
  const width = r ? r.h - r.f : null
  if (sampled) {
    // The scene normalizes intensity by its scale. Give it only the binary
    // service signal on a unit scale. Retain the original WINDOW for all metrics.
    const lights = r.rows.map(({ in_service, wait, paused }) => ({ busy: in_service, wait, paused }))
    scene.update(lights, 1, focus)
  } else if (dict) scene.update(r?.rows, width, focus)
  const rendered = scene.render(now)
  status()
  const samples = local && r ? reduceRows(r.rows, groups) : r?.rows
  text($('round'), gap ? 'Unknown' : sampled ? range(r) : fmt(r?.round))
  for (const id of ['f', 'h', 'events', 'messages']) text($(id), fmt(r?.[id]))
  text($('width'), fmt(width))
  text($('lookahead'), !dict ? '—' : dict.lookahead ? fmt(dict.lookahead) + ' ns' : '∞ · no channels')
  text($('break'), store.breakBefore ? fmt(store.breakBefore) + ' ns frontier gap' : '')
  $('band').style.visibility = r ? 'visible' : 'hidden'
  $('clipped').hidden = !r || width >= dict.lookahead
  const sum = key => (r ? fmt(r.rows.reduce((total, row) => total + row[key], 0)) : '—')
  text($('eventUnit'), r?.events === 1n ? 'event' : 'events')
  text($('messageUnit'), r?.messages === 1n ? 'message' : 'messages')
  if (sampled) {
    const bytes = r.rows.reduce((total, row) => total + row.completed_bytes, 0n)
    text($('completed'), fmt(bytes) + ' B completed')
  } else {
    text($('completed'), '')
    text($('marks'), sum('marks'))
    text($('commands'), sum('xoff') + ' / ' + sum('xon'))
  }
  let message = 'Waiting for a visible round'
  if (failed) message = store.live ? 'Incomplete stream' : 'Incomplete recording'
  if (store.end) message = 'No rounds'
  if (gap) message = 'Unknown history · ' + range(current)
  text($('empty'), r ? '' : message)
  showRows(samples, width)
  $('focus').hidden = !focus
  const idx = focus?.type === 'row' ? focus.index : focus?.row
  const direct = local && focus?.type === 'link'
  const detail = direct ? r?.rows[focus.index] : samples?.[idx]
  const queues = r && focus?.type === 'node' && siteQueues(focus.index, r.rows)
  $('telemetry').hidden = !detail && !queues
  if (queues) text($('telemetry'), queues)
  const where =
    idx != null
      ? direct || groups[idx].length === 1
        ? 'Directed link'
        : sampled ? 'Group sample' : 'Group peak'
      : dict?.placement?.system === 1
        ? $('example').value === 'abilene'
          ? 'Abilene'
          : 'Geographic network'
        : scene.port()
          ? 'Clos fabric'
          : {
              torus: 'Torus',
              dragonfly: 'Dragonfly',
              force: 'Force-directed',
              xyz: 'XYZ placement',
              tiered: 'Tiered network',
            }[$('diagram').dataset.layout] || 'Network'
  text($('context'), where)
  if (detail && sampled) text($('telemetry'), sampleLabel(detail))
  else if (detail)
    text(
      $('telemetry'),
      busyLabel(detail.busy, width) +
        ' busy  ·  ' +
        fmt(detail.wait) +
        ' B waiting  ·  ' +
        detail.marks +
        ' ECN  ·  ' +
        detail.xoff +
        ' / ' +
        detail.xon +
        ' PFC',
    )

  const { length, cursor } = store
  const running = playing || followingFeed()
  $('play').disabled = length < 2 && !running
  $('play').ariaLabel = running ? 'Pause' : 'Play'
  $('icon').setAttribute('d', running ? 'M8 5v14M16 5v14' : 'M6 4 19 12 6 20Z')
  $('prev').disabled = !length || !cursor
  $('next').disabled = cursor >= length - 1
  $('follow').hidden = !store.live || !!store.end || failed || store.following
  $('seek').disabled = length < 2
  $('seek').max = Math.max(0, length - 1)
  $('seek').value = store.visible ? cursor : 0
  const first = store.at(0),
    last = store.at(length - 1)
  text(
    $('extent'),
    length ? 'Rounds ' + fmt(first.round ?? first.first) + ' – ' + fmt(last.round ?? last.next - 1n) : '',
  )
  histogram()
  if (!rendered && dict) {
    dirty = true
    return
  }
  const tag = store.end || r
  if (tag && tag !== lastFrame) window.onVizFrame?.(tag, performance.now())
  lastFrame = tag
}

function load(source, provisional, initial = 0) {
  session?.close()
  $('endpoint').hidden = true
  $('endpoint').open = false
  playing = failed = false
  $('error').hidden = true
  $('error').textContent = ''
  session = connect(source, {
    provisional,
    measured: window.onVizRecord,
    changed(record) {
      if (record.type === 'invalidate') playing = false
      redraw()
    },
    done() {
      if (initial) store.seek(initial)
      redraw()
    },
    error(reason) {
      failed = true
      playing = false
      $('error').textContent =
        source === '/recordings/abilene.dvz' && reason.message.includes('404')
          ? 'Abilene recording unavailable. Open a .dvz file or set DAYS_VIZ_ABILENE.'
          : reason.message
      $('error').hidden = false
      redraw()
    },
  })
  store = session.store
  redraw()
}

function followingFeed() {
  return store.live && store.following && store.length > 0 && !store.end && !failed
}

function move(i) {
  playing = false
  store.seek(i)
  redraw()
}
$('prev').onclick = () => move(store.cursor - 1)
$('next').onclick = () => move(store.cursor + 1)
$('seek').oninput = event => move(Number(event.target.value))
$('follow').onclick = () => {
  playing = false
  store.follow()
  redraw()
}
$('play').onclick = () => {
  if (followingFeed()) return move(store.cursor)
  playing = !playing
  store.seek(playing && store.cursor === store.length - 1 ? 0 : store.cursor)
  nextAt = performance.now() + 700 / Number($('speed').value)
  redraw()
}
$('less').onclick = () => selectPage(rowStart - pageSize)
$('more').onclick = () => selectPage(rowStart + pageSize)
$('detail').onchange = () => {
  layout(dict)
  redraw()
}
$('home').onclick = () => {
  choose(null)
  scene.home()
  redraw()
}
function example(name, initial = 0) {
  if (name === 'live') name = 'clos'
  $('example').value = name
  if (name === 'abilene') load('/recordings/abilene.dvz', false, 62)
  else if (name === 'recorder') load('ws://127.0.0.1:8080', true)
  else if (
    ['clos', 'fat-tree', 'torus', 'dragonfly', 'overlay', 'xyz', 'wan', 'globe', 'globe2000'].includes(name)
  )
    load('ws://' + location.host + '/live/' + name, true)
  else load('/golden/' + name + '.bin', false, initial)
}
$('example').onchange = () => {
  const name = $('example').value
  history.replaceState(null, '', '?demo=' + name)
  example(name)
}
$('open').onclick = () => $('file').click()
$('file').onchange = () => {
  const file = $('file').files[0]
  if (!file) return
  $('example').value = 'custom'
  $('example').selectedOptions[0].textContent = file.name
  load(file)
  $('file').value = ''
}
$('connect').onclick = () => $('source').showModal()
$('cancel').onclick = () => $('source').close()
$('source').querySelector('form').onsubmit = event => {
  event.preventDefault()
  $('source').close()
  $('example').value = 'custom'
  $('example').selectedOptions[0].textContent = new URL($('address').value).host
  load($('address').value, $('provisional').checked)
}
function choose(item, fly = false) {
  focus = item || null
  const type = item?.type,
    i = item?.index
  $('node').value = type === 'node' ? i : ''
  $('route').value = ['route', 'reverse'].includes(type) ? type + ':' + i : ''
  if (item) {
    if (type === 'link' && (!dict.mode || item.row == null))
      item.row = grouped ? groups.findIndex(g => g.includes(i)) : i
    const label =
      type === 'node'
        ? nameOf(i)
        : type === 'row'
          ? (!grouped ? 'Link L' : dict.version === 2 ? 'Group G' : 'Peak G') + dict.links[groups[i][0]].id
          : type === 'link'
            ? 'Link ' +
              dict.links[i].id +
              '   /   ' +
              nameOf(dict.lps[dict.links[i].sender].hw) +
              ' → ' +
              nameOf(dict.links[i].to)
            : $('route').selectedOptions[0].textContent
    const fanout = type === 'node' && scene.device(i)?.fanout
    $('selection').textContent = label + (fanout > 1 ? '  ·  Up to ' + fanout + '× fan-out' : '')
    if (fly) scene.go(item)
  }
  redraw()
}
$('clear').onclick = () => choose(null)
$('node').onchange = e =>
  choose(e.target.value === '' ? null : { type: 'node', index: Number(e.target.value) }, true)
$('route').onchange = e => {
  const [type, index] = e.target.value.split(':')
  choose(type ? { type, index: Number(index) } : null, true)
}
$('tableToggle').onclick = () => {
  $('panel').hidden = !$('panel').hidden
  $('tableToggle').ariaExpanded = String(!$('panel').hidden)
  redraw()
}
$('closeTable').onclick = () => $('tableToggle').click()
$('menu').onclick = () => {
  $('tools').hidden = !$('tools').hidden
  if (!$('tools').hidden) fillHardware()
  $('menu').ariaExpanded = String(!$('tools').hidden)
  redraw()
}
$('closeTools').onclick = () => $('menu').click()
$('pilotToggle').onclick = () => {
  scene.flight.toggle()
  document.activeElement.blur()
}
function flySite(site) {
  if (!site) return
  choose({ type: 'node', index: site.index }, true)
  if (!$('tools').hidden) $('menu').click()
  $('query').value = ''
  document.activeElement.blur()
}
$('dive').onclick = () => {
  const sites = scene.sites
  if (!sites) return choose(scene.port(), true)
  const current = focus?.type === 'node' && sites.find(s => s.index === focus.index)
  const nearest = sites.reduce((best, s) =>
    best.point.distanceToSquared(scene.flight.eye) < s.point.distanceToSquared(scene.flight.eye) ? best : s,
  )
  flySite(current || nearest)
}
$('search').onsubmit = e => {
  e.preventDefault()
  const q = $('query').value.toLowerCase().trim()
  const found = scene.sites.find(s => nameOf(s.index).toLowerCase().includes(q))
  if (found) flySite(found)
  else {
    $('query').setCustomValidity('No matching site')
    $('query').reportValidity()
  }
}
$('query').oninput = () => $('query').setCustomValidity('')
$('guide').onclick = () => {
  document.body.dataset.blocked = 'true'
  $('help').showModal()
}
for (const id of ['source', 'help']) {
  $(id).addEventListener('close', () => {
    document.body.dataset.blocked = 'false'
  })
}
$('fullscreen').onclick = async () => {
  if (document.fullscreenElement) await document.exitFullscreen()
  else await document.documentElement.requestFullscreen()
}
$('flow').onclick = () => {
  const enabled = $('flow').ariaPressed !== 'true'
  $('flow').ariaPressed = String(enabled)
  scene.animate(enabled)
}
$('tour').onclick = () => {
  scene.playTour()
  document.activeElement.blur()
}
$('skip').onclick = () => {
  scene.tour?.skip?.()
  if (!scene.tour?.running) scene.stopTour()
}
$('stopTour').onclick = () => scene.stopTour()
$('tourPause').onclick = () => {
  const tour = scene.tour
  if (!tour?.running) return
  tour.paused = !tour.paused
  $('tourPause').textContent = tour.paused ? 'Resume tour' : 'Pause tour'
  document.activeElement.blur()
}
// A movement key takes over before the flight controller consumes it.
window.addEventListener(
  'keydown',
  event => {
    if (
      scene?.tour?.running &&
      /^(Key[WASDQEV]|Arrow)/.test(event.code) &&
      !event.target.closest('input,select,dialog')
    )
      scene.stopTour()
  },
  true,
)
window.onkeydown = event => {
  if (
    event.defaultPrevented ||
    event.ctrlKey ||
    event.metaKey ||
    event.altKey ||
    $('source').open ||
    $('help').open
  )
    return
  if (event.target.matches('input,select') && event.key !== 'Escape') return
  if (event.code === 'KeyT') $('tour').click()
  if (scene.tour?.running) {
    if (event.code === 'Space') {
      event.preventDefault()
      $('tourPause').click()
      return
    }
    if (event.code === 'KeyN') {
      $('skip').click()
      return
    }
    if (event.code === 'Escape') scene.stopTour()
  }
  if (event.key === '?') $('guide').click()
  if (event.code === 'Tab' && (event.target === document.body || $('tools').hidden)) {
    event.preventDefault()
    $('menu').click()
    if (!$('tools').hidden) $('example').focus()
  }
  if (event.code === 'KeyF') $('fullscreen').click()
  if (event.code === 'KeyH') $('hud').classList.toggle('clean')
  if (event.code === 'KeyR') $('home').click()
  if (event.code === 'KeyV') $('pilotToggle').click()
  if (event.code === 'Escape') {
    if (!$('tools').hidden) $('menu').click()
    else choose(null)
    document.activeElement.blur()
  }
  if (event.code === 'Digit1') $('dive').click()
  if (event.code === 'Digit2' && scene.sites) {
    choose(null)
    scene.region()
  }
  if (event.code === 'Digit2' && scene.port())
    choose({ type: 'node', index: dict.lps[dict.links[scene.port().index].sender].hw }, true)
  if (event.code === 'Digit3') {
    const route = firstForwardRoute(dict?.routes)
    if (route) choose(route, true)
  }
  if (event.target.matches('button')) return
  if (event.code === 'Space') {
    event.preventDefault()
    $('play').click()
  }
  if (scene.flight.mode === 'Fly') return
  if (event.code === 'ArrowLeft') $('prev').click()
  if (event.code === 'ArrowRight') $('next').click()
}
try {
  scene = await createScene($('diagram'), { tick, choose, nameOf, busyLabel })
  const params = new URLSearchParams(location.search)
  if (params.has('source')) {
    $('example').value = 'custom'
    load(params.get('source'), params.get('provisional') !== '0')
  } else example(params.get('demo') || 'live')
} catch (error) {
  $('error').hidden = false
  $('error').textContent = error.message
}
