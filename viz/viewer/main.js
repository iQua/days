import { connect } from './source.js'
import { projection, reduceRows, tier } from './store.js'
import { createScene } from './scene.js'

const $ = id => document.getElementById(id)
const numbers = new Intl.NumberFormat('en-US')
const fmt = value => (value == null ? '—' : numbers.format(value))
const hash = value => '0x' + value.toString(16).padStart(16, '0')
const range = gap => '[' + gap.first + ', ' + gap.next + ')'
const backends = ['Synthetic', 'Scalar', 'CPU', 'Metal', 'CUDA', 'Partitioned']
function text(el, value) {
  if (el.textContent !== value) el.textContent = value
}

let session, store, playing, nextAt, queued, failed
let dict, groups, local, grouped, focus, lastFrame
let scene, rowStart
const pageSize = 64
function redraw() {
  if (!queued) requestAnimationFrame(draw)
  queued = true
}

function layout(d) {
  const detail = $('detail')
  if (d !== dict) {
    detail.value = d?.mode ? 'wire' : d?.n_links > 128 ? 'groups' : 'links'
    dict = d
  }
  local = detail.value === 'groups'
  grouped = local || !!d?.mode
  groups = d ? projection(d, local) : []
  detail.disabled = !!d?.mode || !d?.n_links
  const counts = new Map()
  for (const device of d?.hardware || []) {
    const name = tier(device)
    counts.set(name, (counts.get(name) || 0) + 1)
  }
  const plurals = { Leaf: 'Leaves', Switch: 'Switches', Spine: 'Spines', GPU: 'GPUs' }
  $('shape').textContent = [...counts]
    .map(([name, n]) => fmt(n) + ' ' + (n === 1 ? name : plurals[name]))
    .join(' · ')
  $('metadata').textContent = d
    ? `${backends[d.backend]} · Run ${d.run_id} · Attempt ${d.attempt} · ${fmt(d.n_links)} directions`
    : ''
  $('title').textContent = grouped ? 'Group peaks' : 'Directed links'
  $('owner').textContent = grouped ? 'Group' : 'Link'
  $('metric').textContent = grouped ? 'Peak busy' : 'Busy'
  $('description').textContent = grouped
    ? 'Busy time and wait use separate maxima. Counts sum across members. Masks combine paused priorities.'
    : 'ECN marks belong to the outgoing queue. XOFF and XON count commands on the controlled link. Mask shows paused priorities at the sender.'
  selectPage(0)
  scene.build(d, groups)
}

function selectPage(start) {
  rowStart = start
  focus = null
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

function nameOf(index) {
  const hw = dict.hardware[index]
  return tier(hw) + ' ' + hw.id
}

function buildRows() {
  const body = $('rows')
  groups.slice(rowStart, rowStart + pageSize).forEach((members, index) => {
    const i = rowStart + index
    const tr = body.insertRow()
    const head = document.createElement('th')
    const first = dict.links[members[0]]
    head.textContent = (grouped ? 'G' : 'L') + first.id
    const info = document.createElement('small')
    info.textContent =
      members.length === 1
        ? nameOf(dict.lps[first.sender].hw) + ' → ' + nameOf(first.to)
        : fmt(members.length) + ' directions'
    head.append(info)
    tr.append(head)
    for (let col = 0; col < 6; col++) tr.insertCell()
    tr.tabIndex = 0
    tr.title = info.textContent + ' · Select to isolate'
    tr.onclick = () => {
      focus = focus === i ? null : i
      redraw()
    }
    tr.onkeydown = event => {
      if (event.key === 'Enter') tr.click()
    }
  })
}

function showRows(rows, width) {
  const body = $('rows')
  if (!rows?.length) {
    body.replaceChildren()
    $('noRows').textContent = rows ? 'This image has no packet links.' : 'No measurements for this position.'
    $('inspect').textContent = ''
    return
  }
  $('noRows').textContent = ''
  if (!body.rows.length) buildRows()
  for (let index = 0; index < body.rows.length; index++) {
    const i = index + rowStart
    const row = rows[i]
    const tr = body.rows[index]
    tr.classList.toggle('selected', i === focus)
    const cells = tr.cells
    const percent = Math.round((100 * Number(row.busy)) / Number(width))
    const load =
      percent === 0 && row.busy ? '<1%' : percent === 100 && row.busy < width ? '>99%' : percent + '%'
    if (cells[1].textContent !== load) {
      cells[1].textContent = load
      cells[1].style.setProperty('--load', percent + '%')
    }
    text(cells[2], fmt(row.wait))
    const values = [row.marks, row.xoff, row.xon, row.paused]
    values.forEach((v, j) => {
      const cell = cells[j + 3]
      text(cell, j === 3 ? (v ? '0x' + v.toString(16).padStart(2, '0') : '—') : String(v))
      cell.classList.toggle('lit', !!v)
    })
  }
  let note = grouped ? 'Gray branches show possible connections. ' : ''
  if (focus == null) note += 'Select a row to isolate it. Drag the fabric to orbit or scroll to zoom.'
  else {
    const r = rows[focus]
    const priorities = Array.from({ length: 8 }, (_, p) => p).filter(p => r.paused & (1 << p))
    const members = groups[focus]
    const ids = members
      .slice(0, 8)
      .map(i => dict.links[i].id)
      .join(', ')
    const paused = priorities.join(', ') || 'none'
    note =
      `Link IDs ${ids}${members.length > 8 ? '…' : ''} · ${fmt(r.busy)} ns busy · ${fmt(r.wait)} B waiting` +
      ` · Paused priorities ${paused}. Select again to clear.`
  }
  text($('inspect'), note)
}

function history() {
  const { length, cursor } = store
  const canvas = $('hist')
  const w = Math.round(canvas.clientWidth * devicePixelRatio)
  const h = Math.round(canvas.clientHeight * devicePixelRatio)
  if (canvas.width !== w || canvas.height !== h) {
    canvas.width = w
    canvas.height = h
  }
  const ctx = canvas.getContext('2d')
  ctx.clearRect(0, 0, w, h)
  if (!length) return
  let max = 1
  const count = Math.min(w, length)
  const bins = new Float64Array(count)
  for (let i = 0; i < length; i++) {
    const r = store.at(i)
    const bin = Math.floor((i * count) / length)
    if (r.type === 'gap') bins[bin] = -1
    else if (bins[bin] >= 0) {
      bins[bin] = Math.max(bins[bin], Number(r.events))
      max = Math.max(max, bins[bin])
    }
  }
  const step = w / count
  for (let i = 0; i < count; i++) {
    const gap = bins[i] < 0
    ctx.fillStyle = gap ? '#ffc486' : i <= (cursor * count) / length ? '#13877c' : '#94b1c2'
    ctx.fillRect(i * step, h, Math.max(1, step * 0.92), gap ? -h : -Math.max(2, (bins[i] / max) * h))
  }
  ctx.fillStyle = '#ac4108'
  ctx.fillRect(((cursor + 0.5) * w) / length - devicePixelRatio, 0, 2 * devicePixelRatio, h)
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
  if (playing && now >= nextAt) {
    store.seek(store.cursor + 1)
    if (store.current?.type === 'gap' || store.cursor === store.length - 1) playing = false
    nextAt = now + 700 / Number($('speed').value)
  }
  if (playing) redraw()
  if (dict !== store.dict) layout(store.dict)
  status()
  const current = store.current
  const r = current?.type === 'round' ? current : null
  const gap = current?.type === 'gap'
  const width = r ? r.h - r.f : null
  const samples = local && r ? reduceRows(r.rows, groups) : r?.rows
  text($('round'), gap ? 'Unknown' : fmt(r?.round))
  for (const id of ['f', 'h', 'events', 'messages']) text($(id), fmt(r?.[id]))
  text($('width'), fmt(width))
  text($('lookahead'), !dict ? '—' : dict.lookahead ? fmt(dict.lookahead) + ' ns' : '∞ · no channels')
  text($('break'), store.breakBefore ? fmt(store.breakBefore) + ' ns frontier gap' : '')
  $('band').style.visibility = r ? 'visible' : 'hidden'
  $('clipped').hidden = !r || width >= dict.lookahead
  const sum = key => (r ? fmt(r.rows.reduce((total, row) => total + row[key], 0)) : '—')
  text($('eventUnit'), r?.events === 1n ? 'event' : 'events')
  text($('messageUnit'), r?.messages === 1n ? 'message' : 'messages')
  text($('marks'), sum('marks'))
  text($('commands'), sum('xoff') + ' / ' + sum('xon'))
  let message = 'Waiting for a visible round'
  if (failed) message = store.live ? 'Incomplete stream' : 'Incomplete recording'
  if (store.end) message = 'No rounds'
  if (gap) message = 'Unknown history · ' + range(current)
  text($('empty'), r ? '' : message)
  showRows(samples, width)
  if (dict) scene.update(samples, width, focus)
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
  history()
  scene.render()
  const tag = store.end || r
  if (tag && tag !== lastFrame) window.onVizFrame?.(tag, performance.now())
  lastFrame = tag
}

function load(source, provisional, initial = 0) {
  session?.close()
  $('endpoint').hidden = true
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
      $('error').textContent = reason.message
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
  scene.home()
  redraw()
}
$('example').onchange = () => load('/golden/' + $('example').value + '.bin')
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
window.onkeydown = event => {
  if (event.target.matches('input,select,button') || $('source').open) return
  if (event.code === 'Space') {
    event.preventDefault()
    $('play').click()
  }
  if (event.code === 'ArrowLeft') $('prev').click()
  if (event.code === 'ArrowRight') $('next').click()
}
try {
  scene = createScene($('diagram'), $('labels'), redraw)
  const params = new URLSearchParams(location.search)
  if (params.has('source')) {
    $('example').value = 'custom'
    load(params.get('source'), params.get('provisional') !== '0')
  } else load('/golden/pulse.bin', false, 3)
} catch (error) {
  $('error').hidden = false
  $('error').textContent = error.message
}
