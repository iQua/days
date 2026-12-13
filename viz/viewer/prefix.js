import { check } from './wire.js'

const U64 = (1n << 64n) - 1n
const U32 = (1n << 32n) - 1n
const min = (a, b) => (a < b ? a : b)

const rowCount = d => (d.mode ? d.n_groups : d.n_links)

export function feed(hash, bytes, start, length) {
  for (let i = start; i < start + length; i++) {
    hash = BigInt.asUintN(64, (hash ^ BigInt(bytes[i])) * 0x100000001b3n)
  }
  return hash
}

export function seed(d) {
  const domain = new TextEncoder().encode(d.version === 2 ? 'DVIZ2' : 'DVIZ1')
  let hash = feed(0xcbf29ce484222325n, domain, 0, domain.length)
  const bytes = new Uint8Array(16)
  function add(value, width) {
    let x = BigInt(value)
    for (let i = 0; i < width; i++, x >>= 8n) bytes[i] = Number(x & 255n)
    hash = feed(hash, bytes, 0, width)
  }
  add(d.lookahead, 8)
  add(d.end, 16)
  add(d.mode, 1)
  add(rowCount(d), 4)
  if (d.mode) {
    for (const group of d.groups) {
      add(group.length, 4)
      for (const index of group) add(d.links[index].id, 8)
    }
  } else {
    for (const link of d.links) {
      add(1, 4)
      add(link.id, 8)
    }
  }
  return hash
}

// Resolve limits once per attempt. A single packet-count or unbounded
// member means a group's maximum waiting bytes has no known upper bound.
function byteLimits(d) {
  if (!d.mode) return d.links.map(link => (link.limit_unit === 2 ? link.limit : null))
  return d.groups.map(group => {
    let max = 0n
    for (const i of group) {
      const link = d.links[i]
      if (link.limit_unit !== 2) return null
      if (link.limit > max) max = link.limit
    }
    return max
  })
}

function checkWait(limit, wait) {
  check(limit === null || wait <= limit, 'BadWait')
}

// Each consumer keeps its own prefix across history eviction. Validate
// cross-field bounds before mutating it or publishing the new position.
export function initial(d) {
  const limits = byteLimits(d)
  const rows = limits.map(() =>
    d.version === 2
      ? { completed_bytes: 0n }
      : { busy_total: 0n, marks_total: 0n, xoff_total: 0n, xon_total: 0n },
  )
  return { resume: 0n, prev_h: 0n, events_total: 0n, messages_total: 0n, digest: seed(d), rows, limits }
}

export function addRound(prefix, r) {
  check(r.rows.length === prefix.rows.length, 'BadCounts')
  let senders = 0n
  for (const p of r.partitions) if (p.valid & 2) senders++
  check(senders <= r.messages, 'BadPartitionTotals')

  let commands = 0n
  for (let i = 0; i < r.rows.length; i++) {
    const row = r.rows[i]
    checkWait(prefix.limits[i], row.wait)
    commands += BigInt(row.xoff) + BigInt(row.xon)
  }
  check(commands <= r.messages, 'BadCommands')

  // A u64 count of u64 increments always fits the u128 totals.
  prefix.digest = r.digest
  prefix.resume++
  prefix.prev_h = r.h
  prefix.events_total += r.events
  prefix.messages_total += r.messages
  for (let i = 0; i < r.rows.length; i++) {
    const row = r.rows[i]
    const total = prefix.rows[i]
    total.wait = row.wait
    total.paused = row.paused
    total.busy_total += row.busy
    total.marks_total += BigInt(row.marks)
    total.xoff_total += BigInt(row.xoff)
    total.xon_total += BigInt(row.xon)
  }
}

// WINDOW totals cover every round, even when the writer coalesced scheduled cuts.
export function addWindow(d, p, r) {
  const span = r.next - r.first
  check(
    r.first === p.resume && span > 0n && (d.backend !== 2 || r.first !== 0n || span === 1n),
    'BadWindow',
  )
  check(r.f >= p.prev_h && r.f < r.h && r.h <= d.end, 'BadHorizon')
  const last = r.f + (span - 1n) * d.lookahead
  const earliest = min(d.end, last + d.lookahead)
  check(
    d.lookahead === 0n
      ? span === 1n && r.h === d.end && r.messages === 0n
      : last < d.end && r.h >= earliest && (span > 1n || r.h === earliest),
    'BadHorizon',
  )
  check(r.events >= span && r.skipped < span && r.rows.length === p.rows.length, 'BadCounts')
  const max = (1n << 128n) - 1n
  check(r.events + p.events_total <= max && r.messages + p.messages_total <= max, 'BadTotals')
  for (const [i, row] of r.rows.entries()) {
    check(row.in_service <= 1, 'BadService')
    if (p.limits[i] !== U64) checkWait(p.limits[i], row.wait)
    check(row.completed_bytes + p.rows[i].completed_bytes <= max, 'BadTotals')
  }
  p.digest = r.digest
  p.resume = r.next
  p.prev_h = r.h
  p.events_total += r.events
  p.messages_total += r.messages
  for (const [i, row] of r.rows.entries()) p.rows[i].completed_bytes += row.completed_bytes
}

export function snapshot(d, prefix, gap, s) {
  check(s.rows.length === prefix.rows.length, 'BadCounts')
  check(s.resume > 0n && s.resume === (gap ? gap.next : prefix.resume), 'BadResume')
  if (!gap) {
    check(
      s.prev_h === prefix.prev_h &&
        s.events_total === prefix.events_total &&
        s.messages_total === prefix.messages_total &&
        s.digest === prefix.digest,
      'BadSnapshot',
    )
    for (const [i, row] of s.rows.entries()) {
      for (const field in row) check(row[field] === prefix.rows[i][field], 'BadSnapshotRow')
    }
    return prefix
  }

  // A received anchor is bounded, never a proof of the skipped deltas.
  const q = gap.next - gap.first
  const span = s.prev_h - prefix.prev_h
  const L = d.lookahead
  check(s.prev_h <= d.end && span >= q, 'BadSpan')
  if (L) {
    check(span >= (q - 1n) * L + (s.prev_h === d.end ? 1n : L), 'BadSpan')
  } else {
    check(q === 1n && gap.first === 0n && s.prev_h === d.end && s.messages_total === 0n, 'NoChannels')
  }
  function bound(delta, maximum, minimum = 0n) {
    check(delta >= minimum && delta <= maximum, 'BadDelta')
  }
  bound(s.events_total - prefix.events_total, q * U64, q)
  const messages = s.messages_total - prefix.messages_total
  bound(messages, q * U64)
  const maxBusy = L ? min(span, q * L) : span
  const maxCommands = q * U32
  let commands = 0n
  for (const [i, row] of s.rows.entries()) {
    checkWait(prefix.limits[i], row.wait)
    const prior = prefix.rows[i]
    bound(row.busy_total - prior.busy_total, maxBusy)
    bound(row.marks_total - prior.marks_total, maxCommands)
    const off = row.xoff_total - prior.xoff_total
    const on = row.xon_total - prior.xon_total
    bound(off, maxCommands)
    bound(on, maxCommands)
    commands += off + on
  }
  check(commands <= messages, 'BadCommands')
  // The application keeps the original snapshot. Later rounds update a private copy.
  return { ...s, limits: prefix.limits, rows: s.rows.map(row => ({ ...row })) }
}

export function checkEnd(p, r) {
  check(
    r.rounds === p.resume &&
      r.events_total === p.events_total &&
      r.messages_total === p.messages_total &&
      r.result_bytes > 0n,
    'BadEnd',
  )
  check(r.digest === p.digest, 'BadDigest')
}
