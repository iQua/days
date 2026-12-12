import { check, headerSize, readHeader, readRecord, sampleSize, samplesStart } from './wire.js'
export { ResourceError, WireError } from './wire.js'

const U64 = (1n << 64n) - 1n
const U32 = (1n << 32n) - 1n
const min = (a, b) => (a < b ? a : b)
const rowCount = d => (d.mode ? d.n_groups : d.n_links)

function feed(hash, bytes, start, length) {
  for (let i = start; i < start + length; i++) {
    hash = BigInt.asUintN(64, (hash ^ BigInt(bytes[i])) * 0x100000001b3n)
  }
  return hash
}

export function seed(d) {
  const domain = new TextEncoder().encode('DVIZ1')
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

function path(d, hops, source, target) {
  if (!hops.length) return
  let hw = d.lps[source].hw
  for (const index of hops) {
    const link = d.links[index]
    check(link && d.lps[link.sender].hw === hw, 'BadHop')
    hw = link.to
  }
  check(d.links[hops[0]].sender === source && hw === d.lps[target].hw, 'BadEndpoint')
}

function ordered(rows, key) {
  for (let i = 1; i < rows.length; i++) check(key(rows[i - 1]) < key(rows[i]), 'BadOrder')
}

function dictionary(d) {
  check(d.image_bytes > 0n && d.end <= d.stop + 1n, 'BadImage')
  check(d.time_unit === 1 && d.size_unit === 1 && d.rate_unit === 1, 'BadUnits')
  check(d.backend <= 5, 'BadBackend')
  check(d.mode === Number(d.n_groups > 0), 'BadMode')
  let previous
  for (const hw of d.hardware) {
    check(hw.kind <= 1 && hw.tier <= (hw.kind ? 2 : 0), 'BadHardware')
    check(hw.has_server <= (hw.kind ? 0 : 1) && (hw.has_server || hw.server === 0n), 'BadServer')
    if (previous) {
      check(previous.kind < hw.kind || (previous.kind === hw.kind && previous.id < hw.id), 'BadOrder')
    }
    previous = hw
  }
  ordered(d.lps, lp => lp.id)
  const ranks = new Set()
  for (const lp of d.lps) {
    check(lp.hw < d.n_hw && lp.partition < (d.k || 1), 'BadLP')
    if (d.k) ranks.add(lp.partition)
  }
  check(ranks.size === d.k, 'EmptyPartition')
  ordered(d.links, link => link.id)
  for (const link of d.links) {
    check(link.sender < d.n_lp && link.to < d.n_hw && link.rate > 0n, 'BadLink')
    const sender = d.hardware[d.lps[link.sender].hw]
    check(link.limit_unit <= (sender.kind ? 2 : 0), 'BadLimitUnit')
    check(link.limit_unit === 0 ? link.limit === 0n : link.limit > 0n, 'BadLimit')
  }
  if (d.mode) {
    ordered(d.groups, g => g[0])
    const used = new Uint8Array(d.n_links)
    for (const group of d.groups) {
      ordered(group, index => index)
      for (const index of group) {
        check(used[index] === 0, 'BadMember')
        used[index] = 1
      }
    }
  }
  ordered(d.routes, route => route.flow)
  const routes = new Map()
  for (const route of d.routes) {
    check(route.source < d.n_lp && route.target < d.n_lp, 'BadEndpoint')
    check(route.priority < 8 && route.feedback_priority < 8, 'BadPriority')
    path(d, route.forward, route.source, route.target)
    path(d, route.reverse, route.target, route.source)
    routes.set(route.flow, route)
  }
  ordered(d.stages, stage => stage.flow)
  for (const stage of d.stages) {
    const route = routes.get(stage.flow)
    check(route && stage.role <= 1, 'BadStage')
    if (stage.role === 0) {
      check(stage.algorithm <= 4 && stage.phase <= 3 && stage.step > 0, 'BadCollective')
    } else {
      check(
        !route.nf && !route.nr && !stage.algorithm && !stage.phase && !stage.channel && !stage.step,
        'BadCompute',
      )
    }
  }
}

function partitions(r) {
  if (!r.partitions.length) return
  let events = 0n
  let earliest = null
  let senders = 0n
  for (const p of r.partitions) {
    check(p.valid < 4, 'BadValidity')
    if (p.valid & 1) earliest = earliest === null ? p.local : min(earliest, p.local)
    else check(p.local === 0n, 'AbsentLocal')
    const active = !!(p.valid & 1) && p.local < r.h
    check(active === p.events > 0n, 'BadActivity')
    if (p.valid & 2) {
      check(r.partitions.length > 1 && active && p.sent >= r.h, 'BadSent')
      senders++
    } else check(p.sent === 0n, 'AbsentSent')
    events += p.events
  }
  check(earliest === r.f && events === r.events && senders <= r.messages, 'BadPartitionTotals')
}

function round(d, prefix, r, bytes) {
  check(r.round === prefix.resume && r.round < U64 && r.events > 0n, 'BadRound')
  const expected = d.lookahead ? min(d.end, r.f + d.lookahead) : d.end
  check(r.f >= prefix.prev_h && r.f < r.h && r.h === expected, 'BadHorizon')
  check(d.lookahead || r.messages === 0n, 'NoChannels')
  partitions(r)

  // Canonical projection excludes the stored digest, padding and partitions.
  let digest = feed(prefix.digest, bytes, headerSize, 48)
  const width = r.h - r.f
  for (let i = 0; i < r.rows.length; i++) {
    check(r.rows[i].busy <= width, 'BadBusy')
    digest = feed(digest, bytes, samplesStart + sampleSize * i, 29)
  }
  check(r.digest === digest, 'BadDigest')
  // A u64 count of u64 increments always fits the u128 totals.
  prefix.digest = digest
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

function snapshot(d, prefix, gap, s) {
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
  bound(s.messages_total - prefix.messages_total, q * U64)
  const maxBusy = L ? min(span, q * L) : span
  const maxCommands = q * U32
  for (const [i, row] of s.rows.entries()) {
    const prior = prefix.rows[i]
    bound(row.busy_total - prior.busy_total, maxBusy)
    bound(row.marks_total - prior.marks_total, maxCommands)
    bound(row.xoff_total - prior.xoff_total, maxCommands)
    bound(row.xon_total - prior.xon_total, maxCommands)
  }
  // The application keeps the original snapshot. Later rounds update a private copy.
  return { ...s, rows: s.rows.map(row => ({ ...row })) }
}

function initial(d) {
  const rows = Array.from({ length: rowCount(d) }, () => ({
    busy_total: 0n,
    marks_total: 0n,
    xoff_total: 0n,
    xon_total: 0n,
  }))
  return { resume: 0n, prev_h: 0n, events_total: 0n, messages_total: 0n, digest: seed(d), rows }
}

// A decoder owns one connection or file. The callback gets complete validated
// records, including provisional ones. Publication is a separate store policy.
export class Decoder {
  constructor(onRecord = () => {}) {
    this.onRecord = onRecord
    this.seq = 0n
    this.buffer = new Uint8Array(headerSize)
    this.used = 0
    this.rows = 0
    this.k = 0
  }

  message(bytes) {
    this.push(bytes, true)
  }

  push(bytes, message = false) {
    check(!this.failed, 'FailedStream')
    this.failed = true
    check(bytes instanceof Uint8Array, 'NotBinary')
    if (message) check(!this.used && bytes.length, 'BadMessage')
    let offset = 0
    while (offset < bytes.length) {
      check(!this.ended, 'AfterEnd')
      const target = this.header?.length ?? headerSize
      const take = Math.min(target - this.used, bytes.length - offset)
      if (this.buffer.length < this.used + take) {
        const size = Math.max(this.used + take, this.buffer.length * 2)
        const next = new Uint8Array(Math.min(size, target))
        next.set(this.buffer)
        this.buffer = next
      }
      this.buffer.set(bytes.subarray(offset, offset + take), this.used)
      offset += take
      this.used += take
      if (this.used < target) break
      if (!this.header) {
        this.header = readHeader(this.buffer, this.rows, this.k)
        continue
      }
      const r = readRecord(this.buffer, this.header, this.rows, this.k)
      this.#accept(r)
      check(!this.ended || offset === bytes.length, 'AfterEnd')
      this.onRecord(r)
      this.used = 0
      this.header = null
    }
    if (message) check(!this.used, 'Truncated')
    this.failed = false
  }

  finish() {
    check(!this.failed, 'FailedStream')
    this.failed = true
    check(!this.used, 'Truncated')
    check(!this.gap, 'MissingSnapshot')
    check(this.ended, 'MissingEnd')
    this.failed = false
  }

  #accept(r) {
    const d = this.identity
    const p = this.prefix
    check(r.seq === this.seq && (r.seq < U64 || r.type === 'end'), 'BadSequence')
    this.seq++
    if (!p) {
      check(r.type === 'dict', 'ExpectedDict')
      if (d) {
        check(
          r.attempt > d.attempt &&
            r.run_id === d.run_id &&
            r.image_fnv === d.image_fnv &&
            r.image_bytes === d.image_bytes &&
            r.stop === d.stop &&
            r.end === d.end &&
            r.lookahead === d.lookahead,
          'BadRetry',
        )
      }
      dictionary(r)
      // Retain only scalar identity and clock fields across an invalidation.
      const { attempt, run_id, flags, image_bytes, image_fnv, stop, end, lookahead } = r
      this.identity = { attempt, run_id, flags, image_bytes, image_fnv, stop, end, lookahead }
      this.prefix = initial(r)
      this.rows = rowCount(r)
      this.k = r.k
      return
    }
    check(r.type !== 'dict' && r.run_id === d.run_id && r.attempt === d.attempt, 'BadAttempt')
    check(r.flags === (r.type === 'end' ? 0 : d.flags), 'BadFlags')
    check(!this.gap || r.type === 'snapshot', 'MissingSnapshot')
    switch (r.type) {
      case 'round':
        round(d, p, r, this.buffer)
        break
      case 'gap':
        check(r.first === p.resume && r.next > r.first, 'BadGap')
        check(r.reason >= 1 && r.reason <= (r.first === 0n ? 3 : 2), 'BadGapReason')
        this.gap = { first: r.first, next: r.next }
        break
      case 'snapshot':
        this.prefix = snapshot(d, p, this.gap, r)
        this.gap = null
        break
      case 'invalidate':
        check(r.flags === 1 && r.reason >= 1 && r.reason <= 3, 'BadInvalidation')
        this.prefix = null
        this.rows = this.k = 0
        break
      case 'end':
        check(
          r.rounds === p.resume &&
            r.events_total === p.events_total &&
            r.messages_total === p.messages_total &&
            r.result_bytes > 0n,
          'BadEnd',
        )
        check(r.digest === p.digest, 'BadDigest')
        this.ended = true
        break
    }
  }
}
