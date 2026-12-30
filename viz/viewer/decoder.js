import { addRound, addWindow, checkEnd, feed, initial, snapshot } from './prefix.js'
import { check, gaugeSize, gaugesStart, headerSize, readHeader, readRecord, sampleSize, samplesStart } from './wire.js'
export { seed } from './prefix.js'
export { ResourceError, WireError } from './wire.js'

const U64 = (1n << 64n) - 1n
const min = (a, b) => (a < b ? a : b)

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
  check(d.version === 2 ? (d.backend === 2 || d.backend === 3) && d.k === 0 : d.backend <= 5, 'BadBackend')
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
      const valid = stage.algorithm <= 4 ? stage.phase <= 3 :
        (stage.algorithm === 5 || stage.algorithm === 11) ? stage.phase === 4 || stage.phase === 5 :
          (stage.algorithm === 6 || stage.algorithm === 9) ? stage.phase <= 1 :
            (stage.algorithm === 7 && stage.phase === 0) || (stage.algorithm === 8 && stage.phase === 1) ||
              (stage.algorithm === 10 && stage.phase === 5)
      const chunk = stage.algorithm <= 10 && (stage.phase === 6 || stage.phase === 7) && !stage.channel
      check(chunk || (valid && stage.step > 0), 'BadCollective')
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
  for (const p of r.partitions) {
    check(p.valid < 4, 'BadValidity')
    if (p.valid & 1) earliest = earliest === null ? p.local : min(earliest, p.local)
    else check(p.local === 0n, 'AbsentLocal')
    const active = !!(p.valid & 1) && p.local < r.h
    check(active === p.events > 0n, 'BadActivity')
    if (p.valid & 2) {
      check(r.partitions.length > 1 && active && p.sent >= r.h, 'BadSent')
    } else check(p.sent === 0n, 'AbsentSent')
    events += p.events
  }
  check(earliest === r.f && events === r.events, 'BadPartitionTotals')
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
  addRound(prefix, r)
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
    check(!d || r.version === d.version, 'BadVersion')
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
      // Layout cache identity covers placement and excludes transport headers.
      // Keep this local metadata out of the decoded wire fields.
      Object.defineProperty(r, 'payloadDigest', {
        value: feed(0xcbf29ce484222325n, this.buffer, headerSize, r.length - headerSize),
      })
      // Retain only scalar identity and clock fields across an invalidation.
      const { version, attempt, run_id, flags, image_bytes, image_fnv, stop, end, lookahead, backend } = r
      this.identity = { version, attempt, run_id, flags, image_bytes, image_fnv, stop, end, lookahead, backend }
      this.prefix = initial(r)
      this.rows = this.prefix.rows.length
      this.k = r.k
      return
    }
    check(r.type !== 'dict' && r.run_id === d.run_id && r.attempt === d.attempt, 'BadAttempt')
    check(r.flags === (r.type === 'end' ? 0 : d.flags), 'BadFlags')
    check(!this.gap || r.type === 'snapshot', 'MissingSnapshot')
    switch (r.type) {
      case 'window': {
        // Hash the payload without the digest itself or the six padding bytes per row.
        let digest = feed(p.digest, this.buffer, headerSize, gaugesStart - headerSize - 8)
        for (let i = gaugesStart; i < r.length; i += gaugeSize) {
          digest = feed(digest, this.buffer, i, gaugeSize - 6)
        }
        check(r.digest === digest, 'BadDigest')
        addWindow(d, p, r)
        break
      }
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
        checkEnd(p, r)
        this.ended = true
        break
    }
  }
}
