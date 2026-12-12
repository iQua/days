// DVIZ v1 layout in wire order. Widths are bytes, including explicit padding.
function layout(fields) {
  const size = Object.values(fields).reduce((n, width) => n + width, 0)
  return { fields: Object.entries(fields), size }
}

const header = layout({ magic: 4, version: 2, tag: 1, flags: 1, length: 4, attempt: 4, run_id: 8, seq: 8 })
const tags = [null, 'dict', 'round', 'gap', 'snapshot', 'end', 'invalidate']
const payload = {
  dict: layout({
    image_bytes: 8,
    image_fnv: 8,
    stop: 8,
    end: 16,
    lookahead: 8,
    time_unit: 1,
    size_unit: 1,
    rate_unit: 1,
    mode: 1,
    backend: 1,
    pad: 3,
    n_hw: 4,
    n_lp: 4,
    n_links: 4,
    n_groups: 4,
    n_routes: 4,
    n_stages: 4,
    k: 4,
  }),
  round: layout({ round: 8, f: 8, h: 16, events: 8, messages: 8, digest: 8 }),
  gap: layout({ first: 8, next: 8, reason: 4 }),
  snapshot: layout({ resume: 8, prev_h: 16, events_total: 16, messages_total: 16, digest: 8 }),
  end: layout({ rounds: 8, events_total: 16, messages_total: 16, digest: 8, result_bytes: 8, result_fnv: 8 }),
  invalidate: layout({ reason: 4 }),
}
const hardware = layout({ id: 8, kind: 1, tier: 1, has_server: 1, pad: 5, server: 8 })
const lp = layout({ id: 8, hw: 4, partition: 4 })
const link = layout({ id: 8, sender: 4, to: 4, rate: 8, propagation: 8, limit: 8, limit_unit: 1, pad: 7 })
const route = layout({ flow: 8, source: 4, target: 4, priority: 1, feedback_priority: 1, pad: 2, nf: 4, nr: 4 })
const stage = layout({
  flow: 8,
  op: 8,
  role: 1,
  algorithm: 1,
  phase: 1,
  pad: 1,
  rank: 4,
  channel: 4,
  step: 4,
  stream: 4,
})
const sample = layout({ busy: 8, wait: 8, marks: 4, xoff: 4, xon: 4, paused: 1, pad: 3 })
const partition = layout({ local: 8, sent: 8, events: 8, valid: 1, pad: 7 })
const state = layout({
  busy_total: 16,
  wait: 8,
  paused: 1,
  pad: 7,
  marks_total: 16,
  xoff_total: 16,
  xon_total: 16,
})

export class WireError extends Error {
  constructor(code, message = code) {
    super('DVIZ v1: ' + message)
    this.name = 'WireError'
    this.code = code
  }
}

export class ResourceError extends Error {
  constructor(limit) {
    super('Viewer limit exceeded: ' + limit)
    this.name = 'ResourceError'
  }
}

export function check(valid, code) {
  if (!valid) throw new WireError(code)
}

class Reader {
  constructor(bytes, start = 0) {
    this.view = new DataView(bytes.buffer, bytes.byteOffset, bytes.length)
    this.pos = start
  }

  read(schema) {
    const row = {}
    const view = this.view
    for (const [key, width] of schema.fields) {
      const i = this.pos
      this.pos += width
      if (key === 'pad') {
        for (let j = i; j < this.pos; j++) check(view.getUint8(j) === 0, 'ReservedByte')
      } else if (width === 1) row[key] = view.getUint8(i)
      else if (width === 2) row[key] = view.getUint16(i, true)
      else if (width === 4) row[key] = view.getUint32(i, true)
      else if (width === 8) row[key] = view.getBigUint64(i, true)
      else row[key] = view.getBigUint64(i, true) | (view.getBigUint64(i + 8, true) << 64n)
    }
    return row
  }

  u32() {
    this.pos += 4
    return this.view.getUint32(this.pos - 4, true)
  }

  table(schema, length) {
    return Array.from({ length }, () => this.read(schema))
  }
}

export const headerSize = header.size
export const sampleSize = sample.size
export const samplesStart = header.size + payload.round.size

export function readHeader(bytes, rows, k) {
  const { magic, tag, ...h } = new Reader(bytes).read(header)
  check(magic === 0x5a495644, 'BadMagic')
  check(h.version === 1, 'BadVersion')
  check(tags[tag], 'UnknownTag')
  check(h.flags < 2, 'BadFlags')
  const type = tags[tag]
  let size = header.size + payload[type].size
  if (type === 'round') size += rows * sample.size + k * partition.size
  if (type === 'snapshot') size += rows * state.size
  check(type === 'dict' ? h.length >= size : h.length === size, 'BadLength')
  if (h.length > 16 * 1024 * 1024) throw new ResourceError('16 MiB record')
  return { magic: 'DVIZ', type, ...h }
}

// All count products fit exactly in Number (u32 counts and widths ≤ 80).
// Reserve every fixed table, group member and route header before allocating.
// Only the two ordered route paths have variable unreserved lengths.
function tables(r, d) {
  const directions = d.mode === 1 ? d.n_links : 0
  const fixed =
    d.n_hw * hardware.size +
    d.n_lp * lp.size +
    d.n_links * link.size +
    (d.n_groups + directions) * 4 +
    d.n_routes * route.size +
    d.n_stages * stage.size
  let remaining = d.length - r.pos - fixed
  check(remaining >= 0 && remaining % 4 === 0 && (d.n_routes > 0 || remaining === 0), 'BadCounts')
  if (d.n_hw + d.n_lp + d.n_links + d.n_groups + d.n_routes + d.n_stages > 262144) {
    throw new ResourceError('262144 dictionary entries')
  }
  if (remaining / 4 > 1048576) throw new ResourceError('1048576 route hops')
  d.hardware = r.table(hardware, d.n_hw)
  d.lps = r.table(lp, d.n_lp)
  d.links = r.table(link, d.n_links)
  let members = directions
  d.groups = Array.from({ length: d.n_groups }, () => {
    const length = r.u32()
    check(length > 0 && length <= members, 'BadGroupSize')
    members -= length
    return Array.from({ length }, () => r.u32())
  })
  check(members === 0, 'BadCoverage')
  d.routes = Array.from({ length: d.n_routes }, () => {
    const path = r.read(route)
    remaining -= (path.nf + path.nr) * 4
    check(remaining >= 0, 'BadPathSize')
    path.forward = Array.from({ length: path.nf }, () => r.u32())
    path.reverse = Array.from({ length: path.nr }, () => r.u32())
    return path
  })
  d.stages = r.table(stage, d.n_stages)
}

export function readRecord(bytes, h, rows, k) {
  const r = new Reader(bytes, header.size)
  const record = { ...h, ...r.read(payload[h.type]) }
  if (h.type === 'dict') tables(r, record)
  if (h.type === 'round') {
    record.rows = r.table(sample, rows)
    record.partitions = r.table(partition, k)
  }
  if (h.type === 'snapshot') record.rows = r.table(state, rows)
  check(r.pos === h.length, 'BadLength')
  return record
}
