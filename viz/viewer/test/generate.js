// Test-only DVIZ v1 producer. All observations and both endpoint strings are synthetic.
import { randomBytes } from 'node:crypto'
import { writeFileSync } from 'node:fs'
import { parseArgs } from 'node:util'

const L = 100 // 64 B at 8 Gb/s plus 36 ns propagation

function fnv(bytes, h = 0xcbf29ce484222325n) {
  for (const byte of bytes) h = BigInt.asUintN(64, (h ^ BigInt(byte)) * 0x100000001b3n)
  return h
}

// All fixture sizes, times and cumulative counts fit the low 64 bits. Buffer.alloc
// supplies the high zero words of u128 fields as well as the reserved padding.
function put(b, offset, value) {
  b.writeBigUInt64LE(BigInt(value), offset)
}

function fingerprint(b, offset, text) {
  const bytes = Buffer.from(text)
  put(b, offset, bytes.length)
  put(b, offset + 8, fnv(bytes))
}

function fabric(gpus) {
  const grouped = gpus > 32
  const leaves = Math.min(gpus, grouped ? 16 : 2)
  const spines = grouped ? 8 : 2
  const links = []
  const bundles = []
  function bundle(count, direction) {
    const members = []
    for (let j = 0; j < count; j++) {
      members.push(links.length)
      links.push(direction(j))
    }
    bundles.push(members)
  }
  const spine = gpus + leaves
  for (let i = 0; i < leaves; i++) {
    const start = Math.floor((i * gpus) / leaves)
    const count = Math.floor(((i + 1) * gpus) / leaves) - start
    const leaf = gpus + i
    bundle(count, j => ({ from: start + j, to: leaf }))
    bundle(count, j => ({ from: leaf, to: start + j }))
    bundle(spines, j => ({ from: leaf, to: spine + j }))
    bundle(spines, j => ({ from: spine + j, to: leaf }))
  }
  const rows = grouped ? bundles : links.map((_, i) => [i])
  return { gpus, leaves, hardware: gpus + leaves + spines, links, rows, grouped }
}

function dictionary(record, net, end) {
  const { gpus, leaves, hardware, links, rows, grouped } = net
  const groupBytes = grouped ? 4 * (rows.length + links.length) : 0
  const b = record(1, 116 + 24 * hardware + 64 * links.length + groupBytes)
  fingerprint(b, 32, `mock-image-${gpus}-${end}`)
  put(b, 48, Math.max(0, end - 1))
  put(b, 56, end)
  put(b, 72, L)
  b.set([1, 1, 1, Number(grouped)], 80)
  b.writeUInt32LE(hardware, 88)
  b.writeUInt32LE(links.length, 92) // One LP per egress, including host injection.
  b.writeUInt32LE(links.length, 96)
  b.writeUInt32LE(grouped ? rows.length : 0, 100)

  let p = 116
  for (let i = 0; i < hardware; i++, p += 24) {
    put(b, p, i)
    if (i < gpus) {
      b[p + 10] = 1
      put(b, p + 16, Math.floor(i / (grouped ? 8 : 4)))
    } else {
      b[p + 8] = 1
      b[p + 9] = i < gpus + leaves ? 1 : 2
    }
  }
  for (const [i, link] of links.entries()) {
    put(b, p, i)
    b.writeUInt32LE(link.from, p + 8)
    p += 16
  }
  for (const [i, link] of links.entries()) {
    put(b, p, i)
    b.writeUInt32LE(i, p + 8)
    b.writeUInt32LE(link.to, p + 12)
    put(b, p + 16, 8_000_000_000)
    put(b, p + 24, 36)
    if (link.from >= gpus) {
      put(b, p + 32, 100_000)
      b[p + 40] = 2
    }
    p += 48
  }
  if (grouped) {
    for (const row of rows) {
      p = b.writeUInt32LE(row.length, p)
      for (const i of row) p = b.writeUInt32LE(i, p)
    }
  }
  return b
}

function seed({ rows, grouped, links }, end) {
  const b = Buffer.alloc(34 + 4 * rows.length + 8 * links.length)
  b.write('DVIZ1')
  put(b, 5, L)
  put(b, 13, end)
  b[29] = Number(grouped)
  let p = b.writeUInt32LE(rows.length, 30)
  for (const row of rows) {
    p = b.writeUInt32LE(row.length, p)
    for (const id of row) p = b.writeBigUInt64LE(BigInt(id), p)
  }
  return fnv(b)
}

// Stagger traffic bursts across directions. Switches mark on egress and send
// commands on controlled ingress. The transmitter sees each command one round later.
function sample(net, i, r) {
  let busy = 0,
    wait = 0,
    marks = 0,
    xoff = 0,
    xon = 0,
    paused = 0
  let payloads = 0
  const row = net.rows[i]
  for (let j = 0; j < row.length; j++) {
    const { from, to } = net.links[row[j]]
    const phase = (r + 13 * i + (j % 8)) % 128
    const load = Math.max(0, L - 2 * Math.abs(phase - 50))
    if (load) payloads++
    busy = Math.max(busy, load)
    wait = Math.max(wait, 1000 * Math.max(0, 12 - Math.abs(phase - 54)))
    if (from >= net.gpus && phase === 49) marks++
    if (to >= net.gpus) {
      if (phase === 52) xoff++
      if (phase === 60) xon++
      if (phase > 52 && phase <= 60) paused |= 1 << (j % 8)
    }
  }
  return { busy, wait, marks, xoff, xon, paused, payloads }
}

function round(record, net, r, prefix) {
  const b = record(2, 88 + 32 * net.rows.length)
  put(b, 32, r)
  put(b, 40, r * L)
  put(b, 48, (r + 1) * L)
  let messages = 0
  for (let i = 0; i < net.rows.length; i++) {
    const row = sample(net, i, r)
    const p = 88 + 32 * i
    put(b, p, row.busy)
    put(b, p + 8, row.wait)
    b.writeUInt32LE(row.marks, p + 16)
    b.writeUInt32LE(row.xoff, p + 20)
    b.writeUInt32LE(row.xon, p + 24)
    b[p + 28] = row.paused
    messages += row.xoff + row.xon + row.payloads
    const s = prefix.rows[i]
    s.busy += row.busy
    s.marks += row.marks
    s.xoff += row.xoff
    s.xon += row.xon
    s.wait = row.wait
    s.paused = row.paused
  }
  const events = net.links.length + 2 * messages
  prefix.events += events
  prefix.messages += messages
  put(b, 64, events)
  put(b, 72, messages)
  let digest = fnv(b.subarray(32, 80), prefix.digest)
  for (let p = 88; p < b.length; p += 32) digest = fnv(b.subarray(p, p + 29), digest)
  put(b, 80, digest)
  prefix.digest = digest
  return b
}

function snapshot(record, next, prefix) {
  const b = record(4, 96 + prefix.rows.length * 80)
  put(b, 32, next)
  put(b, 40, next * L)
  put(b, 56, prefix.events)
  put(b, 72, prefix.messages)
  put(b, 88, prefix.digest)
  for (const [i, s] of prefix.rows.entries()) {
    const p = 96 + i * 80
    put(b, p, s.busy)
    put(b, p + 16, s.wait)
    b[p + 24] = s.paused
    put(b, p + 32, s.marks)
    put(b, p + 48, s.xoff)
    put(b, p + 64, s.xon)
  }
  return b
}

export function generate({ gpus = 8, rounds = 20, provisional = false, retry = false, gap = false } = {}) {
  if (!Number.isInteger(gpus) || gpus < 1 || gpus > 2048) throw RangeError('Expected 1–2048 GPUs')
  if (!Number.isInteger(rounds) || rounds < (retry || gap ? 1 : 0) || rounds > 20_000)
    throw RangeError('Expected up to 20,000 rounds and at least one for retry or loss')
  const net = fabric(gpus)
  const end = rounds * L
  const first = Math.floor(rounds / 3)
  const next = Math.ceil((2 * rounds) / 3)
  const run = randomBytes(8)
  const records = []
  for (let attempt = 0; attempt <= Number(retry); attempt++) {
    const failed = retry && attempt === 0
    function record(tag, size) {
      const b = Buffer.alloc(size)
      b.write('DVIZ')
      b.writeUInt16LE(1, 4)
      b[6] = tag
      b[7] = Number(tag !== 5 && (failed || provisional))
      b.writeUInt32LE(size, 8)
      b.writeUInt32LE(attempt, 12)
      b.set(run, 16)
      put(b, 24, records.length)
      return b
    }
    records.push(dictionary(record, net, end))
    const prefix = {
      digest: seed(net, end),
      events: 0,
      messages: 0,
      rows: net.rows.map(() => ({ busy: 0, marks: 0, xoff: 0, xon: 0 })),
    }
    for (let r = 0; r < (failed ? 1 : rounds); r++) {
      // Advance the digest and totals even when shedding this observation.
      const b = round(record, net, r, prefix)
      if (failed || !gap || r < first || r >= next) records.push(b)
      else if (r + 1 === next) {
        const hole = record(3, 52)
        put(hole, 32, first)
        put(hole, 40, next)
        hole.writeUInt32LE(1, 48)
        records.push(hole)
        records.push(snapshot(record, next, prefix))
      }
    }
    if (failed) {
      const invalidate = record(6, 36)
      invalidate.writeUInt32LE(1, 32)
      records.push(invalidate)
    } else {
      const result = record(5, 96)
      put(result, 32, rounds)
      put(result, 40, prefix.events)
      put(result, 56, prefix.messages)
      put(result, 72, prefix.digest)
      fingerprint(result, 80, `mock-state-${gpus}-${end}`)
      records.push(result)
    }
  }
  return records
}

if (import.meta.main) {
  const { values, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      gpus: { type: 'string', default: '8' },
      rounds: { type: 'string', default: '20' },
      provisional: { type: 'boolean' },
      retry: { type: 'boolean' },
      gap: { type: 'boolean' },
    },
  })
  if (positionals.length !== 1) throw Error('Expected one output file')
  const records = generate({ ...values, gpus: Number(values.gpus), rounds: Number(values.rounds) })
  writeFileSync(positionals[0], Buffer.concat(records))
}
