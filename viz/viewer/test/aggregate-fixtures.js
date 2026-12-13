import { readFileSync } from 'node:fs'
import { Decoder } from '../decoder.js'
import { feed, seed } from '../prefix.js'
import { reduceRows } from '../store.js'
import { encodePlacement, generate } from './generate.js'

export function retryXYZ() {
  const bytes = readFileSync(new URL('../../golden/retry.bin', import.meta.url))
  const nodes = [
    [-10, 0],
    [4, 0],
    [0, 0],
    [6, 0.65],
  ].map(([x, y], i) => ({ name: 'c' + i, x, y, z: 0 }))
  const placement = encodePlacement({ system: 2, nodes })
  const parts = []
  for (let p = 0; p < bytes.length;) {
    const length = bytes.readUInt32LE(p + 8)
    parts.push(bytes.subarray(p, p + length))
    if (bytes[p + 6] === 1) {
      bytes.writeUInt32LE(length + placement.length, p + 8)
      parts.push(placement)
    }
    p += length
  }
  return Buffer.concat(parts)
}

export function torusGroups() {
  const [dict, round, end] = generate({ topology: 'torus', rounds: 1 })
  const records = []
  const decoder = new Decoder(r => records.push(r))
  decoder.push(Buffer.concat([dict, round, end]))
  decoder.finish()
  const [d, r] = records
  const groups = Array.from({ length: 6 }, () => [])
  const swapped = [0, 1, 3, 2, 4, 5]
  for (let i = 0; i < d.n_links; i++) {
    const g = i % 6
    groups[i < 150 ? g : swapped[g]].push(i)
  }

  // Insert the groups after the link table and before the original route.
  const offset = 116 + 24 * d.n_hw + 16 * d.n_lp + 48 * d.n_links
  const table = Buffer.alloc(4 * (groups.length + d.n_links))
  let p = 0
  for (const group of groups) {
    p = table.writeUInt32LE(group.length, p)
    for (const i of group) p = table.writeUInt32LE(i, p)
  }
  dict.writeUInt32LE(dict.length + table.length, 8)
  dict[83] = 1
  dict.writeUInt32LE(groups.length, 100)

  const rows = reduceRows(r.rows, groups)
  const frame = round.subarray(0, 88 + 32 * rows.length)
  frame.writeUInt32LE(frame.length, 8)
  const initial = seed({ ...d, mode: 1, n_groups: groups.length, groups })
  let digest = feed(initial, frame, 32, 48)
  for (const [i, row] of rows.entries()) {
    const start = 88 + 32 * i
    frame.writeBigUInt64LE(row.busy, start)
    frame.writeBigUInt64LE(row.wait, start + 8)
    frame.writeUInt32LE(row.marks, start + 16)
    frame.writeUInt32LE(row.xoff, start + 20)
    frame.writeUInt32LE(row.xon, start + 24)
    frame[start + 28] = row.paused
    digest = feed(digest, frame, start, 29)
  }
  frame.writeBigUInt64LE(digest, 80)
  end.writeBigUInt64LE(digest, 72)
  return Buffer.concat([dict.subarray(0, offset), table, dict.subarray(offset), frame, end])
}
