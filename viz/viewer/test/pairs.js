import { readFile } from 'node:fs/promises'
import { Decoder } from '../decoder.js'
import { recording } from '../server.js'
import { generate } from './generate.js'
import { pulseHost } from './landing-view.js'

export const exhaustiveLimit = 1000

function dictionaries(name, bytes) {
  const records = []
  const decoder = new Decoder(d => {
    if (d.type === 'dict') records.push({ name, dict: d })
    // Keep the displayed counters fixed while comparing identical arrivals.
    // Round 62 of the Scalar recording is the departure witness.
    if (d.type === 'round' && (!records.at(-1).round || d.round === 62n)) records.at(-1).round = d
  })
  decoder.push(bytes)
  decoder.finish()
  for (const record of records) if (records.length > 1) record.name += '-' + record.dict.attempt
  return records
}

export async function* fixtures() {
  if (recording) yield* dictionaries('Scalar Abilene', await readFile(recording))
  yield* dictionaries('pulse-host', await pulseHost())
  for (const name of ['single', 'pulse', 'sentinel', 'geo', 'recovery', 'retry']) {
    yield* dictionaries(name, await readFile(new URL('../../golden/' + name + '.bin', import.meta.url)))
  }
  for (const topology of [
    'abilene',
    'wan',
    'xyz',
    'fat-tree',
    'dragonfly',
    'overlay',
    'globe',
    'globe2000',
    'clos',
    'torus',
  ]) {
    yield* dictionaries(topology, Buffer.concat(generate({ topology, rounds: 1 })))
  }
  for (const [leaves, spines] of [
    [16, 8],
    [16, 29],
    [16, 30],
    [16, 64],
    [64, 64],
  ]) {
    const options = { topology: 'clos', slice: true, leaves, spines, rounds: 1 }
    yield* dictionaries('Clos ' + leaves + '×' + spines, Buffer.concat(generate(options)))
  }
}

// The physical cable, its meter and a group strip are distinct picks.
export function targets(plan) {
  const items = plan.devices.map((_, index) => ({ type: 'node', index }))
  for (const e of plan.edges) {
    if (e.peak) items.push({ type: 'row', index: e.row })
    else items.push({ type: 'link', index: e.index })
    if (e.port || (e.bay && !e.neutral)) items.push({ type: 'link', index: e.index, panel: true })
  }
  return items
}

export function* pairs(items) {
  if (items.length <= exhaustiveLimit) {
    for (const start of items) for (const target of items) yield [start, target]
    return
  }
  let state = 0x618
  function draw() {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0
    return Math.floor((state / 2 ** 32) * items.length)
  }
  const ids = new Set()
  // Include every meter in both roles even on large fabrics.
  for (let i = 0; i < items.length; i++) {
    if (!items[i].panel) continue
    ids.add(i * items.length + draw())
    ids.add(draw() * items.length + i)
  }
  while (ids.size < 2048) ids.add(draw() * items.length + draw())
  for (const id of ids) yield [items[Math.floor(id / items.length)], items[id % items.length]]
}
