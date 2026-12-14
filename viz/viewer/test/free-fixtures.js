import assert from 'node:assert/strict'
import { readFile } from 'node:fs/promises'
import { encodePlacement, generate } from './generate.js'
import { pulseHost } from './landing-view.js'

export function clos49() {
  return Buffer.concat(
    generate({ topology: 'clos', slice: true, leaves: 49, spines: 8, gpusPerLeaf: 40, rounds: 1 }),
  )
}

export function pulseGeo() {
  return pulseHost([0, 17, 0, 17])
}

export function pulseXYZ() {
  return xyzPulse([
    { name: 'H0', x: 0, y: 0, z: 3 },
    { name: 'H1', x: -10, y: -1, z: -3 },
    { name: 'R0', x: -6, y: 1, z: 0 },
    { name: 'R1', x: 10, y: 1, z: -3 },
  ])
}

export function stacked() {
  return xyzPulse([
    { name: 'H0', x: 0, y: 1, z: 0 },
    { name: 'H1', x: -100, y: 0, z: 0 },
    { name: 'R0', x: 0, y: -1, z: 0 },
    { name: 'R1', x: 100, y: 0, z: 0 },
  ])
}

async function xyzPulse(nodes) {
  const pulse = await readFile(new URL('../../golden/pulse.bin', import.meta.url))
  const xyz = encodePlacement({ system: 2, nodes })
  assert.equal(pulse.readUInt32LE(8), 648)
  const bytes = Buffer.concat([pulse.subarray(0, 648), xyz, pulse.subarray(648)])
  bytes.writeUInt32LE(648 + xyz.length, 8)
  assert.equal(bytes.readUInt32LE(8), 758)
  return bytes
}
