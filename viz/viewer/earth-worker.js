import { buildAtlas } from './earth-atlas.js'

// Send orbit geometry first. Parsing and triangulating the 10m atlas never
// occupies the animation thread, and the typed arrays transfer without copies.
for (const scale of [110, 10]) {
  const response = await fetch('./node_modules/world-atlas/countries-' + scale + 'm.json')
  if (!response.ok) throw Error('Could not load Natural Earth at 1:' + scale + 'm')
  const tiles = buildAtlas(await response.json(), scale === 10)
  const buffers = []
  for (const { land, coast, border } of tiles) {
    for (const b of [land, coast, border]) buffers.push(b.xyz.buffer, b.indices.buffer)
  }
  postMessage({ scale, tiles }, buffers)
}
close()
