import { buildAtlas, imagery } from './earth-atlas.js'

const maps = await imagery(new URL(location.href).searchParams.get('quality'))
if (maps) {
  postMessage({ maps }, Object.values(maps))
} else {
  // Send orbit geometry before parsing the finer Natural Earth atlas.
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
}
close()
