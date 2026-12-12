// Only topology, link attributes and placement come from OV. The generator
// supplies synthetic traffic and ECN/PFC. See geo-import.py for provenance.
import { readFileSync } from 'node:fs'
import { gunzipSync } from 'node:zlib'

let fixtures

function regionRows(links, nodes) {
  const groups = new Map()
  for (const [i, link] of links.entries()) {
    // Equal-area cells by sending site. Keep each selected direction alone.
    const { lat, lon } = nodes[link.from]
    const y = Math.floor(4 * (1 + Math.sin((Math.PI * lat) / 180)))
    const x = Math.floor((16 * (lon + 180)) / 360)
    const key = link.detail ? -i - 1 : 16 * y + x
    if (!groups.has(key)) groups.set(key, [])
    groups.get(key).push(i)
  }
  return [...groups.values()]
}

export function geographic(id) {
  fixtures ??= JSON.parse(gunzipSync(readFileSync(new URL('geo-ov.json.gz', import.meta.url))))
  const { sites, edges, access } = fixtures[id]
  const routers = sites.map(([name, lat, lon]) => ({ name, lat, lon }))
  const hosts = access ? sites.length : 0
  const nodes = access ? [...routers, ...routers] : routers
  const grouped = id !== 'abilene'
  const detail = new Set()
  if (grouped) {
    // 16 regional and 16 long-haul circuits, measured in both directions.
    for (const rate of [100_000_000, 50_000_000]) {
      const circuits = edges.filter(e => e[3] === rate)
      for (let i = 0; i < 16; i++) detail.add(circuits[Math.floor((i * circuits.length) / 16)])
    }
  }
  const links = []
  function pair(a, b, propagation, rate, detail = false) {
    links.push({ from: a, to: b, propagation, rate, detail }, { from: b, to: a, propagation, rate, detail })
  }
  for (let i = 0; i < hosts; i++) pair(i, i + hosts, ...access)
  for (const e of edges) pair(e[0] + hosts, e[1] + hosts, e[2], e[3], detail.has(e))
  // Days assigns dense LinkIds in (source kind, ID, target kind, ID) order.
  links.sort((a, b) => a.from - b.from || a.to - b.to)
  const lookahead = Math.min(...links.map(l => l.propagation + Math.ceil(8e9 / l.rate)))
  for (const link of links) link.delay = Math.ceil(link.propagation / lookahead)
  const net = {
    id,
    hardware: nodes.length,
    gpus: hosts,
    links,
    lookahead,
    grouped,
    portSamples: true,
    ids: nodes.map((_, i) => i % sites.length),
    placement: { system: 1, nodes },
    rows: grouped ? regionRows(links, nodes) : links.map((_, i) => [i]),
  }
  if (id === 'abilene') {
    // Seattle to New York, including the two host attachments.
    const path = [3, ...[3, 6, 7, 10, 1, 0].map(i => i + hosts), 0]
    const hops = path => path.slice(1).map((to, i) => links.findIndex(l => l.from === path[i] && l.to === to))
    net.route = { forward: hops(path), reverse: hops(path.toReversed()) }
  }
  return net
}
