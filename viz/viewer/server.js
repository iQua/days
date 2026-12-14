import { createServer } from 'node:http'
import { readFile } from 'node:fs/promises'
import { existsSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { extname, join, dirname } from 'node:path'
import { WebSocketServer } from 'ws'
import { generate, recordStream } from './test/generate.js'

// Merged tree first. During independent lane development, the reviewed
// asset package and evidence live in adjacent worktrees, never in viewer/.
const relative = path => fileURLToPath(new URL(path, import.meta.url))
const local = relative('../assets/out/manifest.json')
export const manifest = process.env.DAYS_VIZ_ASSETS
  ? join(process.env.DAYS_VIZ_ASSETS, 'manifest.json')
  : existsSync(local)
    ? local
    : relative('../../../viz-orch/viz/assets/out/manifest.json')
const abilene =
  process.env.DAYS_VIZ_ABILENE ||
  relative('../../../../days-gpu/plans/briefs/viz/reports/real/abilene-scalar.dvz')
export const recording = existsSync(abilene) ? abilene : null

const types = {
  '.glb': 'model/gltf-binary',
  '.dvz': 'application/octet-stream',
  '.html': 'text/html',
  '.js': 'text/javascript',
  '.css': 'text/css',
  '.woff': 'font/woff',
  '.mjs': 'text/javascript',
  '.json': 'application/json',
  '.bin': 'application/octet-stream',
}

const demos = 'clos|fat-tree|torus|dragonfly|wan|overlay|xyz|abilene|globe|globe2000'
const examplePath = new RegExp('^/examples/(' + demos + ')\\.bin$')
const livePath = new RegExp('^/live(?:/(' + demos + '))?$')

export async function serve(port = 0) {
  const server = createServer(async (request, response) => {
    try {
      const path = new URL(request.url, 'http://localhost').pathname
      const file = path === '/' ? '/index.html' : path
      const root = file.startsWith('/golden/') ? '..' : '.'
      const type = types[extname(file)]
      if (!type || !/^\/[a-zA-Z0-9_@./-]+$/.test(file)) throw Error()
      const demo = examplePath.exec(file)
      let data
      if (/^\/models\/(manifest\.json|[a-z-]+-lod[012]\.glb)$/.test(file)) {
        data = await readFile(join(dirname(manifest), file.slice(8)))
      } else if (file === '/recordings/abilene.dvz' && recording) {
        data = await readFile(recording)
      } else if (demo) {
        const topology = demo[1]
        data = Buffer.concat(generate({ topology, rounds: 96 }))
      } else data = await readFile(new URL(root + file, import.meta.url))
      response.writeHead(200, { 'Content-Type': type, 'Cache-Control': 'no-store' }).end(data)
    } catch (error) {
      if (error.code === 'ENOENT' && request.url.startsWith('/hall-cache/')) {
        response.writeHead(204).end()
        return
      }
      response.writeHead(404).end()
    }
  })
  await new Promise((resolve, reject) => server.once('error', reject).listen(port, '127.0.0.1', resolve))
  return server
}

if (import.meta.main) {
  const server = await serve(Number(process.env.PORT || 8079))
  // Each connection starts its own five-minute synthetic attempt. Pace the
  // producer itself so a slow reader cannot accumulate a backlog of rounds.
  const live = new WebSocketServer({ server })
  live.on('connection', (socket, request) => {
    socket.on('error', () => socket.terminate())
    const feed = livePath.exec(request.url.split('?')[0])
    if (!feed) return socket.close(1008, 'Unknown feed')
    const topology = feed[1] ?? 'clos'
    const records = recordStream({ topology, slice: topology === 'clos', rounds: 15000, provisional: true })
    socket.send(records.next().value)
    const timer = setInterval(() => {
      if (socket.readyState !== socket.OPEN || socket.bufferedAmount) return
      const { value, done } = records.next()
      if (done) socket.close()
      else socket.send(value)
    }, 20)
    socket.once('close', () => clearInterval(timer))
  })
  console.log('Days viewer at http://127.0.0.1:' + server.address().port)
}
