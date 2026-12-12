import { createServer } from 'node:http'
import { readFile } from 'node:fs/promises'
import { extname } from 'node:path'
import { WebSocketServer } from 'ws'
import { generate, recordStream } from './test/generate.js'

const types = {
  '.html': 'text/html',
  '.js': 'text/javascript',
  '.css': 'text/css',
  '.woff': 'font/woff',
  '.mjs': 'text/javascript',
  '.json': 'application/json',
  '.bin': 'application/octet-stream',
}

export async function serve(port = 0) {
  const server = createServer(async (request, response) => {
    try {
      const path = new URL(request.url, 'http://localhost').pathname
      const file = path === '/' ? '/index.html' : path
      const root = file.startsWith('/golden/') ? '..' : '.'
      const type = types[extname(file)]
      if (!type || !/^\/[a-zA-Z0-9_@./-]+$/.test(file)) throw Error()
      const demo = /^\/examples\/(wan|overlay|torus|dragonfly|clos|abilene|globe|globe2000)\.bin$/.exec(file)
      let data
      if (demo) {
        const topology = demo[1]
        data = Buffer.concat(generate({ topology, rounds: 96 }))
      } else data = await readFile(new URL(root + file, import.meta.url))
      response.writeHead(200, { 'Content-Type': type, 'Cache-Control': 'no-store' }).end(data)
    } catch {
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
    const feed = /^\/live(?:\/(abilene|globe|globe2000))?$/.exec(request.url.split('?')[0])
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
