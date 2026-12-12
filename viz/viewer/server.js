import { createServer } from 'node:http'
import { readFile } from 'node:fs/promises'
import { extname } from 'node:path'

const types = {
  '.html': 'text/html',
  '.js': 'text/javascript',
  '.css': 'text/css',
  '.bin': 'application/octet-stream',
}

export async function serve(port = 0) {
  const server = createServer(async (request, response) => {
    try {
      const path = new URL(request.url, 'http://localhost').pathname
      const file = path === '/' ? '/index.html' : path
      const root = file.startsWith('/golden/') ? '..' : '.'
      const type = types[extname(file)]
      if (!type || !/^\/[a-zA-Z0-9_./-]+$/.test(file)) throw Error()
      const data = await readFile(new URL(root + file, import.meta.url))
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
  console.log('Days viewer at http://127.0.0.1:' + server.address().port)
}
