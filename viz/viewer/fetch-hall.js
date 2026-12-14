// Optional CC0 lighting and floor maps. See hall-credits.md.
import { hash } from 'node:crypto'
import { existsSync } from 'node:fs'
import { mkdir, readFile, rename, writeFile } from 'node:fs/promises'

const root = 'https://dl.polyhaven.org/file/ph-assets'
const floor = `${root}/Textures/jpg/1k/smooth_concrete_floor/smooth_concrete_floor`
const files = [
  [
    'environment',
    `${root}/HDRIs/hdr/1k/empty_warehouse_01_1k.hdr`,
    '9b3d611cadc32c3a0c7e084ce5611c0650293881c4a041e7fa13748fe0dc6451',
  ],
  ['diffuse', `${floor}_diff_1k.jpg`, '079587ae48fb3e2bfb0d0f9209eb75dc26ee30e213403d96377a30f6f6955092'],
  ['normal', `${floor}_nor_gl_1k.jpg`, '588bdbcc16b8dfa2869a2c154c076a419abb8ed83284691c2dffdddfcf20cc0c'],
  ['arm', `${floor}_arm_1k.jpg`, '236d1bb6b8a1fb799adad69369f3133d1e9ce564a59c934d54852a4bde80b691'],
]

const cache = new URL('./hall-cache/', import.meta.url)
await mkdir(cache, { recursive: true })
for (const [name, url, sha256] of files) {
  const file = new URL(name + '.bin', cache)
  if (existsSync(file) && hash('sha256', await readFile(file)) === sha256) {
    console.log('Verified', name)
    continue
  }
  const response = await fetch(url, { signal: AbortSignal.timeout(60000) })
  if (!response.ok) throw Error(`HTTP ${response.status} for ${url}`)
  const bytes = await response.bytes()
  if (hash('sha256', bytes) !== sha256) throw Error(`SHA-256 mismatch for ${url}`)
  const part = new URL(name + '.' + process.pid + '.part', cache)
  await writeFile(part, bytes)
  await rename(part, file)
  console.log('Downloaded and verified', name)
}
