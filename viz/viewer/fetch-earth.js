// Run with node fetch-earth.js after npm ci. See earth-credits.md.
import { execFileSync } from 'node:child_process'
import { hash } from 'node:crypto'
import { copyFile, mkdir, readFile, writeFile } from 'node:fs/promises'
import { fileURLToPath } from 'node:url'
import { chromium } from 'playwright-core'
import { feature } from 'topojson-client'

const nasa = 'https://assets.science.nasa.gov/content/dam/science/esd/eo/images/'
const july = nasa + 'bmng/bmng-base/july/world.200407.3x21600x'
const sources = {
  day: [july + '10800.jpg', 'dea8b4dc8a4f93f5f8bce0c8c85a508a178e7901e9ed8e6bf86e6ce7ef6d61e2'],
  A1: [july + '21600.A1.jpg', '045bdba424fb4ab5a385b6282fe36d1ee43ceb336630bc9d1197db8d08038456'],
  B1: [july + '21600.B1.jpg', '4fe552a037a000ff778df08900f185e491534f2b2a8f1779a85512f3ac8fd625'],
  night: [
    nasa + 'imagerecords/144000/144897/BlackMarble_2016_3km_gray.jpg',
    '3fbc8aae3529dc1ebfcf3aa9361bd3dfc11d19950a6af6d8ed2df61bd8b0134d',
  ],
  height: [
    nasa + 'bmng/topography/gebco_08_rev_elev_21600x10800.jpg',
    'aeecb1d0ae367f836e95f5fec8edcacf37df423f07f9ecaa1739debab8985b58',
  ],
  clouds: [
    'https://github.com/matteason/daily-cloud-maps/releases/download/2022-07-27/8192x4096-clouds.jpg',
    '2e96fb59c162d0caa2fb5bf122f38fc9c18619a7b8d3a2a5c7bd7893d750090a',
  ],
}

const cache = name => new URL('./earth-cache/' + name, import.meta.url)
await mkdir(cache('raw/'), { recursive: true })
for (const [name, [url, expected]] of Object.entries(sources)) {
  const file = cache('raw/' + name + '.jpg')
  const data = await readFile(file).catch(error => {
    if (error.code !== 'ENOENT') throw error
  })
  if (data && hash('sha256', data) === expected) continue
  console.log('Downloading', url)
  const bytes = execFileSync('curl', ['-fsSL', '--retry', '2', url], { maxBuffer: 64 * 1024 ** 2 })
  if (hash('sha256', bytes) !== expected) throw Error('SHA-256 mismatch for ' + url)
  await writeFile(file, bytes)
}

// Reuse the viewer's Chrome for image processing. Keep the original 21,600 px
// maps out of WebGL and bound runtime memory even on integrated GPUs.
const browser = await chromium.launch({ channel: 'chrome' })
try {
  const page = await browser.newPage()
  await page.route('http://earth.test/**', route => {
    const name = new URL(route.request().url()).pathname.slice(1)
    if (!name) return route.fulfill({ contentType: 'text/html', body: '<!doctype html>' })
    if (!Object.hasOwn(sources, name)) return route.abort()
    return route.fulfill({ path: fileURLToPath(cache('raw/' + name + '.jpg')) })
  })
  await page.goto('http://earth.test/')
  const atlas = JSON.parse(await readFile(new URL('./node_modules/world-atlas/land-10m.json', import.meta.url)))
  const land = feature(atlas, atlas.objects.land).features[0].geometry.coordinates
  for (const name of ['day', 'night', 'height', 'mask', 'region']) {
    console.log('Preparing', name)
    const encoded = await page.evaluate(render, { name, land: name === 'mask' ? land : null })
    await writeFile(cache(name + '.bin'), Buffer.from(encoded.split(',')[1], 'base64'))
  }
  await copyFile(cache('raw/clouds.jpg'), cache('clouds.bin'))
} finally {
  await browser.close()
}

async function render({ name, land }) {
  const canvas = document.createElement('canvas')
  const w = land || name === 'height' ? 4096 : 8192
  canvas.width = w
  canvas.height = w / 2
  const ctx = canvas.getContext('2d', { alpha: false })
  ctx.imageSmoothingQuality = 'high'
  async function draw(src, ...rect) {
    const image = new Image()
    image.src = src
    await image.decode()
    ctx.drawImage(image, ...rect)
  }
  if (land) {
    // Unwrap across the date line and close Antarctica via the South Pole.
    const path = new Path2D()
    for (const rings of land) {
      for (const ring of rings) {
        const start = ring[0][0]
        let x = start
        path.moveTo(x, ring[0][1])
        for (const [lon, lat] of ring) {
          x = lon + 360 * Math.round((x - lon) / 360)
          path.lineTo(x, lat)
        }
        if (Math.abs(x - start) > 180) {
          path.lineTo(x, -90)
          path.lineTo(start, -90)
        }
        path.closePath()
      }
    }
    ctx.fillStyle = 'white'
    for (const copy of [-1, 0, 1]) {
      ctx.setTransform(w / 360, 0, 0, -w / 360, w * (0.5 + copy), w / 4)
      ctx.fill(path, 'evenodd')
    }
    return canvas.toDataURL()
  }
  if (name === 'region') {
    // 130°W to 66°W, 22°N to 54°N. Tiles meet at 90°W (240 source px/degree).
    await draw('A1', 12000, 8640, 9600, 7680, 0, 0, 5120, 4096)
    await draw('B1', 0, 8640, 5760, 7680, 5120, 0, 3072, 4096)
  } else await draw(name, 0, 0, w, w / 2)
  return canvas.toDataURL('image/jpeg', 0.96)
}
