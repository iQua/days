import assert from 'node:assert/strict'
import test from 'node:test'
import * as T from 'three'
import { imagery } from '../earth-atlas.js'
import { atmosphere } from '../atmosphere.js'
import { satellite, sunlight } from '../earth-surface.js'
import { project } from '../layout.js'

function cache(t, missing) {
  const requests = []
  const closed = []
  t.mock.method(globalThis, 'fetch', async path => {
    const layer = path.split('/').pop().split('.')[0]
    requests.push(layer)
    return new Response(layer, { status: layer === missing ? 404 : 200 })
  })
  globalThis.createImageBitmap = async (blob, options) => {
    const name = await blob.text()
    return { name, ...options, close: () => closed.push(name) }
  }
  t.after(() => delete globalThis.createImageBitmap)
  return { requests, closed }
}

test('a cold install only probes the day map before using vector land', async t => {
  const { requests } = cache(t, 'day')
  assert.equal(await imagery('high'), null)
  assert.deepEqual(requests, ['day'])
})

test('a partial cache releases incomplete layers before using vector land', async t => {
  const { requests, closed } = cache(t, 'night')
  assert.equal(await imagery('high'), null)
  assert.deepEqual(closed.sort(), requests.filter(x => x !== 'night').sort())
})

test('lower tiers limit image resolution and skip regional detail', async t => {
  cache(t)
  for (const [quality, width] of [
    ['low', 2048],
    ['medium', 4096],
    ['high', 8192],
    ['invalid', 8192],
  ]) {
    const maps = await imagery(quality)
    assert.equal(maps.day.resizeWidth, width)
    assert.equal(maps.day.resizeHeight, width / 2)
    assert.equal(maps.day.imageOrientation, 'flipY')
    assert.equal(!!maps.region, width === 8192)
    assert.equal(!!maps.height, width !== 2048)
  }
})

test('orbital texture coordinates follow the network and the fixed July sun', async t => {
  const { closed, requests } = cache(t)
  const eye = { value: new T.Vector3(0, 0, 300) }
  const { mesh } = satellite(eye, await imagery('high'))
  const { position, uv } = mesh.geometry.attributes
  for (let i = 1; i < position.count; i += 61) {
    const point = new T.Vector3().fromBufferAttribute(position, i).normalize()
    const expected = new T.Vector3(...project(uv.getY(i) * 180 - 90, uv.getX(i) * 360 - 180)).normalize()
    assert.ok(point.distanceTo(expected) < 1e-6)
  }
  assert.ok(sunlight.distanceTo(new T.Vector3(...project(23.167, -59.126)).normalize()) < 1e-5)
  const { day, night, clouds } = mesh.material.uniforms
  assert.equal(day.value.colorSpace, T.SRGBColorSpace)
  assert.equal(night.value.colorSpace, T.NoColorSpace)
  assert.equal(clouds.value.wrapS, T.RepeatWrapping)
  const disposed = []
  for (const { value } of [day, night, clouds]) value.addEventListener('dispose', () => disposed.push(value))
  mesh.material.dispose()
  assert.equal(disposed.length, 3)
  assert.deepEqual(closed.sort(), requests.sort())
})

test('geographic key light stays aligned with the sun and restores the hall rig on exit', () => {
  const scene = new T.Scene()
  const sky = atmosphere(scene, new T.PerspectiveCamera())
  const key = scene.children.find(o => o.isDirectionalLight)
  const initial = key.position.clone()
  const eye = new T.Vector3(-200, 70, 140)
  sky(eye, true)
  assert.ok(key.position.clone().normalize().distanceTo(sunlight) < 1e-6)
  sky(eye.negate(), true)
  assert.ok(key.position.clone().normalize().distanceTo(sunlight) < 1e-6)
  sky(eye, false)
  assert.deepEqual(key.position, initial)
})

test('geographic hardware reuses HDR lighting only in the globe layout', () => {
  const scene = new T.Scene()
  const sky = atmosphere(scene, new T.PerspectiveCamera())
  const eye = new T.Vector3(0, 0, 200)
  sky(eye, true)
  const environment = scene.environment
  assert.equal(environment.mapping, T.EquirectangularReflectionMapping)
  assert.ok(environment.image.data.some(v => v > 1))
  sky(eye.negate(), true)
  assert.equal(scene.environment, environment)
  sky(eye, false)
  assert.equal(scene.environment, null)
})
