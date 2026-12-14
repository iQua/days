import test from 'node:test'
import assert from 'node:assert/strict'
import { once } from 'node:events'
import { serve } from '../server.js'
import { qualitySettings, pipeline } from '../rendering.js'
import { DepthStencilFormat, UnsignedInt248Type, SRGBColorSpace, Scene, PerspectiveCamera } from 'three'

test('quality defaults to high and progressively reduces GPU work', () => {
  const high = qualitySettings('high')
  assert.deepEqual(qualitySettings(null), high)
  assert.deepEqual(qualitySettings('constructor'), high)
  const medium = qualitySettings('medium')
  const low = qualitySettings('low')
  assert.ok(high.shadowSize > medium.shadowSize && medium.shadowSize > low.shadowSize)
  assert.ok(high.samples >= 4 && medium.samples < high.samples && !low.samples)
  assert.ok(high.aoPairs > medium.aoPairs && !low.aoPairs)
})

test('consecutive frames use one display target and the same depth and wire stencil', () => {
  const scene = new Scene()
  const frames = []
  let active
  const renderer = {
    getPixelRatio: () => 1,
    getRenderTarget: () => active,
    setRenderTarget(target) {
      active = target
    },
    clear() {},
    render(mesh) {
      if (mesh === scene) frames.push(active)
      else if (!active) assert.equal(mesh.material.uniforms.depth.value, frames.at(-1).depthTexture)
    },
  }
  const effects = pipeline(renderer, scene, new PerspectiveCamera(), qualitySettings('high'))
  effects.resize(1920, 1080)
  effects.setPhysical(true)
  effects.draw()
  effects.draw()
  const [target, next] = frames
  assert.equal(target, next)
  assert.equal(target.width, 1920)
  assert.equal(target.height, 1080)
  assert.equal(target.isXRRenderTarget, true)
  assert.equal(target.texture.colorSpace, SRGBColorSpace)
  assert.equal(target.texture.internalFormat, 'RGBA8')
  assert.equal(target.depthTexture.format, DepthStencilFormat)
  assert.equal(target.depthTexture.type, UnsignedInt248Type)
  assert.equal(target.stencilBuffer, true)
  assert.equal(target.samples, 4)
})

test('uncached optional maps can be probed without a resource error', async () => {
  const server = await serve()
  try {
    const base = 'http://127.0.0.1:' + server.address().port
    assert.equal((await fetch(base + '/hall-cache/missing.bin')).status, 204)
    assert.equal((await fetch(base + '/missing.bin')).status, 404)
  } finally {
    server.close()
    await once(server, 'close')
  }
})
