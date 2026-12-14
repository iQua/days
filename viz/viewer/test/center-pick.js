import assert from 'node:assert/strict'
import { readFile } from 'node:fs/promises'
import { dirname, resolve } from 'node:path'
import { Object3D, Vector2 } from 'three'
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js'
import { MeshoptDecoder } from 'three/addons/libs/meshopt_decoder.module.js'
import { focusFor } from '../fabric.js'
import { network } from '../geometry.js'
import { locators, mount } from '../models.js'
import { pickMesh } from './triangles.js'
import { manifest } from '../server.js'
import { installSites } from '../sites.js'
import { projection } from '../store.js'

async function library() {
  const loader = new GLTFLoader().setMeshoptDecoder(MeshoptDecoder)
  const { models } = JSON.parse(await readFile(manifest))
  for (const model of Object.values(models)) {
    for (const lod of model.lods) {
      const bytes = await readFile(resolve(dirname(manifest), lod.file))
      const { scene } = await loader.parseAsync(
        bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + bytes.length),
        '',
      )
      lod.parts = []
      scene.traverse(m => {
        if (m.isMesh) lod.parts.push(m)
      })
    }
  }
  return models
}

let decoded
export async function screenPick(dict, { plan, fleet, layer }, round) {
  const hardware = mount(layer, await (decoded ??= library()), fleet)
  const sites = plan.sites && installSites(layer, dict, plan, () => new Object3D())
  if (!sites && !plan.pods.length) locators(layer, plan, dict)
  const groups = projection(dict, false)
  const rows = round?.rows
  const span = round ? round.h - round.f : 1n
  const viewport = new Vector2(1440, 900)
  const graphic = network(layer, dict, plan, { viewport: { value: viewport } })
  return ({ camera, eye, target }, item, x, y, dpr) => {
    const active = focusFor(dict, groups, item)
    graphic.highlight(active, item)
    layer.position.copy(eye).negate()
    camera.updateMatrixWorld()
    sites?.(eye, rows, span, active, target)
    hardware(camera, eye, viewport.y, rows, span)
    graphic.update(rows, span, active, 1 / 60, true)
    layer.updateMatrixWorld()
    const ndc = new Vector2((2 * x) / viewport.x - 1, 1 - (2 * y) / viewport.y)
    return pickMesh(layer, camera, ndc, viewport, plan, dpr)
  }
}

export async function centerPick(dict, rig, round) {
  const pick = await screenPick(dict, rig, round)
  return (flight, item) => {
    const actual = pick(flight, item, 720, 450, 1)
    const key = hit => hit && [hit.type, hit.index, !!hit.panel]
    assert.deepEqual(key(actual), key(item))
  }
}
