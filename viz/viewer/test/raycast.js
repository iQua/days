import { readFileSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import { Box3, Matrix4, Ray, Vector3 } from 'three'
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js'
import { MeshoptDecoder } from 'three/addons/libs/meshopt_decoder.module.js'
import { manifest } from '../server.js'
import { basis } from '../sites.js'

// A rack is hollow. Its GLB batches disconnected solids by material.
// Rejoin each solid across face seams by welding equal vertex positions.
function parts({ index, attributes: { position } }) {
  const vertices = new Map()
  const points = []
  const parent = []
  const ids = []
  for (let i = 0; i < position.count; i++) {
    const p = new Vector3().fromBufferAttribute(position, i)
    const key = p.toArray().join()
    if (!vertices.has(key)) {
      vertices.set(key, points.length)
      parent.push(points.length)
      points.push(p)
    }
    ids.push(vertices.get(key))
  }
  function root(i) {
    while (parent[i] !== i) i = parent[i]
    return i
  }
  for (let i = 0; i < index.count; i += 3) {
    const a = root(ids[index.getX(i)])
    parent[root(ids[index.getX(i + 1)])] = a
    parent[root(ids[index.getX(i + 2)])] = a
  }
  const boxes = new Map()
  points.forEach((p, i) => {
    const id = root(i)
    if (!boxes.has(id)) boxes.set(id, new Box3())
    boxes.get(id).expandByPoint(p)
  })
  return [...boxes.values()]
}

async function rackSolids() {
  const loader = new GLTFLoader().setMeshoptDecoder(MeshoptDecoder)
  const boxes = []
  for (const { file } of JSON.parse(readFileSync(manifest)).models.rack.lods) {
    const bytes = readFileSync(resolve(dirname(manifest), file))
    const { scene } = await loader.parseAsync(
      bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + bytes.length),
      '',
    )
    scene.traverse(o => {
      if (o.isMesh) boxes.push(...parts(o.geometry))
    })
  }
  return boxes
}

// Binary tree of world boxes for broad-phase rejection. The rack parts
// share a second tree in model coordinates, independent of instance count.
function tree(items) {
  const bounds = new Box3()
  for (const item of items) bounds.union(item.bounds)
  if (items.length <= 8) return { bounds, items }
  const { x, y, z } = bounds.getSize(new Vector3())
  const axis = x >= y && x >= z ? 'x' : y >= z ? 'y' : 'z'
  const center = item => item.bounds.min[axis] + item.bounds.max[axis]
  items.sort((a, b) => center(a) - center(b))
  const mid = items.length >> 1
  return { bounds, left: tree(items.slice(0, mid)), right: tree(items.slice(mid)) }
}

const rack = tree((await rackSolids()).map(bounds => ({ bounds })))

function visit(node, ray, span, fn) {
  if (!node.bounds.intersectsBox(span) || !ray.intersectsBox(node.bounds)) return
  if (node.items) {
    for (const item of node.items)
      if (item.bounds.intersectsBox(span) && ray.intersectsBox(item.bounds)) fn(item)
  } else {
    visit(node.left, ray, span, fn)
    visit(node.right, ray, span, fn)
  }
}

// Return the first solid on a finite world-space segment, including the
// selected object's front surface. Test the oriented box in local space.
export function raycast(layer, fleet, models, sites) {
  const items = []
  function add(id, hw, matrix, box) {
    const bounds = box.clone().applyMatrix4(matrix)
    items.push({ id, hw, matrix, box, bounds, inverse: matrix.clone().invert() })
  }
  const boxes = new Map()
  for (const { id, hw, matrix } of fleet) {
    if (!boxes.has(id)) {
      const box = new Box3()
      for (const { bounds } of models[id].lods) {
        box.expandByPoint(new Vector3(...bounds.min))
        box.expandByPoint(new Vector3(...bounds.max))
      }
      boxes.set(id, box)
    }
    add(id, hw, matrix, boxes.get(id))
  }
  // The detailed geographic panels are created lazily in sites.js.
  // Enclose the shell, top trim and socket faces, stopping before the LEDs.
  const panel = new Box3(new Vector3(-0.76, 0.0625, 0.4975), new Vector3(0.76, 0.334, 0.7205))
  for (const { position } of sites ?? []) {
    add('console', null, basis(position).setPosition(...position), panel)
  }
  for (const mesh of layer.children) {
    const { geometry } = mesh
    if (geometry.type === 'PlaneGeometry' || geometry.type === 'TorusGeometry') continue
    geometry.computeBoundingBox()
    for (let i = 0; i < mesh.count; i++) {
      const matrix = new Matrix4()
      mesh.getMatrixAt(i, matrix)
      add(geometry.type, null, matrix, geometry.boundingBox)
    }
  }
  const world = tree(items)
  const ray = new Ray(),
    local = new Ray()
  const span = new Box3(),
    localSpan = new Box3()
  const p = new Vector3()
  return (eye, point) => {
    ray.origin.copy(eye)
    ray.direction.subVectors(point, eye).normalize()
    span.makeEmpty().expandByPoint(eye).expandByPoint(point)
    let nearest = eye.distanceTo(point) + 1e-7
    let first = null
    visit(world, ray, span, ({ id, hw, matrix, inverse, box }) => {
      local.copy(ray).applyMatrix4(inverse)
      function test(bounds) {
        if (bounds.containsPoint(local.origin)) p.copy(local.origin)
        else if (!local.intersectBox(bounds, p)) return
        const distance = p.applyMatrix4(matrix).distanceTo(eye)
        if (distance < nearest) {
          nearest = distance
          first = { id, hw, distance }
        }
      }
      if (id === 'rack') {
        localSpan.makeEmpty().expandByPoint(local.origin).expandByPoint(p.copy(point).applyMatrix4(inverse))
        visit(rack, local, localSpan, part => test(part.bounds))
      } else test(box)
    })
    return first
  }
}
