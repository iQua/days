import { MathUtils, Matrix4, Mesh, Raycaster, ReplaceStencilOp, Sphere, Vector3 } from 'three'

// Protect visible surfaces from additive wire light at crossings.
// The same mask is used when deciding whether to cast into the light pass.
export function foreground(material) {
  material.stencilWrite = true
  material.stencilRef = 1
  material.stencilZPass = ReplaceStencilOp
  return material
}

// During a LOD transition the two submitted batches use complementary
// screen-door masks. Use the same fragment centre and hash as models.js.
function coverage(ndc, viewport, dpr) {
  const pixel = (x, size) => Math.floor(((x + 1) * size * dpr) / 2) + 0.5
  const fract = x => x - Math.floor(x)
  return fract(52.982 * fract(pixel(ndc.x, viewport.x) * 0.06711056 + pixel(ndc.y, viewport.y) * 0.00583715))
}

// InstancedMesh caches a combined sphere even as the visible instances
// change. Cull per submitted transform, then cast against its triangles.
// This also avoids rebuilding the combined bound on every pointer event.
const primitive = new Mesh()
const instance = new Matrix4(),
  inverse = new Matrix4(),
  sphere = new Sphere()
function instances(mesh, caster, hits) {
  const { geometry, material, matrixWorld } = mesh
  primitive.geometry = geometry
  primitive.material = material
  if (!geometry.boundingSphere) geometry.computeBoundingSphere()
  const local = caster.ray.clone().applyMatrix4(inverse.copy(matrixWorld).invert())
  for (let i = 0; i < mesh.count; i++) {
    mesh.getMatrixAt(i, instance)
    sphere.copy(geometry.boundingSphere).applyMatrix4(instance)
    if (!local.intersectsSphere(sphere)) continue
    primitive.matrixWorld.multiplyMatrices(matrixWorld, instance)
    const offset = hits.length
    primitive.raycast(caster, hits)
    for (let j = offset; j < hits.length; j++) {
      hits[j].object = mesh
      hits[j].instanceId = i
    }
  }
}

export function pickMesh(layer, camera, ndc, viewport, plan, dpr = 1) {
  const caster = new Raycaster()
  caster.setFromCamera(ndc, camera)
  const cosine = caster.ray.direction.dot(camera.getWorldDirection(new Vector3()))
  caster.near = camera.near / cosine
  caster.far = camera.far / cosine
  if (plan.sites) {
    const earth = new Sphere(layer.position, 100)
    const p = caster.ray.intersectSphere(earth, new Vector3())
    if (p) caster.far = Math.min(caster.far, p.distanceTo(caster.ray.origin))
  }
  const mask = coverage(ndc, viewport, dpr)
  const hits = []
  const highlights = []
  let ribbons, locators
  layer.traverseVisible(mesh => {
    if (!mesh.isMesh || mesh.isTroikaText || !mesh.material.visible || !mesh.material.opacity) return
    if (mesh.userData.edges) ribbons = mesh
    if (mesh.userData.locators) locators = mesh
    if (!mesh.material.depthWrite) {
      if (mesh.userData.edge) highlights.push(mesh)
      return
    }
    if (mesh.material.isShaderMaterial) return
    if (mesh.isInstancedMesh) instances(mesh, caster, hits)
    else mesh.raycast(caster, hits)
  })
  function visible(data, point, distance) {
    if (!(distance > caster.near && distance < caster.far)) return false
    if (!data.edge?.geo) return true
    const local = point.clone().sub(layer.position)
    return -layer.position.dot(local) > 100 * local.length()
  }
  let solid, masked
  hits.sort((a, b) => a.distance - b.distance)
  for (const { object, instanceId, point, distance } of hits) {
    const data = object.userData
    if (!visible(data, point, distance)) continue
    if (data.shared) {
      if (mask < object.instanceColor.getX(instanceId) || mask >= object.instanceColor.getY(instanceId))
        continue
    }
    // A solid without an owner still occludes objects behind it.
    const item = data.items?.[instanceId] ?? data.item
    solid = typeof item === 'function' ? item(point.clone().sub(layer.position)) : item
    masked = object.material.stencilZPass === ReplaceStencilOp
    caster.far = distance
    break
  }
  // The locator draw blends over the light pass, testing depth against
  // solid geometry (including the selected cable's physical core).
  const locator = locators && locatorHit(locators, camera, ndc, viewport, dpr, caster.far * cosine)
  if (locator) return locator
  if (solid || masked) return solid
  // The light pass draws only outside the foreground mask. Clip its
  // nearest triangle against the first unowned solid and the planet.
  let light
  for (const { object, point, distance } of caster.intersectObjects(highlights, false)) {
    if (!visible(object.userData, point, distance)) continue
    light = object.userData.item
    caster.far = distance
    break
  }
  return (ribbons && ribbonHit(ribbons, caster, viewport, ndc)) ?? light
}

// Match the view-facing quads in models.js at the physical fragment centre.
// Their colour band and dot share one filled disc's alpha. No depth writes
// means overlapping markers blend in instance order.
function locatorHit(mesh, camera, ndc, viewport, dpr, far) {
  const { radius, fade, focal, bias } = mesh.material.uniforms
  const view = new Matrix4().multiplyMatrices(camera.matrixWorldInverse, mesh.matrixWorld)
  const projection = camera.projectionMatrix
  const pixel = (v, size) => (2 * (Math.floor((v + 1) * size * dpr * 0.5 + 1e-9) + 0.5)) / (size * dpr) - 1
  const x = pixel(ndc.x, viewport.x),
    y = -pixel(-ndc.y, viewport.y)
  const sx = focal.value / (projection.elements[0] * radius.value)
  const sy = focal.value / (projection.elements[5] * radius.value)
  const p = new Vector3()
  for (let i = mesh.count - 1; i >= 0; i--) {
    mesh.getMatrixAt(i, instance)
    p.setFromMatrixPosition(instance).applyMatrix4(view)
    const depth = -p.z
    if (depth <= 0.65 * fade.value || depth - bias.value < camera.near || depth - bias.value > far) continue
    p.applyMatrix4(projection)
    const dx = (x - p.x) * sx,
      dy = (y - p.y) * sy
    if (dx * dx + dy * dy < 0.9 * 0.9) return { type: 'node', index: i }
  }
}

// Cable quads are expanded in the vertex shader. Rebuild their two
// triangles in view space using the submitted endpoints and lane offset.
// Only the visible line core is interactive. Bloom adds no hit surface.
function ribbonHit(mesh, caster, viewport, ndc) {
  const { a, b, state, prop } = mesh.geometry.attributes
  const { GLOBE, DENSE } = mesh.material.defines
  const camera = caster.camera
  const modelView = new Matrix4().multiplyMatrices(camera.matrixWorldInverse, mesh.matrixWorld)
  const ray = caster.ray.clone().applyMatrix4(camera.matrixWorldInverse)
  const sx = 0.5 * viewport.x * camera.projectionMatrix.elements[0]
  const sy = 0.5 * viewport.y * camera.projectionMatrix.elements[5]
  const x = ndc.x * viewport.x * 0.5,
    y = ndc.y * viewport.y * 0.5
  const p = new Vector3(),
    q = new Vector3(),
    point = new Vector3()
  const l0 = new Vector3(),
    l1 = new Vector3(),
    r0 = new Vector3(),
    r1 = new Vector3()
  const taper = GLOBE ? 0.065 : DENSE ? 0.12 : 0
  let best
  for (const edge of mesh.userData.edges) {
    if (state.getY(edge.offset) <= 0) continue
    for (let i = edge.offset; i < edge.offset + edge.points.length - 1; i++) {
      p.fromBufferAttribute(a, i).applyMatrix4(modelView)
      q.fromBufferAttribute(b, i).applyMatrix4(modelView)
      if (p.z >= -0.0001 && q.z >= -0.0001) continue
      if (p.z > -0.0001) p.lerp(q, (p.z + 0.0001) / (p.z - q.z))
      if (q.z > -0.0001) q.lerp(p, (q.z + 0.0001) / (q.z - p.z))
      const x0 = (-p.x * sx) / p.z,
        y0 = (-p.y * sy) / p.z,
        x1 = (-q.x * sx) / q.z,
        y1 = (-q.y * sy) / q.z
      const lane = prop.getZ(i) * 2.1
      const margin = Math.abs(lane) + 3
      if (
        x < Math.min(x0, x1) - margin ||
        x > Math.max(x0, x1) + margin ||
        y < Math.min(y0, y1) - margin ||
        y > Math.max(y0, y1) + margin
      )
        continue
      const len = Math.hypot(x1 - x0, y1 - y0)
      if (!len) continue
      const dx = (x1 - x0) / len,
        dy = (y1 - y0) / len
      const u = state.getX(i)
      const width = edge.neutral ? 0.83 : (edge.peak ? 0.94 : 0.45) + u * 0.55 + (GLOBE ? 0.16 : 0) + 0.5
      function corner(out, v, t, side, end) {
        const offset = side * width + lane * (taper ? MathUtils.smoothstep(Math.min(t, 1 - t), 0, taper) : 1)
        const ext = taper ? 0 : end * 0.42
        return out.set(
          v.x - (v.z * (dx * ext - dy * offset)) / sx,
          v.y - (v.z * (dy * ext + dx * offset)) / sy,
          v.z,
        )
      }
      corner(l0, p, prop.getX(i), -1, -1)
      corner(l1, p, prop.getX(i), 1, -1)
      corner(r0, q, prop.getY(i), -1, 1)
      corner(r1, q, prop.getY(i), 1, 1)
      if (
        !ray.intersectTriangle(l1, l0, r1, false, point) &&
        !ray.intersectTriangle(l0, r0, r1, false, point)
      )
        continue
      const distance = point.length()
      if (distance <= caster.near || distance >= caster.far || (edge.gpu && edge.neutral && -point.z >= 68))
        continue
      if (GLOBE) {
        point.applyMatrix4(camera.matrixWorld).sub(mesh.parent.position)
        if (-mesh.parent.position.dot(point) <= 100 * point.length()) continue
      }
      best = edge.item
      caster.far = distance
    }
  }
  return best
}
