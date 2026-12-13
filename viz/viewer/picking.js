import {
  CustomBlending,
  MaxEquation,
  OneFactor,
  NoBlending,
  ReplaceStencilOp,
  Vector2,
  WebGLRenderTarget,
} from 'three'

// Protect visible surfaces from additive wire light at crossings.
export function foreground(material) {
  material.stencilWrite = true
  material.stencilRef = 1
  material.stencilZPass = ReplaceStencilOp
  return material
}

// Both passes discard fragments below one level of the display buffer.
export const cutoff = 'if (gl_FragColor.a < 1.0 / 255.0) discard;'

// Keep the submitted vertex transforms, log depth, stencil operations,
// clipping and fragment discards. Only replace the final colour. Each draw
// has a contiguous range of IDs, including unowned occluding instances.
function idMaterial(source, origin, peak, measure = false) {
  const material = source.clone()
  material.userData.sourceId = source.id
  const base = { value: 0 }
  if (source.isShaderMaterial) {
    material.uniforms = { ...source.uniforms }
    material.defines.PICK_PASS = 1
  }
  material.blending = NoBlending
  // At an additive crossing there is no last opaque writer. Measure
  // the strongest filament that passes the scene depth and stencil tests.
  if (measure) {
    material.blending = CustomBlending
    material.blendEquation = MaxEquation
    material.blendSrc = material.blendDst = OneFactor
  }
  material.customProgramCacheKey = () => `id:${!!peak}:${measure}:` + source.customProgramCacheKey()
  material.onBeforeCompile = (shader, renderer) => {
    source.onBeforeCompile(shader, renderer)
    shader.uniforms.pickBase = base
    shader.uniforms.pickOrigin = origin
    if (peak && !measure) shader.uniforms.peak = { value: peak }
    const strength = peak
      ? `
      vec3 rgb = line.z < 0. ? gl_FragColor.rgb : sRGBTransferOETF(gl_FragColor).rgb;
      float strength = max(max(rgb.r, rgb.g), rgb.b) * min(gl_FragColor.a, 1.);
      ${
        measure
          ? 'gl_FragColor = vec4(strength); return;'
          : 'if (strength + .5/255. < texelFetch(peak, ivec2(0), 0).r) discard;'
      }`
      : ''
    shader.vertexShader = `
      uniform highp uint pickBase;
      flat out highp uint pickId;
      #define main visibleVertex
      ${shader.vertexShader}
      #undef main
      void main() {
        visibleVertex();
        pickId = pickBase + uint(gl_InstanceID);
      }`
    // The tiny viewport translates gl_FragCoord. Restore the visible
    // pixel centre for the complementary screen-door LOD masks.
    shader.fragmentShader = `
      ${peak && !measure ? 'uniform sampler2D peak;' : ''}
      uniform vec2 pickOrigin;
      flat in highp uint pickId;
      #define main visibleFragment
      ${shader.fragmentShader.replaceAll('gl_FragCoord.xy', '(gl_FragCoord.xy + pickOrigin)')}
      #undef main
      void main() {
        visibleFragment();
        ${cutoff}
        ${strength}
        uvec4 bytes = (uvec4(pickId) >> uvec4(0, 8, 16, 24)) & 255u;
        gl_FragColor = vec4(bytes) / 255.;
      }`
  }
  return { material, base }
}

function owner(data, index) {
  if (data.locators) return { type: 'node', index }
  if (data.edges) {
    // A ribbon instance is one segment of the submitted polyline.
    let lo = 0,
      hi = data.edges.length
    while (lo + 1 < hi) {
      const mid = (lo + hi) >>> 1
      if (data.edges[mid].offset <= index) lo = mid
      else hi = mid
    }
    return data.edges[lo]?.item
  }
  return data.items?.[index] ?? data.item
}

// Match Three's opaque ordering. Pick materials are created lazily, so
// their own IDs could reverse the visible winner at equal depth.
function opaqueOrder(a, b) {
  return (
    a.groupOrder - b.groupOrder ||
    a.renderOrder - b.renderOrder ||
    a.material.userData.sourceId - b.material.userData.sourceId ||
    a.materialVariant - b.materialVariant ||
    a.z - b.z ||
    a.id - b.id
  )
}

export function createPicker(renderer, layer, camera) {
  // Shift a full-size viewport over one pixel. The projection, CSS line
  // widths and instanced billboards are identical to the visible frame.
  const target = new WebGLRenderTarget(1, 1, { stencilBuffer: true })
  const peak = new WebGLRenderTarget(1, 1, { stencilBuffer: true })
  const origin = { value: new Vector2() }
  const bytes = new Uint8Array(4)
  const materials = new WeakMap()
  function prepare(mesh) {
    const source = mesh.material
    const texture = mesh.userData.edges && peak.texture
    const draw = idMaterial(source, origin, texture)
    if (texture) draw.measure = idMaterial(source, origin, texture, true).material
    function release() {
      draw.material.dispose()
      draw.measure?.dispose()
      materials.delete(mesh)
      source.removeEventListener('dispose', release)
      mesh.removeEventListener('dispose', release)
    }
    source.addEventListener('dispose', release)
    mesh.addEventListener('dispose', release)
    materials.set(mesh, draw)
    return draw
  }
  // Submit once without a synchronous read when a layout first settles.
  // This leaves shader compilation off the first pointer event.
  return function pick(x, y, warm = false) {
    const { width, height } = renderer.domElement
    const dpr = renderer.getPixelRatio()
    const px = Math.floor(x * dpr),
      py = height - 1 - Math.floor(y * dpr)
    if (px < 0 || py < 0 || px >= width || py >= height) return
    target.viewport.set(-px, -py, width, height)
    peak.viewport.copy(target.viewport)
    origin.value.set(px, py)
    const previous = renderer.getRenderTarget()
    const alpha = renderer.getClearAlpha()
    const draws = [],
      hidden = []
    let next = 1
    try {
      layer.traverseVisible(mesh => {
        const source = mesh.material
        if (!source || source.visible === false) return
        const data = mesh.userData
        // Outlined labels have a material array. Hide the entire draw.
        if (
          !mesh.isMesh ||
          mesh.isTroikaText ||
          Array.isArray(source) ||
          (!source.depthWrite && !data.edges && !data.item && !data.items && !data.locators)
        ) {
          hidden.push(mesh)
          mesh.visible = false
          return
        }
        const { material, base, measure } = materials.get(mesh) ?? prepare(mesh)
        draws.push({ mesh, source, material, first: next })
        base.value = next
        next += mesh.isInstancedMesh ? mesh.count : (mesh.geometry.instanceCount ?? 1)
        material.opacity = source.opacity
        material.colorWrite = false
        mesh.material = measure ?? material
      })
      renderer.setOpaqueSort(opaqueOrder)
      renderer.setClearAlpha(0)
      renderer.setRenderTarget(peak)
      renderer.render(layer, camera)
      for (const { mesh, material, source } of draws) {
        material.colorWrite = source.colorWrite
        mesh.material = material
      }
      renderer.setRenderTarget(target)
      renderer.render(layer, camera)
      if (warm) return
      renderer.readRenderTargetPixels(target, 0, 0, 1, 1, bytes)
    } finally {
      renderer.setOpaqueSort(null)
      renderer.setRenderTarget(previous)
      renderer.setClearAlpha(alpha)
      for (const { mesh, source } of draws) mesh.material = source
      for (const mesh of hidden) mesh.visible = true
    }
    const id = new DataView(bytes.buffer).getUint32(0, true)
    if (id && id < next) {
      const draw = draws.findLast(d => id >= d.first)
      return owner(draw.mesh.userData, id - draw.first)
    }
  }
}
