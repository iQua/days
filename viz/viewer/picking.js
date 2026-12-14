import {
  AdditiveBlending,
  CustomBlending,
  HalfFloatType,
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
  return pickable(material)
}

// All surface shaders, including Three's standard and basic materials,
// finish in this same function. Keep early returns inside shadeSurface so
// neutral links, highlights and ordinary geometry share the final cutoff.
const installed = new WeakSet()
// The scene and each offscreen draw index the same physical LOD mask.
const displayOrigin = { value: new Vector2() }
export function pickable(material) {
  if (installed.has(material)) return material
  installed.add(material)
  const compile = material.onBeforeCompile
  const key = material.customProgramCacheKey()
  material.customProgramCacheKey = () => 'surface:' + key
  material.onBeforeCompile = (shader, renderer) => {
    compile.call(material, shader, renderer)
    shader.uniforms.displayOrigin = displayOrigin
    shader.vertexShader = `
      #ifdef PICKING
        uniform highp uint pickBase;
        flat out highp uint pickId;
        #define main placeSurface
      #endif
      ${shader.vertexShader}
      #ifdef PICKING
        #undef main
        void main() {
          placeSurface();
          pickId = pickBase + uint(gl_InstanceID);
        }
      #endif`
    shader.fragmentShader = `
      #ifdef PICKING
        flat in highp uint pickId;
        uniform sampler2D pickPeak;
        uniform sampler2D pickTotal;
      #endif
      uniform vec2 displayOrigin;
      float screenDoor() {
        vec2 pixel = gl_FragCoord.xy + displayOrigin;
        return fract(52.982 * fract(dot(pixel, vec2(.06711056, .00583715))));
      }
      #define main shadeSurface
      ${shader.fragmentShader}
      #undef main
      void main() {
        shadeSurface();
        if (gl_FragColor.a < 1./255.) discard;
        #ifdef PICKING
          #ifdef ADDITIVE_SURFACE
            // Remove this light before clipping. Other arcs and markers
            // can already saturate a channel even over a dark background.
            ivec2 pixel = ivec2(gl_FragCoord.xy);
            vec3 total = texelFetch(pickTotal, pixel, 0).rgb;
            vec3 light = clamp(gl_FragColor.rgb, 0., 1.) * min(gl_FragColor.a, 1.);
            vec3 change = min(total, 1.) - min(total - light, 1.);
            float strength = max(max(change.r, change.g), change.b);
            // Overlapping segments of one ribbon can saturate each
            // other. Only break a zero-contribution tie with a segment,
            // never with a marker (one fragment per site).
            float segment = 0.;
            #ifdef RIBBON
              segment = max(max(light.r, light.g), light.b);
            #endif
            #ifdef MEASURE_LIGHT
              gl_FragColor = vec4(strength, segment, 0., 1.);
              return;
            #else
              vec2 peak = texelFetch(pickPeak, pixel, 0).rg;
              if (peak.r > 0. ? strength + .5/255. < peak.r
                              : peak.g == 0. || segment + .5/255. < peak.g) discard;
            #endif
          #endif
          uvec4 bytes = (uvec4(pickId) >> uvec4(0, 8, 16, 24)) & 255u;
          gl_FragColor = vec4(bytes) / 255.;
        #endif
      }`
  }
  return material
}

// A variant holds only render state and draw uniforms. Both variants
// run the display material's compiler, sharing its live uniform values.
function variant(source, uniforms, measure = false) {
  const material = source.clone()
  material.userData.sourceId = source.id
  if (source.isShaderMaterial) material.uniforms = { ...source.uniforms }
  material.defines = { ...source.defines, PICKING: 1 }
  if (source.blending === AdditiveBlending) material.defines.ADDITIVE_SURFACE = 1
  material.blending = NoBlending
  if (measure) {
    material.defines.MEASURE_LIGHT = 1
    material.blending = CustomBlending
    material.blendEquation = MaxEquation
    material.blendSrc = material.blendDst = OneFactor
  }
  material.customProgramCacheKey = source.customProgramCacheKey
  material.onBeforeCompile = (shader, renderer) => {
    source.onBeforeCompile(shader, renderer)
    Object.assign(shader.uniforms, uniforms)
  }
  return material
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
  // Match the screen's 2x2 derivative quad, even for odd coordinates.
  // Keep the camera and viewport dimensions. Read just the cursor pixel.
  const target = new WebGLRenderTarget(2, 2, { stencilBuffer: true })
  const peak = new WebGLRenderTarget(2, 2, { stencilBuffer: true })
  // Keep the display transfer but preserve light above full scale
  // until each candidate's contribution has been subtracted.
  const total = new WebGLRenderTarget(2, 2, {
    stencilBuffer: true,
    colorSpace: renderer.outputColorSpace,
    type: HalfFloatType,
  })
  total.isXRRenderTarget = true
  const bytes = new Uint8Array(4)
  const materials = new WeakMap()
  function prepare(mesh) {
    const source = pickable(mesh.material)
    const base = { value: 0 }
    const uniforms = {
      pickBase: base,
      pickPeak: { value: peak.texture },
      pickTotal: { value: total.texture },
    }
    const draw = { base, material: variant(source, uniforms) }
    if (draw.material.defines.ADDITIVE_SURFACE) draw.measure = variant(source, uniforms, true)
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
    const x0 = px & ~1,
      y0 = py & ~1
    target.viewport.set(-x0, -y0, width, height)
    peak.viewport.copy(target.viewport)
    total.viewport.copy(target.viewport)
    displayOrigin.value.set(x0, y0)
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
          // Land, borders and atmosphere are part of the backdrop.
          mesh.visible = mesh.renderOrder < 0
          return
        }
        const { material, base, measure } = materials.get(mesh) ?? prepare(mesh)
        draws.push({ mesh, source, material, measure, first: next })
        base.value = next
        next += mesh.isInstancedMesh ? mesh.count : (mesh.geometry.instanceCount ?? 1)
        material.opacity = source.opacity
        if (measure) measure.opacity = source.opacity
        material.colorWrite = false
      })
      renderer.setRenderTarget(total)
      renderer.render(layer.parent, camera)
      for (const mesh of hidden) mesh.visible = false
      for (const { mesh, measure, material } of draws) {
        mesh.material = measure ?? material
      }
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
      renderer.readRenderTargetPixels(target, px - x0, py - y0, 1, 1, bytes)
    } finally {
      displayOrigin.value.set(0, 0)
      renderer.setOpaqueSort(null)
      renderer.setRenderTarget(previous)
      renderer.setClearAlpha(alpha)
      for (const { mesh, source } of draws) {
        mesh.material = source
        mesh.visible = true
      }
      for (const mesh of hidden) mesh.visible = true
    }
    const id = new DataView(bytes.buffer).getUint32(0, true)
    if (id && id < next) {
      const draw = draws.findLast(d => id >= d.first)
      return owner(draw.mesh.userData, id - draw.first)
    }
  }
}
