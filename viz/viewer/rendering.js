import * as T from 'three'
import { EffectComposer } from 'three/addons/postprocessing/EffectComposer.js'
import { RenderPass } from 'three/addons/postprocessing/RenderPass.js'
import { ShaderPass } from 'three/addons/postprocessing/ShaderPass.js'
import { FullScreenQuad, Pass } from 'three/addons/postprocessing/Pass.js'

export function qualitySettings(name) {
  if (name === 'low') return { samples: 0, shadowSize: 0, aoPairs: 0, bloom: 0 }
  if (name === 'medium') return { samples: 2, shadowSize: 1024, aoPairs: 3, bloom: 0.18 }
  return { samples: 4, shadowSize: 2048, aoPairs: 6, bloom: 0.24 }
}

// Same display transfer and ACES per material as the picker's backdrop.
// Store display bytes without an implicit sRGB conversion on the way back.
// This also keeps untoned wire colours, stencil masks and additive blending.
function displayTarget({ samples }) {
  const depth = new T.DepthTexture(1, 1, T.UnsignedInt248Type)
  depth.format = T.DepthStencilFormat
  const target = new T.WebGLRenderTarget(1, 1, {
    samples,
    depthTexture: depth,
    stencilBuffer: true,
    colorSpace: T.SRGBColorSpace,
  })
  target.isXRRenderTarget = true
  target.texture.internalFormat = 'RGBA8'
  return target
}

const vertexShader = `
  varying vec2 tex;
  void main() {
    tex = uv;
    gl_Position = vec4(position.xy, 0., 1.);
  }`

// Isolate luminous highlights before spreading them. Average four bilinear
// footprints per quarter-size pixel so a narrow diode survives reduction.
class Bloom extends Pass {
  constructor() {
    super()
    this.needsSwap = false
    this.light = new T.WebGLRenderTarget(1, 1, { depthBuffer: false })
    this.blur = this.light.clone()
    this.quad = new FullScreenQuad(
      new T.ShaderMaterial({
        depthTest: false,
        depthWrite: false,
        uniforms: { source: { value: null }, axis: { value: new T.Vector2() } },
        vertexShader,
        fragmentShader: `
        uniform sampler2D source;
        uniform vec2 axis;
        varying vec2 tex;
        vec3 bright(vec2 uv) {
          vec3 c = texture2D(source, uv).rgb;
          return c * smoothstep(.74, .96, dot(c, vec3(.21, .72, .07)));
        }
        void main() {
          vec2 pixel = 1. / vec2(textureSize(source, 0));
          vec2 d = pixel * axis;
          vec3 c;
          if (axis == vec2(0.)) {
            vec2 diag = pixel * vec2(1., -1.);
            c = .25 * (bright(tex + pixel) + bright(tex - pixel) + bright(tex + diag) + bright(tex - diag));
          } else {
            c = .227 * texture2D(source, tex).rgb;
            c += .3162 * (texture2D(source, tex + d*1.385).rgb + texture2D(source, tex - d*1.385).rgb);
            c += .0703 * (texture2D(source, tex + d*3.231).rgb + texture2D(source, tex - d*3.231).rgb);
          }
          gl_FragColor = vec4(c, 1.);
        }`,
      }),
    )
  }

  setSize(width, height) {
    this.light.setSize(Math.ceil(width / 4), Math.ceil(height / 4))
    this.blur.setSize(this.light.width, this.light.height)
  }

  render(renderer, write, read) {
    const { source, axis } = this.quad.material.uniforms
    const filter = (input, output, x, y) => {
      source.value = input.texture
      axis.value.set(x, y)
      renderer.setRenderTarget(output)
      this.quad.render(renderer)
    }
    filter(read, this.light, 0, 0)
    filter(this.light, this.blur, 1, 0)
    filter(this.blur, this.light, 0, 1)
  }
}

// Screen-space ambient obscurance from opposing sample pairs. The signed
// slopes cancel on a flat wall, leaving concave contacts. Reconstruct view
// distance from Three's logarithmic depth, including the floating origin.
const finish = `
  varying vec2 tex;
  uniform sampler2D tDiffuse, depth, light;
  uniform float logFar, focal, bloom;
  uniform bool physical;
  float distanceAt(vec2 p) {
    return exp2(texture2D(depth, p).x * logFar) - 1.;
  }
  float slope(vec2 p, float z, float radius) {
    float h = z - distanceAt(p);
    return h * inversesqrt(radius*radius + h*h) * (1. - smoothstep(.45, 1.55, abs(h)));
  }
  float occlusion() {
    float z = distanceAt(tex);
    if (z > 280. || z < .001) return 0.;
    vec2 pixel = 1. / vec2(textureSize(depth, 0));
    float unit = z * pixel.y / focal;
    float jitter = fract(52.982 * fract(dot(gl_FragCoord.xy, vec2(.06711056, .00583715))));
    float angle = jitter * 3.14159;
    vec2 dir = vec2(cos(angle), sin(angle));
    float sum = 0.;
    for (int i = 0; i < PAIRS; ++i) {
      float r = (float(i) + jitter) / float(PAIRS);
      vec2 offset = round(dir * (1.5 + r*r * min(24., .82 / unit)));
      float radius = length(offset) * unit;
      vec2 d = offset * pixel;
      sum += max(0., slope(tex+d, z, radius) + slope(tex-d, z, radius) - .08);
      dir = mat2(.362, .932, -.932, .362) * dir;
    }
    return min(.37, sum * (.65 / float(PAIRS)));
  }
  void main() {
    vec3 color = texture2D(tDiffuse, tex).rgb;
    if (!physical) {
      gl_FragColor = vec4(color, 1.);
      return;
    }
    float peak = max(color.r, max(color.g, color.b));
    // The saturated cores of the HUD palette are already display-referred.
    // Let them seed halos without adding neighbouring light to the cores.
    float chroma = peak - min(color.r, min(color.g, color.b));
    float weight = 1. - smoothstep(.1, .28, chroma);
    color *= 1. - weight * occlusion() * (1. - smoothstep(.55, .9, peak));
    color += weight * bloom * texture2D(light, tex).rgb * (1. - color);
    gl_FragColor = vec4(color, 1.);
  }`

export function pipeline(renderer, world, camera, quality) {
  const composer = new EffectComposer(renderer, displayTarget(quality))
  // RenderPass reads the original target with its display transfer flag.
  // RenderTarget.clone() does not preserve isXRRenderTarget.
  composer.swapBuffers()
  composer.addPass(new RenderPass(world, camera))
  // With only a RenderPass, EffectComposer draws straight to the canvas.
  const physical = { value: false }
  const bloom = quality.bloom ? new Bloom() : null
  if (bloom) {
    composer.addPass(bloom)
    const output = new ShaderPass(
      new T.ShaderMaterial({
        depthTest: false,
        depthWrite: false,
        defines: { PAIRS: quality.aoPairs },
        vertexShader,
        fragmentShader: finish,
        uniforms: {
          tDiffuse: { value: null },
          physical,
          light: { value: bloom.light.texture },
          depth: { value: composer.readBuffer.depthTexture },
          logFar: { value: Math.log2(camera.far + 1) },
          focal: { value: camera.projectionMatrix.elements[5] / 2 },
          bloom: { value: quality.bloom },
        },
      }),
    )
    // The final pass writes the canvas. Keep the same display target and
    // depth attachment bound to the scene on every frame.
    output.needsSwap = false
    composer.addPass(output)
  }
  return {
    resize: (width, height) => composer.setSize(width, height),
    // The flat network diagrams already encode their light falloff in
    // CSS pixels. Do not bleed traffic onto adjacent device reticles.
    setPhysical(enabled) {
      physical.value = enabled
      if (bloom) bloom.enabled = enabled
    },
    draw: () => composer.render(0),
  }
}
