import * as T from 'three'
import { foreground, pickable } from './picking.js'
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js'
import { MeshoptDecoder } from 'three/addons/libs/meshopt_decoder.module.js'
import { activity, detailLevels } from './hardware.js'

// Opaque, complementary screen-door fades avoid transparent back faces and
// sorting artifacts. instanceColor carries two coverage bounds and load.
function instrument(shader) {
  shader.vertexShader = shader.vertexShader.replace(
    '#include <color_vertex>',
    'vColor=vec4(instanceColor,1.);',
  )
  shader.fragmentShader = shader.fragmentShader
    .replace(
      '#include <color_fragment>',
      `
    if(vColor.x>0.||vColor.y<1.){
      float h=screenDoor();
      if(h<vColor.x||h>=vColor.y) discard;
    }
    #ifndef POWER_LENS
      totalEmissiveRadiance *= vColor.z * 2.;
    #endif
  `,
    )
    .replace(
      '#include <opaque_fragment>',
      `
    #ifndef USE_ENVMAP
    vec3 R=reflect(normalize(-vViewPosition),normal);
    float key=pow(max(0.,dot(R,normalize(vec3(-.65,.7,.45)))),6.);
    float strip=pow(max(0.,1.-abs(R.y-.18)),11.);
    outgoingLight+=material.specularColor*(vec3(.24,.52,.92)*strip+vec3(.64,.91,1.)*key);
    outgoingLight+=diffuseColor.rgb*(.22+.76*max(normal.z,0.));
    #endif
    #include <opaque_fragment>
  `,
    )
}

// The dark backing behind the stamped steel is opaque, including in the ID pass.
// Compensate for the nonuniform GPU enlargement so the holes stay hexagonal.
function perforated(shader) {
  instrument(shader)
  const varyings = 'varying vec2 grid; varying vec3 gridX, gridY;\n'
  shader.vertexShader =
    varyings +
    shader.vertexShader.replace(
      '#include <begin_vertex>',
      `#include <begin_vertex>
    mat3 frame = mat3(modelViewMatrix) * mat3(instanceMatrix);
    grid = position.xy * vec2(length(frame[0]), length(frame[1])) / .032;
    gridX = normalize(frame[0]);
    gridY = normalize(frame[1]);`,
    )
  shader.fragmentShader =
    varyings +
    shader.fragmentShader
      .replace(
        '#include <normal_fragment_maps>',
        `#include <normal_fragment_maps>
      vec2 pitch = vec2(1., 1.73205);
      vec2 a = mod(grid, pitch) - .5 * pitch;
      vec2 b = mod(grid + .5 * pitch, pitch) - .5 * pitch;
      vec2 p = dot(a,a) < dot(b,b) ? a : b;
      float d = max(abs(p.x), dot(abs(p), vec2(.5, .866025)));
      vec2 footprint = fwidth(grid);
      float aa = max(.005, .5 * max(footprint.x, footprint.y));
      float detail = 1. - smoothstep(.08, .25, aa);
      float rim = 1. - smoothstep(.0, .08, abs(d - .38));
      normal = normalize(normal - (gridX*p.x + gridY*p.y) * rim * detail * 1.9);
      float land = smoothstep(.36-aa, .36+aa, d);`,
      )
      .replace(
        '#include <opaque_fragment>',
        `outgoingLight *= mix(.52, mix(.08, 1., land), detail);
      #include <opaque_fragment>`,
      )
}

// Powder coat the rack and sleds while retaining bare hardware, legends
// and the authored emission. An idle lens has a smoked cover.
const finishes = {
  Indigo: 0x353b40,
  Carbon: 0x1c2024,
  Ceramic: 0x92999f,
  Titanium: 0x768087,
  Lagoon: 0x525b61,
  Cobalt: 0x727d86,
  Iris: 0x535c65,
  Perforated: 0x585d62,
  Activity: 0x0c292a,
}

export async function library() {
  const res = await fetch('/models/manifest.json')
  if (!res.ok)
    throw Error('Missing Blender models. Set DAYS_VIZ_ASSETS to viz/assets/out and restart the server.')
  const { models, version, activityMaterial } = await res.json()
  if (version !== 1) throw Error('Unsupported hardware manifest')
  const loader = new GLTFLoader().setMeshoptDecoder(MeshoptDecoder)
  // No per-node requests or glTF clones. Keep the decoded primitives alive
  // across dictionary swaps, retry invalidations and worker refinements.
  await Promise.all(
    Object.entries(models).flatMap(([id, model]) =>
      model.lods.map(async lod => {
        const { scene } = await loader.loadAsync('/models/' + lod.file)
        lod.parts = []
        scene.traverse(obj => {
          if (!obj.isMesh) return
          const { geometry, material } = obj
          if (material.name === 'Power') {
            // The green pilot marks mains power. Only cyan displays link activity.
            material.defines.POWER_LENS = 1
            material.emissive.setRGB(0.035, 0.65, 0.022)
          } else if (material.name !== activityMaterial) material.emissive.set(0)
          if (['rack', 'gpu', 'gpu-server', 'leaf', 'spine', 'wan-router', 'host'].includes(id)) {
            const color = finishes[material.name]
            if (color) material.color.setHex(color)
            if ((id === 'rack' || id === 'host') && material.name === 'Titanium') {
              material.color.setHex(0x41494e)
              material.roughness = 0.57
            }
          }
          material.onBeforeCompile = material.name === 'Perforated' ? perforated : instrument
          lod.parts.push({ geometry, material })
        })
      }),
    ),
  )
  return models
}

function batch(group, parts, capacity, castShadow = false) {
  const state = new T.InstancedBufferAttribute(new Float32Array(capacity * 3), 3)
  const items = []
  const meshes = parts.map(({ geometry, material }) => {
    const mesh = new T.InstancedMesh(geometry, foreground(material), capacity)
    mesh.instanceColor = state
    mesh.receiveShadow = true
    mesh.castShadow = castShadow
    mesh.frustumCulled = false
    mesh.userData.shared = true
    mesh.userData.items = items
    group.add(mesh)
    return mesh
  })
  // Each primitive in the LOD sees the same compacted instances.
  const transform = meshes[0].instanceMatrix
  for (const mesh of meshes) mesh.instanceMatrix = transform
  return { meshes, state, transform, items, count: 0 }
}

export function mount(group, models, fleet) {
  const batches = new Map()
  const counts = new Map()
  for (const f of fleet) counts.set(f.id, (counts.get(f.id) || 0) + 1)
  for (const [id, n] of counts) {
    batches.set(
      id,
      models[id].lods.map(lod => batch(group, lod.parts, n, !!fleet[0].site)),
    )
  }
  const clip = new T.Frustum(),
    projection = new T.Matrix4(),
    sphere = new T.Sphere()
  for (const f of fleet) {
    const size = f.dimensions
    f.diameter = Math.max(size.x, size.y, size.z)
    f.radius = 0.53 * size.length()
    f.levels = batches.get(f.id)
    if (f.hw != null) f.item = { type: 'node', index: f.hw }
  }
  const levels = [...batches.values()].flat()
  return (camera, eye, height, rows, span) => {
    clip.setFromProjectionMatrix(
      projection.multiplyMatrices(camera.projectionMatrix, camera.matrixWorldInverse),
    )
    const focal = 0.5 * height * camera.projectionMatrix.elements[5]
    for (const b of levels) b.count = 0
    for (const f of fleet) {
      // The geographic locator takes over once the cabinet dissolves.
      const coverage = f.site?.coverage ?? 1
      if (!coverage) continue
      sphere.center.subVectors(f.point, eye)
      sphere.radius = f.radius
      if (!clip.intersectsSphere(sphere)) continue
      const pixels = (f.diameter * focal) / Math.max(0.0001, sphere.center.length())
      const load = activity(f, rows, span)
      for (const { level, low, high } of detailLevels(pixels)) {
        const b = f.levels[level]
        f.matrix.toArray(b.transform.array, b.count * 16)
        b.items[b.count] = f.item
        b.state.setXYZ(b.count++, low * coverage, high * coverage, load)
      }
    }
    for (const b of levels) {
      for (const mesh of b.meshes) {
        mesh.visible = b.count > 0
        mesh.count = b.count
      }
      if (b.count) b.transform.needsUpdate = b.state.needsUpdate = true
    }
  }
}

// Link the shared PBR programs before opening a stream. compileAsync does
// not submit the model geometry, render a sample or consume a network frame.
export async function prepare(renderer, camera, world, models) {
  const group = new T.Group()
  for (const model of Object.values(models)) for (const { parts } of model.lods) batch(group, parts, 1)
  await renderer.compileAsync(group, camera, world)
  for (const mesh of group.children) mesh.dispose()
}

// Standalone routers need a legible silhouette when the case is only a
// handful of pixels wide. Each reticle follows a physical chassis centre.
// The line recedes as the real sockets and lamps come into view.
export function locators(layer, plan, d) {
  const dense = d.n_hw > 400
  const size = dense ? 2.5 : plan.kind === 'torus' ? 5.5 : 8
  const geo = new T.PlaneGeometry(2, 2)
  const mesh = new T.InstancedMesh(
    geo,
    new T.ShaderMaterial({
      uniforms: {
        radius: { value: size },
        fade: { value: dense ? 45 : 108 },
        focal: { value: 1120 },
      },
      vertexShader: `
      #include <common>
      #include <logdepthbuf_pars_vertex>
      uniform float radius,fade,focal;
      varying vec2 xy;
      varying vec4 ink;
      void main(){
        vec4 p=modelViewMatrix*instanceMatrix*vec4(0.,0.,0.,1.);
        float t=smoothstep(fade*.65,fade,-p.z);
        p.xy+=position.xy*radius*(-p.z)/focal;
        xy=position.xy;
        ink=vec4(instanceColor,t);
        gl_Position=projectionMatrix*p;
        #include <logdepthbuf_vertex>
      }`,
      fragmentShader: `
      #include <logdepthbuf_pars_fragment>
      varying vec2 xy;
      varying vec4 ink;
      void main(){
        #include <logdepthbuf_fragment>
        float d=length(xy);
        float band=1.-smoothstep(.04,.04+fwidth(d),abs(d-.56));
        float core=1.-smoothstep(.12,.26,d);
        vec3 rgb=mix(vec3(.012,.049,.11),ink.rgb,band+core);
        float alpha=1.-smoothstep(.54,.9,d);
        // Give every physical sample a single owner through overlapping
        // disc fades, using the same coverage mask as the hardware.
        float coverage = ink.a * alpha;
        gl_FragColor = vec4(rgb, coverage >= max(1./255., screenDoor()) ? 1. : 0.);
      }`,
      transparent: true,
      depthWrite: false,
    }),
    d.n_hw,
  )
  const matrix = new T.Matrix4(),
    color = new T.Color()
  plan.positions.forEach((p, i) => {
    mesh.setMatrixAt(i, matrix.makeTranslation(...p))
    mesh.setColorAt(i, color.set(d.hardware[i].kind ? 0x88faff : 0xffbd62))
  })
  pickable(mesh.material)
  mesh.userData.locators = true
  mesh.renderOrder = 4
  layer.add(mesh)
}
