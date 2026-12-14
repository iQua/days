import * as T from 'three'
import { project } from './layout.js'

// NOAA fractional-year approximation for 2025-07-01 16:00 UTC.
// Keep the sun in exactly the same geographic frame as the site anchors.
export const sunlight = new T.Vector3(...project(23.1668, -59.126)).normalize()

const vertex = `
  #include <common>
  #include <logdepthbuf_pars_vertex>
  varying vec3 surface;
  varying vec2 st;
  void main(){
    st = uv;
    surface = position;
    gl_Position = projectionMatrix*modelViewMatrix*vec4(position,1.);
    #include <logdepthbuf_vertex>
  }`

// The light is fixed in geographic coordinates, independent of camera motion.
const prelude = `
  #include <logdepthbuf_pars_fragment>
  varying vec3 surface;
  uniform vec3 eye;
  uniform vec3 sun;
`

function material(eye, land) {
  return new T.ShaderMaterial({
    transparent: land,
    depthWrite: !land,
    uniforms: { eye, sun: { value: sunlight }, land: { value: land }, alpha: { value: 1 } },
    vertexShader: vertex,
    fragmentShader:
      prelude +
      `
      uniform bool land;
      uniform float alpha;
      float grid(vec2 p) {
        // Differentiate the periodic coordinate so the ±180° meridian
        // has precisely the same line weight as all other meridians.
        vec2 phase=fract(p+.5)-.5;
        vec2 width = max(min(fwidth(phase),fwidth(p)),vec2(1e-6));
        vec2 edge = abs(phase)/width;
        vec2 line = (1.-smoothstep(vec2(.0),vec2(1.24),edge))*(1.-smoothstep(vec2(.03),vec2(.45),width));
        return max(line.x,line.y);
      }
      void main(){
        #include <logdepthbuf_fragment>
        vec3 n = normalize(surface);
        vec3 view = normalize(eye-surface);
        float facing = clamp(dot(n,view),0.,1.);
        float noon = dot(n,sun);
        float daylight = .36*smoothstep(-.26,.29,noon)+.64*max(0.,noon);
        float dusk = exp(-abs(noon+.015)*10.);
        float edge = 1.-facing;
        float polar = smoothstep(.60,1.,abs(n.y));
        vec3 sea = mix(vec3(.002,.008,.032),vec3(.006,.027,.081),daylight);
        vec3 ground = mix(vec3(.010,.031,.063),vec3(.016,.114,.165),daylight);
        ground += vec3(.019,.051,.069)*polar*(.26+.74*daylight);
        vec3 color = land ? ground : sea;
        // Soft ocean glint, a warm terminator, and the optically thick limb.
        float reflection = max(0.,dot(reflect(-view,n),sun));
        if(!land) color += vec3(.014,.057,.081)*pow(reflection,15.);
        color += vec3(.031,.007,.002)*dusk;
        vec2 ll = degrees(vec2(atan(n.x,n.z),asin(clamp(n.y,-1.,1.))));
        float scale = length(eye-surface);
        float fine = 1.-smoothstep(8.,76.,scale);
        float minor = 1.-smoothstep(1.5,12.,scale);
        float site = 1.-smoothstep(.4,3.8,scale);
        float ink = grid(ll/15.)+.55*fine*grid(ll/3.)+.38*minor*grid(ll/.5)+.26*site*grid(ll/.05);
        color *= mix(.42,1.,smoothstep(.3,19.,scale));
        color += vec3(.007,.023,.038)*ink*smoothstep(.04,.42,facing);
        color += vec3(.005,.052,.115)*pow(edge,2.1);
        color += vec3(.072,.38,.61)*pow(edge,13.)*(.53+.47*daylight);
        gl_FragColor = vec4(color,alpha);
        #include <tonemapping_fragment>
        #include <colorspace_fragment>
      }`,
  })
}

export function planet(eye) {
  // The deepest chord of a clipped land triangle sits above the ocean.
  const ocean = new T.Mesh(new T.SphereGeometry(99.987, 360, 180), material(eye, false))
  return [ocean]
}

export function geography(tiles, eye) {
  const group = new T.Group()
  const land = material(eye, true)
  const line = color =>
    new T.LineBasicMaterial({ color, transparent: true, depthWrite: false, fog: false, toneMapped: false })
  const coast = line('#6ed5e8'),
    border = line('#8abace')
  for (const t of tiles) {
    const tile = new T.Group()
    const center = t.center ? new T.Vector3(...t.center) : null
    function add({ xyz, indices }, mat, order) {
      if (!indices.length) return
      const geometry = new T.BufferGeometry()
      geometry.setAttribute('position', new T.BufferAttribute(xyz, 3))
      geometry.setIndex(new T.BufferAttribute(indices, 1))
      // Each detail batch spans 30° × 30° plus at most one degree of overlap.
      geometry.boundingSphere = center ? new T.Sphere(center, 42) : new T.Sphere(new T.Vector3(), 101)
      const m = mat === land ? new T.Mesh(geometry, mat) : new T.LineSegments(geometry, mat)
      m.renderOrder = order
      tile.add(m)
    }
    add(t.land, land, -10)
    add(t.border, border, -9)
    add(t.coast, coast, -8)
    tile.userData.center = center
    group.add(tile)
  }
  return {
    group,
    update(fill, lines) {
      group.visible = fill > 0
      if (!group.visible) return
      land.uniforms.alpha.value = fill
      coast.opacity = 0.78 * lines
      border.opacity = 0.42 * lines
      // Cull fully occluded regional batches before Three tests the frustum.
      const distance = eye.value.length()
      const horizon = Math.acos(Math.min(1, 100 / distance))
      const limit = 100 * distance * Math.cos(horizon + 0.43)
      for (const tile of group.children) {
        const { center } = tile.userData
        tile.visible = !center || center.dot(eye.value) >= limit
      }
    },
  }
}

// Single scattering in an exponential atmosphere. Column depths are RGB
// optical thickness at sea level. The phase functions use a common 4π scale.
export const scattering = `
  const vec3 molecular = vec3(.043,.104,.242);
  const float aerosol = .021;
  vec3 airLight(float mu, float cosine, float column, float dust, out vec3 transmittance) {
    float rayleigh = .75*(1.+cosine*cosine);
    const float g = .76;
    float mie = (1.-g*g)/pow(1.+g*g-2.*g*cosine,1.5);
    vec3 r = molecular*column;
    float m = aerosol*dust;
    transmittance = exp(-r-m);
    vec3 light = (rayleigh*r+mie*m)/max(vec3(1e-5),r+m);
    // Low sun travels through a longer, redder column.
    vec3 incident = exp(-.54*molecular/max(.055,mu+.04))*smoothstep(-.13,.12,mu);
    return light*(1.-transmittance)*incident*vec3(.26,.41,.57);
  }
`

const surfaceShader = prelude + scattering + `
  varying vec2 st;
  uniform sampler2D day, night, mask, clouds;
  uniform float drift, siteCount;
  #ifdef RELIEF
    uniform sampler2D height;
  #endif
  #ifdef REGIONAL
    uniform sampler2D region;
  #endif

  // Black Marble's radiance mip levels spread light around urban centres
  // before filmic compression, without blurring the overlaid network.
  vec3 cityLights() {
    float core = texture2D(night,st).r;
    float glow = texture2D(night,st,2.).r;
    return vec3(1.,.48,.16)*(core*core*1.9+.33*core+.24*glow);
  }

  void main(){
    #include <logdepthbuf_fragment>
    vec3 n = normalize(surface);
    vec3 v = normalize(eye-surface);
    vec3 east = normalize(vec3(n.z,0.,-n.x));
    vec3 north = cross(n,east);
    float latitudeScale = max(.04,length(n.xz));
    float mu = dot(n,sun);
    float facing = max(0.,dot(n,v));
    float altitude = max(0.,length(eye)-100.);
    float water = 1.-texture2D(mask,st).r;
    vec3 albedo = texture2D(day,st).rgb;
    #ifdef REGIONAL
      // Blend through an inset border of the North America crop on approach.
      vec2 local = (st*vec2(360.,180.)-vec2(50.,112.))/vec2(64.,32.);
      vec2 border = min(local,1.-local);
      float weight = smoothstep(.0,.055,min(border.x,border.y))*(1.-smoothstep(55.,118.,altitude));
      albedo = mix(albedo,texture2D(region,local).rgb,weight);
    #endif

    vec3 normal = n;
    #ifdef RELIEF
      vec2 pixel = 1./vec2(textureSize(height,0));
      float dx = texture2D(height,st+vec2(pixel.x,0.)).r-texture2D(height,st-vec2(pixel.x,0.)).r;
      float dy = texture2D(height,st+vec2(0.,pixel.y)).r-texture2D(height,st-vec2(0.,pixel.y)).r;
      normal = normalize(n-1.65*(1.-water)*(east*dx/latitudeScale+north*dy));
    #endif

    // Project the view and sunlight through a cloud deck at ~10 km.
    // Keep the layer above the ground without writing depth over routes.
    vec2 uvScale = .0016/vec2(6.283185*latitudeScale,3.141593);
    vec2 wind = st-vec2(drift,0.);
    vec2 viewOffset = vec2(dot(v,east),dot(v,north))*uvScale/max(.09,facing);
    float cloud = texture2D(clouds,wind+viewOffset).r;
    float shadow = cloud;
    #ifdef RELIEF
      vec2 offset = vec2(dot(sun,east),dot(sun,north))*uvScale/max(.10,mu);
      shadow = texture2D(clouds,wind+offset,.65).r;
    #endif
    // Thin the cloud deck on approach so it cannot obscure local links.
    float cover = smoothstep(8.,145.,altitude);
    cloud = pow(cloud,1.8)*cover*.76;
    shadow = .63*shadow*cover;

    // Dielectric GGX sun glitter. The ocean's F0 is ~2% at normal incidence.
    vec3 h = normalize(sun+v);
    float nh = max(0.,dot(n,h));
    float fresnel = .02+.98*pow(1.-clamp(dot(v,h),0.,1.),5.);
    const float a2 = .009;
    float d = 1.+(a2-1.)*nh*nh;
    float spec = fresnel*a2/(4.*max(.15,facing)*d*d);
    vec3 sea = vec3(.002,.012,.033)*water;
    vec3 direct = exp(-vec3(.04,.09,.2)/max(.065,mu));
    float lit = smoothstep(-.07,.10,mu);
    vec3 ground = (albedo+sea)*(.012+.13*lit+1.48*max(0.,dot(normal,sun))*direct);
    ground += water*spec*direct*lit;
    ground *= 1.-shadow;
    ground += vec3(.002,.005,.012)+cityLights()*(1.-smoothstep(-.20,.035,mu));
    vec3 white = vec3(.006,.011,.023)+vec3(.96,1.,1.1)*(.16*lit+max(0.,mu))*direct;
    vec3 radiance = mix(ground,white,cloud);

    vec3 transmission;
    float column = (1.-exp(-altitude/.126))/sqrt(facing*facing+.001);
    vec3 haze = airLight(mu,-dot(v,sun),column,column,transmission);
    radiance = radiance*transmission+haze;
    // Preserve headroom for additive markers, especially on a close dive.
    float orbit = smoothstep(65.,160.,altitude);
    float horizon = 1.-smoothstep(.01,.24,facing);
    vec3 daylight = radiance*mix(.42,.93,orbit);
    daylight /= 1.+daylight*mix(3.,.98,orbit);
    vec3 color = mix(radiance,daylight,(1.-horizon)*smoothstep(-.1,.14,mu));
    // In crowded orbital views leave the most headroom in red, where
    // amber traffic has to compete with overlapping cyan links on clouds.
    float highlight = smoothstep(.03,.12,min(color.r,min(color.g,color.b)));
    vec3 exposure = mix(vec3(.62,.66,.72),vec3(.15,.42,.8),highlight);
    exposure = mix(vec3(.72,.76,.82),exposure,smoothstep(40.,500.,siteCount));
    // Quadrupling the number of sites adds many more crossing directions.
    exposure *= mix(1.,.5,smoothstep(512.,2000.,siteCount));
    color *= mix(vec3(1.),exposure,orbit*smoothstep(-.12,.08,mu));
    gl_FragColor = vec4(color,1.);
    #include <tonemapping_fragment>
    #include <colorspace_fragment>
  }
`

export function satellite(eye, maps) {
  const drift = { value: 0 }
  const uniforms = { eye, drift, siteCount: { value: 0 }, sun: { value: sunlight } }
  const defines = {}
  if (maps.height) defines.RELIEF = 1
  if (maps.region) defines.REGIONAL = 1
  const textures = []
  for (const [name, image] of Object.entries(maps)) {
    const texture = new T.Texture(image)
    if (name === 'day' || name === 'region') texture.colorSpace = T.SRGBColorSpace
    if (name !== 'region') texture.wrapS = T.RepeatWrapping
    texture.anisotropy = maps.region ? 4 : 1
    texture.needsUpdate = true
    textures.push(texture)
    uniforms[name] = { value: texture }
  }
  const material = new T.ShaderMaterial({
    uniforms,
    defines,
    vertexShader: vertex,
    fragmentShader: surfaceShader,
  })
  // The scene owns the material. Release both GPU storage and decoded
  // ImageBitmaps when the source changes, including an abandoned load.
  material.addEventListener('dispose', () => {
    for (const texture of textures) {
      texture.dispose()
      texture.image.close()
    }
  })
  const geometry = new T.SphereGeometry(100, 360, 180, -Math.PI / 2)
  const mesh = new T.Mesh(geometry, material)
  const start = performance.now()
  function update(position) {
    eye.value.copy(position)
    drift.value = ((performance.now() - start) / 36000000) % 1
  }
  return { mesh, update }
}
