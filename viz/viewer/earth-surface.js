import * as T from 'three'

const vertex = `
  #include <common>
  #include <logdepthbuf_pars_vertex>
  varying vec3 surface;
  void main(){
    surface = position;
    gl_Position = projectionMatrix*modelViewMatrix*vec4(position,1.);
    #include <logdepthbuf_vertex>
  }`

// The light is fixed in geographic coordinates, independent of camera motion.
const prelude = `
  #include <logdepthbuf_pars_fragment>
  varying vec3 surface;
  uniform vec3 eye;
  const vec3 sun = vec3(-.40,.48,.78);
`

function material(eye, land) {
  return new T.ShaderMaterial({
    transparent: land,
    depthWrite: !land,
    uniforms: { eye, land: { value: land }, alpha: { value: 1 } },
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
  const glow = new T.Mesh(
    new T.SphereGeometry(119, 144, 72),
    new T.ShaderMaterial({
      transparent: true,
      depthWrite: false,
      side: T.BackSide,
      blending: T.AdditiveBlending,
      uniforms: { eye },
      vertexShader: vertex,
      fragmentShader:
        prelude +
        `
      void main(){
        #include <logdepthbuf_fragment>
        vec3 ray = normalize(eye-surface);
        vec3 limb = surface-ray*dot(surface,ray);
        float h = max(0.,length(limb)-100.);
        float day = smoothstep(-.4,.65,dot(normalize(limb),sun));
        vec3 air = mix(vec3(.15,.32,.85),vec3(.14,.79,1.),day);
        float haze = .46*exp(-.69*h)+.19*exp(-.20*h);
        gl_FragColor = vec4(air,haze*(1.-smoothstep(12.,18.,h)));
      }`,
    }),
  )
  glow.renderOrder = -6
  return [ocean, glow]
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
