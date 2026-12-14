import * as T from 'three'
import { scattering, sunlight } from './earth-surface.js'

// A small linear HDR sky for reflections on the site equipment. Three
// prefilters equirectangular environments into PMREM for standard materials.
// Use the same geographic light axis as the surface and a broad solar lobe
// so specular highlights survive filtering at this resolution.
function skyEnvironment() {
  const width = 256,
    height = 128
  const data = new Float32Array(width * height * 4)
  const ray = new T.Vector3()
  for (let y = 0; y < height; y++) {
    const lat = Math.PI * ((y + 0.5) / height - 0.5)
    for (let x = 0; x < width; x++) {
      const lon = 2 * Math.PI * ((x + 0.5) / width - 0.5)
      ray.set(Math.cos(lat) * Math.cos(lon), Math.sin(lat), Math.cos(lat) * Math.sin(lon))
      const mu = ray.dot(sunlight)
      const sky = 0.12 + 0.88 * T.MathUtils.smoothstep(mu, -0.5, 1)
      const sun = 20 * Math.exp(180 * (mu - 1))
      const i = 4 * (x + width * y)
      data[i] = sky * 0.24 + sun
      data[i + 1] = sky * 0.43 + sun * 0.92
      data[i + 2] = sky * 0.78 + sun * 0.8
      data[i + 3] = 1
    }
  }
  const map = new T.DataTexture(data, width, height, T.RGBAFormat, T.FloatType)
  map.mapping = T.EquirectangularReflectionMapping
  map.needsUpdate = true
  return map
}

// Infinite view rays, with the grid's phase reduced on the CPU. No sky
// texture and no finite plane edge to cross at grazing angles.
export function atmosphere(world, camera) {
  let environment
  const uniforms = {
    basis: { value: new T.Matrix3() },
    scale: { value: new T.Vector2() },
    eye: { value: new T.Vector3() },
    altitude: { value: 0 },
    globe: { value: false },
    observer: { value: new T.Vector3() },
    sun: { value: sunlight },
  }
  const sky = new T.Mesh(
    new T.PlaneGeometry(2, 2),
    new T.ShaderMaterial({
      depthTest: false,
      depthWrite: false,
      uniforms,
      vertexShader: `
    uniform mat3 basis;
    uniform vec2 scale;
    varying vec3 ray;
    void main(){
      ray=basis*vec3(position.xy*scale,-1.);
      gl_Position=vec4(position.xy,1.,1.);
    }`,
      fragmentShader: `
    varying vec3 ray;
    uniform vec3 eye;
    uniform float altitude;
    uniform bool globe;
    uniform vec3 observer, sun;
    ${scattering}
    float hash(vec2 p) {
      vec3 p3=fract(p.xyx*vec3(.1031,.1030,.0973));
      p3+=dot(p3,p3.yzx+33.33);
      return fract((p3.x+p3.y)*p3.z);
    }
    float stars(vec2 p){
      float h=hash(floor(p));
      vec2 q=fract(p)-.5;
      return smoothstep(.957,1.,h)*max(0.,1.-length(q)*13.);
    }
    // Jittered point sources on cube faces, with a brighter stellar band
    // and a distribution of apparent magnitudes and colour temperatures.
    vec3 starField(vec3 v) {
      vec3 a=abs(v);
      vec3 p = a.x>max(a.y,a.z) ? v.yzx : a.y>a.z ? v.zxy : v;
      vec2 uv = p.xy/abs(p.z)*92.;
      float face = a.x>max(a.y,a.z) ? 1. : a.y>a.z ? 2. : 3.;
      vec2 cell = floor(uv)+sign(p.z)*face*137.;
      float mag = hash(cell);
      vec2 center = vec2(hash(cell+19.),hash(cell-37.));
      float size = (length(dFdx(v))+length(dFdy(v)))*92./abs(p.z);
      float dist = length(fract(uv)-(.16+.68*center))/max(size,.001);
      float band = exp(-12.*abs(dot(v,vec3(.49,.44,-.75))));
      float light = pow(mag,32.-24.*band);
      vec3 tint = mix(vec3(1.,.71,.46),vec3(.5,.73,1.),center.y);
      return tint*light*(.58*exp(-9.*dist*dist)+.021*exp(-1.4*dist*dist));
    }
    vec3 space(vec3 v){
      float angle = length(v-sun);
      vec3 sky = vec3(.0009,.0014,.003)+starField(v);
      sky += vec3(1.,.88,.7)*(16.*(1.-smoothstep(.004,.005,angle))+.22*exp(-32.*angle)+.016*exp(-5.*angle));

      // At tangency the column of an exponential atmosphere is
      // sqrt(2πR/H) times the vertical one (H = 8 km and 1.2 km).
      float t = max(0.,-dot(observer,v));
      vec3 closest = observer+t*v;
      float h = max(0.,length(closest)-100.);
      if(h<4.){
        float mu = dot(normalize(closest),sun);
        // Looking up from inside the layer traverses only the column
        // above the camera. Blend from half to full tangent at grazing.
        float up = max(0.,dot(normalize(observer),v));
        float column = (1.+smoothstep(0.,10.,t))*exp(-h/.16)/sqrt(up*up+.00082);
        float dust = (1.+smoothstep(0.,4.,t))*exp(-h/.021)/sqrt(up*up+.00012);
        vec3 transmission;
        vec3 haze = airLight(mu,dot(v,sun),column,dust,transmission);
        sky = sky*transmission+haze;
        sky += vec3(.003,.013,.027)*exp(-h/.26)*(1.-smoothstep(-.12,.1,mu));
      }
      return sky;
    }
    float grid(vec2 p){
      vec2 w=max(fwidth(p),vec2(.000001));
      vec2 g=abs(fract(p-.5)-.5)/w;
      return (1.-smoothstep(0.,1.25,min(g.x,g.y)))*(1.-smoothstep(.04,.5,max(w.x,w.y)));
    }
    void main(){
      vec3 v=normalize(ray);
      if(globe){
        gl_FragColor=vec4(space(v),1.);
        #include <tonemapping_fragment>
        #include <colorspace_fragment>
        return;
      }
      float t=-altitude/(abs(v.y)<.000001?.000001:v.y);
      vec3 color=vec3(.016,.032,.074);
      float haze=exp(-abs(v.y+.04)*4.);
      float light=clamp(.55+.45*dot(v,vec3(-.7,0.,-.7)),.0,1.);
      color+=haze*mix(vec3(.055,.05,.13),vec3(.035,.23,.31),light);
      vec2 p=vec2(atan(v.x,v.z),asin(clamp(v.y,-1.,1.)));
      color+=vec3(.6,.84,1.)*stars(p*168.)*.83;
      if(t>0.){
        vec2 coord=eye.xz+t*v.xz;
        float fade=exp(-.0038*t);
        float lines=grid(coord*.1)+.44*grid(coord*.5);
        color+=vec3(.057,.23,.31)*fade*lines;
        color+=vec3(.009,.035,.068)*(1.-haze);
      }
      gl_FragColor=vec4(color,1.);
    }`,
    }),
  )
  sky.frustumCulled = false
  sky.renderOrder = -1000
  world.add(sky)
  world.fog = new T.FogExp2(0x104265, 0.0036)
  const sun = new T.DirectionalLight(0xe7f7ff, 3.1)
  sun.position.set(28, 55, 19)
  const studio = sun.position.clone()
  const rim = new T.DirectionalLight(0x58cfff, 4.1)
  rim.position.set(-50, 20, -38)
  const edge = new T.DirectionalLight(0xffaf69, 1.7)
  edge.position.set(52, 7, -10)
  world.add(sun, rim, edge, new T.HemisphereLight(0xa6e2ff, 0x4563af, 1.6))
  return (eye, globe) => {
    const h = Math.tan((camera.fov * Math.PI) / 360)
    uniforms.scale.value.set(h * camera.aspect, h)
    uniforms.basis.value.setFromMatrix4(camera.matrixWorld)
    uniforms.eye.value.set(eye.x % 10, 0, eye.z % 10)
    uniforms.altitude.value = eye.y + 7
    if (globe) {
      environment ??= skyEnvironment()
      world.environment = environment
    } else if (world.environment === environment) world.environment = null
    if (globe !== uniforms.globe.value) {
      sun.position.copy(globe ? sunlight : studio)
      rim.intensity = globe ? 1.05 : 4.1
      edge.intensity = globe ? 0.45 : 1.7
      uniforms.globe.value = globe
    }
    uniforms.observer.value.copy(eye)
    world.fog.density = globe ? 0.0003 : 0.0036
  }
}

// Analytic broad studio highlights in the specular lobe, in world space.
// The underlying BRDF, roughness, metalness and light response are Three PBR.
export function metal() {
  const m = new T.MeshStandardMaterial({ metalness: 0.56, roughness: 0.39 })
  m.onBeforeCompile = shader => {
    shader.vertexShader =
      'varying vec3 local; varying vec3 site;\n' +
      shader.vertexShader.replace(
        '#include <begin_vertex>',
        `
      #include <begin_vertex>
      local=position;
      #ifdef USE_INSTANCING
      site=(instanceMatrix*vec4(position,1.)).xyz;
      #else
      site=position;
      #endif`,
      )
    shader.fragmentShader =
      'varying vec3 local; varying vec3 site;\n' +
      shader.fragmentShader.replace(
        '#include <opaque_fragment>',
        `
    vec3 R=inverseTransformDirection(reflect(normalize(-vViewPosition),normal),viewMatrix);
    float strip=pow(max(0.,1.-abs(R.y-.28)),14.);
    float key=pow(max(0.,dot(R,normalize(vec3(-1.,.75,.35)))),8.);
    outgoingLight+=material.specularColor*(vec3(.14,.49,.83)*strip+vec3(.55,.83,.99)*key);
    // Shading inside the chassis and in the slots between blades.
    float shade=clamp(.69+local.y*.44,.4,1.)*smoothstep(-3.,2.4,site.y);
    float facing=1.-abs(dot(normal,normalize(vViewPosition)));
    outgoingLight*=.19+shade;
    outgoingLight+=vec3(.035,.12,.17)*pow(facing,3.);
    outgoingLight+=vec3(.01,.17,.27)*exp(-abs(site.y-4.56)*1.5)*.095;
    outgoingLight+=vec3(.01,.047,.115)*exp(-abs(site.y-.32)*2.);
    #include <opaque_fragment>`,
      )
  }
  return m
}
