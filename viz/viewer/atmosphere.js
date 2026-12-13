import * as T from 'three'

// Infinite view rays, with the grid's phase reduced on the CPU. No sky
// texture and no finite plane edge to cross at grazing angles.
export function atmosphere(world, camera) {
  const uniforms = {
    basis: { value: new T.Matrix3() },
    scale: { value: new T.Vector2() },
    eye: { value: new T.Vector3() },
    altitude: { value: 0 },
    globe: { value: false },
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
    float grid(vec2 p){
      vec2 w=max(fwidth(p),vec2(.000001));
      vec2 g=abs(fract(p-.5)-.5)/w;
      return (1.-smoothstep(0.,1.25,min(g.x,g.y)))*(1.-smoothstep(.04,.5,max(w.x,w.y)));
    }
    void main(){
      vec3 v=normalize(ray);
      float t=-altitude/(abs(v.y)<.000001?.000001:v.y);
      vec3 color=vec3(.016,.032,.074);
      float haze=exp(-abs(v.y+.04)*4.);
      float light=clamp(.55+.45*dot(v,vec3(-.7,0.,-.7)),.0,1.);
      color+=haze*mix(vec3(.055,.05,.13),vec3(.035,.23,.31),light)*(globe?.25:1.);
      vec2 p=vec2(atan(v.x,v.z),asin(clamp(v.y,-1.,1.)));
      color+=vec3(.6,.84,1.)*stars(p*168.)*.83;
      if(t>0.&&!globe){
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
    uniforms.globe.value = globe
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
