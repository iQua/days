import * as T from 'three'
import { HDRLoader } from 'three/addons/loaders/HDRLoader.js'
import { RoomEnvironment } from 'three/addons/environments/RoomEnvironment.js'

async function optional(name) {
  try {
    const response = await fetch('/hall-cache/' + name + '.bin')
    if (response.status !== 200) return null
    if (name === 'environment') {
      const hdr = new HDRLoader().parse(await response.arrayBuffer())
      const texture = new T.DataTexture(hdr.data, hdr.width, hdr.height, T.RGBAFormat, hdr.type)
      texture.flipY = hdr.flipY
      texture.minFilter = texture.magFilter = T.LinearFilter
      texture.needsUpdate = true
      return texture
    }
    const image = await createImageBitmap(await response.blob(), {
      imageOrientation: 'flipY',
      colorSpaceConversion: 'none',
    })
    const texture = new T.Texture(image)
    if (name === 'diffuse') texture.colorSpace = T.SRGBColorSpace
    texture.wrapS = texture.wrapT = T.RepeatWrapping
    texture.anisotropy = 4
    texture.needsUpdate = true
    return texture
  } catch {
    // A partial cache or an unreadable local file still permits flight.
    return null
  }
}

// Lifetime is the viewer's, shared across dictionary and attempt changes.
export async function hallMaps(renderer) {
  const [hdr, map, normalMap, arm] = await Promise.all(
    ['environment', 'diffuse', 'normal', 'arm'].map(optional),
  )
  const pmrem = new T.PMREMGenerator(renderer)
  const source = hdr ?? new RoomEnvironment()
  const environment = hdr ? pmrem.fromEquirectangular(hdr) : pmrem.fromScene(source)
  source.dispose()
  pmrem.dispose()
  return { environment: environment.texture, floor: { map, normalMap, aoMap: arm, roughnessMap: arm } }
}

export function roomLights(layer, span, size, normalBias) {
  const key = new T.DirectionalLight(0xf1f7ff, 1.85)
  const fill = new T.DirectionalLight(0xdceeff, 1.68)
  key.position.set(-0.26, 1, 0.52).multiplyScalar(span)
  fill.position.set(0.2, 0.36, -0.92)
  fill.target = key.target
  layer.add(key, key.target, fill, new T.HemisphereLight(0xeaf5ff, 0xafbed1, 0.45))
  if (!size) return
  const shadow = key.shadow
  key.castShadow = true
  shadow.mapSize.setScalar(size)
  shadow.radius = 3.5
  shadow.normalBias = normalBias
  const extent = 0.72 * span
  Object.assign(shadow.camera, {
    left: -extent,
    right: extent,
    top: extent,
    bottom: -extent,
    near: 0.1,
    far: 2 * span,
  })
  shadow.camera.updateProjectionMatrix()
}

export function hallLights(layer, hall, fleet, size) {
  roomLights(layer, Math.max(hall.width, hall.depth), size, 0.045)
  if (!size) return
  // Racks outside the view frustum cast shadows too. Use the full cabinet
  // envelopes so shadows never pop with the compacted on-screen LODs.
  const racks = fleet.filter(device => device.id === 'rack')
  const material = new T.MeshBasicMaterial({ colorWrite: false, depthWrite: false, shadowSide: T.FrontSide })
  const boxes = new T.InstancedMesh(new T.BoxGeometry(2.38, 7.94, 3.82), material, racks.length)
  const matrix = new T.Matrix4()
  racks.forEach(({ point }, i) => boxes.setMatrixAt(i, matrix.setPosition(point)))
  boxes.castShadow = true
  layer.add(boxes)
}
