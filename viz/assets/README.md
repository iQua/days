# Days hardware

Load [the manifest](out/manifest.json) and the binary glTF 2.0 files in
[out/](out/). The simulator consumes none of these files. Only asset authors
need Blender and Node.

## Runtime contract v1

Every file has one mesh at identity, with one indexed triangle primitive per
material. Positions are in **metres**, right-handed, **+Y up, +Z out of the
front panel, +X to the right** when facing it. The pivot is the design centre
of the chassis, board or frame. Protrusions can make the exact bounds slightly
asymmetric. Do not re-centre the geometry on a per-LOD bounding box.

`models[id].lods[level]` gives the file relative to the manifest, file byte
length, SHA-256 of the complete GLB, primitive and triangle counts and the
decoded local `bounds.min` and `bounds.max` as XYZ triples. The labels in this
table are the model IDs. Counts are triangles per instance.

| ID | Physical arrangement, seen from the front | LOD0 | LOD1 | LOD2 |
|---|---|---:|---:|---:|
| `gpu-server` | 4U, eight GPU sleds with one port each | 31,894 | 1,832 | 84 |
| `gpu` | Dual-fan GPU sled with extraction handles, one fabric port | 22,094 | 2,124 | 80 |
| `accelerator` | Compute module with six memory stacks, one port | 10,626 | 902 | 68 |
| `nic` | Two front cages | 6,126 | 1,250 | 64 |
| `leaf` | 1U top-of-rack switch, 2 rows × 16 | 29,972 | 1,090 | 64 |
| `spine` | 3U core switch, 4 rows × 16 | 57,256 | 2,210 | 64 |
| `wan-router` | 2U router, 2 rows × 6 | 18,535 | 1,040 | 58 |
| `host` | 2U server, eight drive carriers and 2 vertically stacked ports | 14,553 | 1,944 | 58 |
| `rack` | 42U cabinet with split rear doors, no network ports | 15,402 | 1,260 | 90 |
| **Budget** | **Per file** | **60,000** | **3,000** | **96** |

Use LOD0 for inspection, LOD1 for nearby equipment and LOD2 for the fleet.
A starting point is to crossfade at projected long edges of 400 and 90
pixels. LOD2 uses at most three primitives, so 2,048 distant instances of
one model need at most three instanced draws per pass and 196,608 triangles
under the budget. Reuse one geometry and material per primitive. Do not
clone the scene and its empty nodes for each device.

### Link attachment

`models[id].ports` counts full-duplex sockets. Number from 00 in row-major
order, left to right across the top row first. Each socket has two empty
nodes, for example `port_03_ingress` (left optical path) and
`port_03_egress` (right). Their origins lie on the mouth plane. Directions
are relative to the device. A directed link runs from the sender's egress
to the receiver's ingress. The positive Z axis points outward at both ends.

`models[id].anchors` maps these same names to local XYZ triples shared by
all LODs. Transform them by the same instance and parent matrices as the
mesh. Use a stable mapping from topology endpoints to socket ordinals.
A display ordinal is independent of the wire LinkId. If the graph exceeds
the physical port count, show an explicit fan-out or aggregation.

### Loading and activity

Each GLB requires `EXT_meshopt_compression`. The decoder ships with Three.js.
With the manifest URL resolved against the page, load the selected level as
follows.

```js
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { MeshoptDecoder } from 'three/addons/libs/meshopt_decoder.module.js';

const loader = new GLTFLoader().setMeshoptDecoder(MeshoptDecoder);
const manifest = await (await fetch(manifestURL)).json();
const { file } = manifest.models.leaf.lods[2];
const { scene } = await loader.loadAsync(new URL(file, manifestURL).href);
```

The single material named `Activity` drives the lenses and light pipe.
Its authored cyan emission is a preview colour. Supply an instance-specific
emission value in the viewer shader for device activity. Mutating a shared
material tints the whole batch. Use the anchors for separate directional
overlays. Clear tentative emission on INVALIDATE or disconnect. Only END
confirms the winning attempt. These files contain no traffic data, images,
textures, animation tracks or external buffers. Port legends, contacts,
grille inserts, lights and markings are geometry. The viewer shades the
`Perforated` inserts on doors, GPU bezels, router intakes and server carriers with a filtered
hexagonal pattern at LOD0 and LOD1. The dark backing is opaque for picking.
At these levels the viewer also lights the green `Power` lenses steadily.
These pilot lamps are a chassis detail independent of traffic measurements.
The `wan-router` and `host` models reserve `Activity` for the chassis lamp.
Their optical cages stay dark until the viewer draws individual link LEDs.

## Rebuild and verify

Run from `viz/assets/`. The reference export uses Blender **5.3.1**
(`6dba84d904e6`, macOS arm64), Node **26.3.0** and Three.js **0.186.0**.
Authoring coordinates use millimetres and Blender +Z up, with the front at
−Y. The builder bakes metres into the vertices, exports Y-up and raises
the bundled Meshopt filter precision to 24 bits to retain sub-mm detail.

```sh
npm ci
npm test
B=/Applications/Blender.app/Contents/MacOS/Blender
"$B" --background --factory-startup -t 3 --python-exit-code 1 --python src/build.py
npm run manifest
npm test
git diff --exit-code -- out
```

Append `-- leaf spine` to the Blender command to regenerate a subset.
`npm run manifest` validates and records the decoded geometry. `npm test`
runs guard tests, decodes every model with the viewer loader, and compares
the regenerated manifest to the committed file without rewriting it. The
combined GLB budget is strictly below 20,000,000 bytes.

Both commands check the decoded triangles on every model and LOD. They
reject partial coplanar overlaps between different materials facing the
same way. Shared edges and opposing faces at flush joints are valid.
Triangle contact tests require one connected assembly of solid parts,
allowing raised planar markings. The tolerance is 0.2 µm. At LOD0 and
LOD1 a ray through each socket's lower lip also checks for backing at the
rear of the cage. LOD2 omits the individual cages.

## Previews

Choose an evidence directory outside this repository. The script imports
the compressed files, renders Cycles stills and generates a six-second
Eevee H.264 turntable for each model.

```sh
"$B" --background --factory-startup -t 3 --python-exit-code 1 \
  --python src/preview.py -- "$PREVIEW_DIR"
```

Use `--models gpu nic` or `--shots far medium-lod mid close 1000x turn`
after the directory to select outputs. Far uses LOD2, medium-lod uses LOD1
and the remaining views use LOD0. The 1000x camera frames one thousandth
of the far view's orthographic width, aimed at a small machined detail.
