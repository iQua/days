// Inspect the same decoded geometry and materials that the viewer will instance.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { Box3, Vector3 } from 'three';
import { GLTFLoader } from 'three/addons/loaders/GLTFLoader.js';
import { MeshoptDecoder } from 'three/addons/libs/meshopt_decoder.module.js';
import { checkSurfaces } from './surfaces.mjs';

const portsByModel = {
    'gpu-server': 8, gpu: 1, accelerator: 1, nic: 2,
    leaf: 32, spine: 64, 'wan-router': 12, host: 2, rack: 0,
};
const budgets = [60_000, 3_000, 96];
const activityMaterial = 'Activity';
const loader = new GLTFLoader().setMeshoptDecoder(MeshoptDecoder);

export function checkBudget(lod, triangles, primitives) {
    assert(triangles > 0 && triangles <= budgets[lod],
        `LOD${lod}: ${triangles} triangles, limit ${budgets[lod]}`);
    assert(lod !== 2 || primitives <= 3, `LOD2: ${primitives} primitives, limit 3`);
}

export function checkSize(bytes) {
    assert(bytes < 20_000_000, `${bytes} bytes, GLBs must total less than 20 MB`);
}

function coordinates(v) {
    const xyz = v.toArray();
    assert(xyz.every(Number.isFinite), 'nonfinite coordinates');
    return xyz.map(x => x === 0 ? 0 : x); // Canonicalize -0 for JSON.
}

function collectTriangles({ geometry, material }, faces) {
    const { attributes: { position, normal }, index } = geometry;
    assert(position.itemSize === 3 && normal?.itemSize === 3 && normal.count === position.count,
        'missing or incomplete vertex normals');
    const vertex = new Vector3();
    for (let i = 0; i < normal.count; i++) {
        assert(Math.abs(vertex.fromBufferAttribute(normal, i).length() - 1) < 0.01, 'invalid normal');
    }
    assert(index && index.count % 3 === 0, 'expected indexed triangles');
    for (const i of index.array) assert(i < position.count, 'index out of range');
    const points = Array.from({ length: position.count }, (_, i) =>
        new Vector3().fromBufferAttribute(position, i));
    for (let i = 0; i < index.count; i += 3) {
        const vertices = [points[index.getX(i)], points[index.getX(i + 1)], points[index.getX(i + 2)]];
        faces.push({ vertices, material });
    }
}

export async function inspect(glb, ports, lod) {
    assert(glb.toString('utf8', 0, 4) === 'glTF' && glb.readUInt32LE(4) === 2, 'expected GLB 2.0');
    assert.equal(glb.readUInt32LE(8), glb.length, 'invalid GLB length');
    assert.equal(glb.toString('utf8', 16, 20), 'JSON', 'missing JSON chunk');
    const json = JSON.parse(glb.toString('utf8', 20, 20 + glb.readUInt32LE(12)));
    assert.equal(json.asset.version, '2.0');
    assert(!json.images, 'embedded or linked images');
    assert(!json.textures, 'textures');
    assert(json.buffers.every(b => b.uri === undefined), 'external buffer');
    assert(json.bufferViews.some(v => v.extensions?.EXT_meshopt_compression), 'missing meshopt');
    assert(json.meshes.length === 1 && json.scenes.length === 1, 'expected one mesh in one scene');

    const { scene } = await loader.parseAsync(Uint8Array.from(glb).buffer, '');
    const box = new Box3().setFromObject(scene, true);
    const bounds = { min: coordinates(box.min), max: coordinates(box.max) };
    const anchors = {};
    for (let i = 0; i < ports; i++) {
        for (const direction of ['ingress', 'egress']) {
            const name = `port_${String(i).padStart(2, '0')}_${direction}`;
            const node = scene.getObjectByName(name);
            assert(node && !node.isMesh && !node.children.length, `missing empty ${name}`);
            anchors[name] = coordinates(node.getWorldPosition(new Vector3()));
        }
    }
    assert.equal(json.nodes.filter(n => n.name?.startsWith('port_')).length, 2 * ports,
        'unexpected port anchors');
    const positions = new Set(Object.values(anchors).map(xyz => xyz.join(',')));
    assert.equal(positions.size, 2 * ports, 'overlapping anchors');

    const faces = [];
    let primitives = 0, activity = 0;
    scene.traverse(node => {
        if (!node.isMesh) return;
        primitives++;
        collectTriangles(node, faces);
        const mat = node.material;
        if (mat.name === activityMaterial && mat.emissive.getHex() && mat.emissiveIntensity > 0) {
            activity++;
        }
    });
    assert.equal(activity, 1, 'expected one emissive Activity primitive');
    assert.equal(primitives, json.meshes[0].primitives.length, 'expected one instance of each primitive');
    const triangles = faces.length;
    checkBudget(lod, triangles, primitives);
    checkSurfaces(faces, lod < 2 ? anchors : undefined);
    return { anchors, triangles, primitives, bounds };
}

async function validate(write) {
    const out = fileURLToPath(new URL('../out/', import.meta.url));
    const files = readdirSync(out, { recursive: true }).filter(f => f.endsWith('.glb'));
    const models = {};
    let bytes = 0;
    for (const [id, ports] of Object.entries(portsByModel)) {
        const model = { ports, anchors: null, lods: [] };
        models[id] = model;
        for (const lod of budgets.keys()) {
            const file = `${id}-lod${lod}.glb`;
            const data = readFileSync(join(out, file));
            try {
                const { anchors, ...geometry } = await inspect(data, ports, lod);
                model.anchors ??= anchors;
                assert.deepEqual(anchors, model.anchors, 'anchors moved between LODs');
                const sha256 = createHash('sha256').update(data).digest('hex');
                model.lods.push({ file, ...geometry, bytes: data.length, sha256 });
                bytes += data.length;
            } catch (error) {
                throw new Error(`${file}: ${error.message}`, { cause: error });
            }
        }
    }
    assert.equal(files.length, Object.keys(models).length * budgets.length, 'unexpected GLBs');
    checkSize(bytes);
    const manifest = { version: 1, units: 'm', up: '+Y', front: '+Z', activityMaterial, models };
    const path = join(out, 'manifest.json');
    if (write) writeFileSync(path, JSON.stringify(manifest, null, 2) + '\n');
    else assert.deepEqual(JSON.parse(readFileSync(path, 'utf8')), manifest, 'stale manifest.json');
    console.log(`Validated ${files.length} GLBs, ${bytes} bytes`);
}

if (process.argv[1] === fileURLToPath(import.meta.url)) await validate(process.argv[2] === '--write');
