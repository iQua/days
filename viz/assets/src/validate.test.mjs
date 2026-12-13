import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { checkBudget, checkSize, inspect } from './validate.mjs';

for (const [lod, limit] of [60_000, 3_000, 96].entries()) {
    test(`LOD${lod} accepts exactly ${limit} triangles and rejects one more`, () => {
        checkBudget(lod, limit, 3);
        assert.throws(() => checkBudget(lod, limit + 1, 3), /triangles/);
    });
}

test('LOD2 allows at most three primitives', () => {
    assert.throws(() => checkBudget(2, 96, 4), /primitives/);
});

test('the GLBs together must be strictly under 20 MB', () => {
    checkSize(19_999_999);
    assert.throws(() => checkSize(20_000_000), /bytes/);
});

// Mutate the packed model in memory, leaving its binary payload intact.
for (const [pattern, mutate] of [
    [/images/, json => { json.images = [{ uri: 'test.png' }]; }],
    [/textures/, json => { json.textures = [{ source: 0 }]; }],
    [/external/, json => { json.buffers[0].uri = 'test.bin'; }],
    [/port_00_ingress/, json => { json.nodes.find(n => n.name === 'port_00_ingress').name = 'other'; }],
    [/overlapping anchors/, json => {
        const input = json.nodes.find(n => n.name === 'port_00_ingress');
        json.nodes.find(n => n.name === 'port_00_egress').translation = input.translation;
    }],
    [/Activity/, json => { json.materials.find(m => m.name === 'Activity').name = 'other'; }],
]) {
    test(`rejects invalid ${pattern.source}`, async () => {
        const glb = readFileSync(new URL('../out/gpu-lod2.glb', import.meta.url));
        const end = 20 + glb.readUInt32LE(12);
        const json = JSON.parse(glb.toString('utf8', 20, end));
        mutate(json);
        const chunk = Buffer.from(JSON.stringify(json));
        const pad = Buffer.alloc((-chunk.length) & 3, 32);
        const bad = Buffer.concat([glb.subarray(0, 20), chunk, pad, glb.subarray(end)]);
        bad.writeUInt32LE(bad.length, 8);
        bad.writeUInt32LE(chunk.length + pad.length, 12);
        await assert.rejects(inspect(bad, 1, 2), pattern);
    });
}

test('the deployed chassis fit their rack pitches at every LOD', async () => {
    for (const [id, ports, units] of [
        ['gpu-server', 8, 4], ['host', 2, 2], ['leaf', 32, 1], ['spine', 64, 3], ['wan-router', 12, 2],
    ]) {
        for (let lod = 0; lod < 3; lod++) {
            const data = readFileSync(new URL(`../out/${id}-lod${lod}.glb`, import.meta.url));
            const { bounds } = await inspect(data, ports, lod);
            assert(Math.max(bounds.max[1], -bounds.min[1]) <= units * .04445 / 2, `${id} LOD${lod} exceeds ${units}U`);
        }
    }
});
