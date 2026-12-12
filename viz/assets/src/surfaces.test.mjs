import assert from 'node:assert/strict';
import test from 'node:test';
import { BoxGeometry, Vector3 } from 'three';
import { checkSurfaces } from './surfaces.mjs';

function box(name, x, y, z, width, height, depth) {
    const material = { name };
    const mesh = new BoxGeometry(width, height, depth).translate(x, y, z);
    const faces = [];
    for (let i = 0; i < mesh.index.count; i += 3) {
        const vertices = [0, 1, 2].map(j =>
            new Vector3().fromBufferAttribute(mesh.attributes.position, mesh.index.getX(i + j)));
        faces.push({ material, vertices });
    }
    return faces;
}

function rotate(faces) {
    const axis = new Vector3(1, 2, 3).normalize();
    for (const { vertices } of faces) {
        for (const vertex of vertices) vertex.applyAxisAngle(axis, .6);
    }
    return faces;
}

test('rejects partial overlaps on an oblique plane, even with different triangulations', () => {
    const faces = rotate([
        ...box('Titanium', 0, 0, 0, .04, .004, .04),
        ...box('Ceramic', .021, -.005, .015, .01, .014, .018),
    ]);
    assert.throws(() => checkSurfaces(faces), /coplanar/);
});

test('rejects shallow coplanar ends and accepts a recessed component on the same pad', () => {
    const pad = box('Copper', 0, 0, 0, .004, .00045, .003);
    const body = depth => box('Carbon', 0, .0005, 0, .002, .0009, depth);
    assert.throws(() => checkSurfaces([...pad, ...body(.003)]), /coplanar/);
    checkSurfaces([...pad, ...body(.0025)]);
});

test('distinguishes a flush joint from a gap even when bounding boxes overlap', () => {
    const joint = z => rotate([
        ...box('Carbon', 0, 0, 0, .04, .02, .115),
        ...box('Silver', 0, 0, z, .04, .02, .005),
    ]);
    checkSurfaces(joint(.060));
    assert.throws(() => checkSurfaces(joint(.0605)), /gap/);
});

test('detects missing socket backing even when a side bracket connects the cage', () => {
    const anchors = { port_00_ingress: [-.0035, 0, .063], port_00_egress: [.0035, 0, .063] };
    const assembly = [
        ...box('Carbon', 0, 0, 0, .04, .02, .115),
        ...box('Silver', 0, 0, .0605, .019, .011, .005),
        ...box('Titanium', .009, 0, .058, .003, .008, .003),
    ];
    checkSurfaces(assembly);
    assert.throws(() => checkSurfaces(assembly, anchors), /gap.*port_00/);
});
