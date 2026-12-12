// Check the decoded triangles, including seams split by material or normal.
import { Box3, Ray, Triangle, Vector3 } from 'three';

const epsilon = 2e-7; // 0.2 micrometres, above float32 rounding at rack scale.

function face({ material, vertices }, index) {
    const normal = Triangle.getNormal(...vertices, new Vector3());
    if (!normal.lengthSq()) throw new Error(`degenerate triangle ${index}`);
    const edges = vertices.map((v, i) => new Vector3().subVectors(vertices[(i + 1) % 3], v));
    const box = new Box3().setFromPoints(vertices);
    return { material, vertices, normal, edges, box, bounds: box.clone() };
}

function component(f) {
    while (f.parent) {
        f.parent = f.parent.parent ?? f.parent;
        f = f.parent;
    }
    return f;
}

function onPlane(a, b) {
    const offset = a.normal.dot(a.vertices[0]);
    return b.vertices.every(v => Math.abs(a.normal.dot(v) - offset) <= epsilon);
}

// Separating axis test. A positive margin accepts contact within rounding
// error. A negative one requires interior overlap, excluding shared edges.
function separated(a, b, axis, margin) {
    const left = a.vertices.map(v => v.dot(axis));
    const right = b.vertices.map(v => v.dot(axis));
    return Math.max(...left) + margin < Math.min(...right)
        || Math.max(...right) + margin < Math.min(...left);
}

function overlap(a, b, coplanar, margin) {
    const axis = new Vector3();
    if (coplanar) {
        // In-plane edge normals of both triangles.
        for (const edge of [...a.edges, ...b.edges]) {
            axis.crossVectors(a.normal, edge).normalize();
            if (separated(a, b, axis, margin)) return false;
        }
    } else {
        if (separated(a, b, a.normal, margin) || separated(a, b, b.normal, margin)) return false;
        for (const u of a.edges) {
            for (const v of b.edges) {
                axis.crossVectors(u, v).normalize();
                if (separated(a, b, axis, margin)) return false;
            }
        }
    }
    return true;
}

// A cage may touch another part at its side but still lack a backing.
// Start just inside the lower lip. The supporting face must be reached
// before or at the rear of the cage, even on the small accelerator board.
function checkSocket(faces, name, [x, y, z], [right]) {
    const scale = (right - x) / .007; // Anchor spacing in details.socket.
    const origin = new Vector3(x, y - .00475 * scale, z - 2 * epsilon);
    const ray = new Ray(origin, new Vector3(0, 0, -1));
    const point = new Vector3();
    let backing = -Infinity, rear = -Infinity;
    for (const f of faces) {
        if (!ray.intersectsBox(f.box) || !ray.intersectTriangle(...f.vertices, false, point)) continue;
        if (f.normal.z > 0) backing = Math.max(backing, point.z);
        else rear = Math.max(rear, point.z);
    }
    if (!Number.isFinite(rear) || backing + epsilon < rear) {
        throw new Error(`gap behind ${name} socket`);
    }
}

function mm(point) {
    return point.toArray().map(v => (v * 1000).toFixed(4)).join(', ');
}

export function checkSurfaces(triangles, anchors = {}) {
    const faces = triangles.map(face);
    for (const [name, left] of Object.entries(anchors)) {
        if (name.endsWith('_ingress')) {
            const port = name.replace('_ingress', '');
            checkSocket(faces, port, left, anchors[`${port}_egress`]);
        }
    }

    // Sweep along X to prune pairs, then join touching triangles into components.
    faces.sort((a, b) => a.box.min.x - b.box.min.x);
    for (let i = 0; i < faces.length; i++) {
        const a = faces[i];
        const range = a.box.clone().expandByScalar(epsilon);
        for (let j = i + 1; j < faces.length; j++) {
            const b = faces[j];
            if (b.box.min.x > range.max.x) break;
            if (!range.intersectsBox(b.box)) continue;
            const left = component(a), right = component(b);
            const competing = a.material !== b.material && a.normal.dot(b.normal) > 0;
            if (left === right && !competing) continue;
            const coplanar = onPlane(a, b) && onPlane(b, a);
            if (competing && coplanar && overlap(a, b, true, -epsilon)) {
                const start = a.box.min.clone().max(b.box.min);
                throw new Error(`coplanar overlap between ${a.material.name} and ${b.material.name} near (${mm(start)}) mm`);
            }
            if (left !== right && overlap(a, b, coplanar, epsilon)) {
                right.parent = left;
                left.bounds.union(right.bounds);
            }
        }
    }
    // Raised legends and distant markings are intentionally single planes.
    const solids = faces.filter(f => !f.parent &&
        Math.min(...f.bounds.getSize(new Vector3()).toArray()) > epsilon);
    if (solids.length > 1) {
        const bounds = solids.map(f => `(${mm(f.bounds.min)}) to (${mm(f.bounds.max)}) mm`);
        throw new Error(`gap between disconnected parts: ${bounds.join(' and ')}`);
    }
}
