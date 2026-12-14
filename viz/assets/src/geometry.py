"""Hard-surface primitives. Author in millimetres, bake one mesh in metres."""

import math

import bpy

# Local (u, v, extrusion) frames. Blender front is -Y, glTF front is +Z.
TOP, FRONT, SIDE = 'top', 'front', 'side'


def orient(frame, v):
    u, w, h = v
    if frame == FRONT:
        return u, -h, w
    if frame == SIDE:
        return h, u, w
    return v


def rectangle(w, h, cut=0):
    x, y = w / 2, h / 2
    if not cut:
        return [(-x, -y), (x, -y), (x, y), (-x, y)]
    assert 0 < cut < min(x, y)
    return [(-x + cut, -y), (x - cut, -y), (x, -y + cut), (x, y - cut),
            (x - cut, y), (-x + cut, y), (-x, y - cut), (-x, -y + cut)]


def circle(r, n):
    return [(r * math.cos(i * math.tau / n), r * math.sin(i * math.tau / n))
            for i in range(n)]


# sRGB, metallic, roughness. The lens is the only emissive material.
PALETTE = {
    'Ceramic': ('c2ced9', .48, .27),
    'Titanium': ('657993', .74, .32),
    'Silver': ('e1e7e9', .88, .23),
    'Indigo': ('26344a', .57, .34),
    'Carbon': ('141d2d', .25, .38),
    'Perforated': ('44484d', .58, .42),
    'Stencil': ('e1e1da', .04, .56),
    'Power': ('477c43', .10, .27),
    'Socket': ('050919', .08, .46),
    'Contact': ('ffa74c', .76, .22),
    'Copper': ('cd6539', .72, .28),
    'Board': ('0e4145', .24, .35),
    'Lagoon': ('10ccb9', .42, .26),
    'Iris': ('8770fc', .39, .27),
    'Saffron': ('ff7021', .35, .29),
    'Cobalt': ('338cff', .43, .28),
    'Activity': ('57faff', .10, .20),
}


def material(name):
    color, metal, rough = PALETTE[name]
    rgba = [((x / 255 + .055) / 1.055) ** 2.4 for x in bytes.fromhex(color)] + [1]
    mat = bpy.data.materials.new(name)
    mat.use_backface_culling = True
    inputs = mat.node_tree.nodes.get('Principled BSDF').inputs
    inputs['Base Color'].default_value = rgba
    inputs['Metallic'].default_value = metal
    inputs['Roughness'].default_value = rough
    if name == 'Activity':
        inputs['Emission Color'].default_value = (.025, .82, 1, 1)
        inputs['Emission Strength'].default_value = 3.0
    return mat


class Geometry:
    def __init__(self, lod):
        self.lod = lod
        self.vertices = []
        self.faces = []
        self.slots = {}
        self.indices = []
        self.normals = []
        self.smooth = []
        self.ports = []

    def face(self, mat, ids, normals=None):
        self.faces.append(ids)
        self.smooth.append(normals is not None)
        self.indices.append(self.slots.setdefault(mat, len(self.slots)))
        # Zero tells Blender to retain the exact face normal.
        self.normals.extend(normals or [(0, 0, 0)] * len(ids))

    def loop(self, center, frame, points, height):
        start = len(self.vertices)
        for u, v in points:
            xyz = orient(frame, (u, v, height))
            self.vertices.append(tuple((x + y) / 1000 for x, y in zip(center, xyz)))
        return list(range(start, len(self.vertices)))

    def decal(self, mat, center, points, frame=TOP):
        """A raised, solid-colour polygon for markings and distant detail."""
        self.face(mat, self.loop(center, frame, points, 0))

    def loft(self, mat, center, frame, sections, *, round_wall=False, closed=False):
        """Extrude matching contours. A closed profile leaves an actual aperture.

        Each section is (outline, height, normal angle above horizontal or None).
        Flat caps never borrow a bevel normal from a triangulated neighbour.
        """
        rings = [self.loop(center, frame, p, h) for p, h, _ in sections]
        if not closed:
            self.face(mat, rings[0][::-1])
            self.face(mat, rings[-1])
        n = len(rings[0])
        for a in range(len(rings) if closed else len(rings) - 1):
            b = (a + 1) % len(rings)
            outline, _, start = sections[a]
            end = sections[b][2]
            for i in range(n):
                j = (i + 1) % n
                normals = None
                if start is not None and end is not None and abs(start - end) < math.pi:
                    u, v = outline[i]
                    x, y = outline[j]
                    side = math.atan2(u - x, y - v)
                    normals = []
                    for k, tilt in ((i, start), (j, start), (j, end), (i, end)):
                        angle = k * math.tau / n if round_wall else side
                        r = math.cos(tilt)
                        normals.append(orient(frame, (r * math.cos(angle),
                                                      r * math.sin(angle), math.sin(tilt))))
                self.face(mat, [rings[a][i], rings[a][j], rings[b][j], rings[b][i]], normals)

    def box(self, mat, center, size, cut=0, bevel=0, frame=TOP):
        w, d, h = size
        if frame == FRONT:
            d, h = h, d
        elif frame == SIDE:
            w, d, h = d, h, w
        assert min(w, d, h) > 2 * bevel
        if self.lod or not bevel:
            p = rectangle(w, d, cut)
            self.loft(mat, center, frame, [(p, -h / 2, None), (p, h / 2, None)])
            return
        # Two tangent quarter-rounds, with a straight land in between.
        sections = []
        for sign in (-1, 1):
            for step in range(3):
                a = (step - (2 if sign < 0 else 0)) * math.pi / 4
                inset = bevel * (1 - math.cos(a))
                c = cut - (2 - math.sqrt(2)) * inset if cut else 0
                p = rectangle(w - 2 * inset, d - 2 * inset, c)
                sections.append((p, sign * (h / 2 - bevel) + bevel * math.sin(a), a))
        self.loft(mat, center, frame, sections)

    def disc(self, mat, center, r, thickness, frame=TOP, n=32, bore=0):
        p = circle(r, n)
        h = thickness / 2
        rings = [(p, -h, 0), (p, h, 0)]
        if bore:
            q = circle(bore, n)
            rings += [(q, h, math.pi), (q, -h, math.pi)]
        if n <= 8:
            rings = [(p, h, None) for p, h, _ in rings]
        self.loft(mat, center, frame, rings, round_wall=True, closed=bool(bore))

    def build(self, name):
        mesh = bpy.data.meshes.new(name)
        mesh.from_pydata(self.vertices, [], self.faces)
        for slot in self.slots:
            mesh.materials.append(material(slot))
        mesh.polygons.foreach_set('material_index', self.indices)
        mesh.polygons.foreach_set('use_smooth', self.smooth)
        mesh.normals_split_custom_set(self.normals)
        mesh.update()
        obj = bpy.data.objects.new(name, mesh)
        bpy.context.scene.collection.objects.link(obj)
        for i, (x, y, z, separation) in enumerate(self.ports):
            for side, direction in [(-1, 'ingress'), (1, 'egress')]:
                empty = bpy.data.objects.new(f'port_{i:02}_{direction}', None)
                empty.location = ((x + side * separation / 2) / 1000, y / 1000, z / 1000)
                empty.empty_display_size = .002
                bpy.context.scene.collection.objects.link(empty)
        print(f'{name} LOD{self.lod}: {len(mesh.loop_triangles)} triangles, '
              f'{len(self.slots)} primitives, {len(self.ports)} ports', flush=True)
        return obj
