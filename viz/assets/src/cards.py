"""Compute and network cards. All fan blades, die stacks and edge contacts are mesh."""

import math

from mathutils import Vector

from details import mark, row, screw, socket
from geometry import FRONT, TOP, circle, rectangle


def fan(g, x):
    # Recessed turbine with a double-lipped shroud and swept, pitched blades.
    n = 128 if not g.lod else 18
    g.disc('Socket', (x, 0, 10.3), 54, 5, TOP, n)
    g.disc('Titanium', (x, 0, 15), 55, 9, TOP, n, 50)
    if g.lod == 0:
        g.disc('Silver', (x, 0, 19.5), 54, .6, TOP, n, 53)
        g.disc('Lagoon', (x, 0, 18.8), 50.7, 1, TOP, n, 49.8)
        for blade in range(13):
            sections = []
            for i in range(33):
                t = i / 32
                radius = 14 + t * 34.8
                angle = blade * math.tau / 13 + .65 * t ** 1.5
                half = .18 - t * .03
                ring = []
                for delta, z in [(-half, 14.2), (half, 17.9), (half, 18.7), (-half, 15)]:
                    a = angle + delta
                    ring.append(len(g.vertices))
                    g.vertices.append(((x + radius * math.cos(a)) / 1000,
                                       radius * math.sin(a) / 1000, z / 1000))
                sections.append(ring)
            g.face('Indigo', sections[0][::-1])
            g.face('Indigo', sections[-1])

            def point(section, k):
                return Vector(g.vertices[section[k]])

            for edge in range(4):
                # Smooth along the sweep, keep a sharp leading and trailing edge.
                normals = []
                for i, ring in enumerate(sections):
                    before = sections[max(0, i-1)]
                    after = sections[min(i+1, len(sections)-1)]
                    across = point(ring, edge) - point(ring, edge-1)
                    normals.append([across.cross(point(after, k) - point(before, k)).normalized()
                                    for k in (edge-1, edge)])
                for i, (near, far) in enumerate(zip(sections, sections[1:])):
                    g.face('Titanium' if edge == 0 else 'Indigo',
                           [near[edge-1], near[edge], far[edge], far[edge-1]],
                           normals[i] + normals[i+1][::-1])
    else:
        for i in range(10):
            a = math.tau * i / 10
            g.decal('Indigo', (x, 0, 15),
                    [(r * math.cos(a + da), r * math.sin(a + da))
                     for r, da in [(13, 0), (48, .48), (48, .86), (13, .43)]])
    g.disc('Carbon', (x, 0, 16), 16.5, 8, TOP, n)
    g.disc('Lagoon', (x, 0, 20), 15.2, .55, TOP, n, 14.4)
    mark(g, x, 0, 20.06, 11, 'Ceramic')


def gpu(g):
    socket(g, 0, -63, -5)
    if g.lod == 2:
        g.box('Indigo', (0, 0, 0), (280, 124, 40), 14)
        for x in (-66, 66):
            g.decal('Lagoon', (x, 0, 20.2), circle(49, 12))
            g.decal('Indigo', (x, 0, 20.3), circle(35, 10))
        for side in (-1, 1):
            g.decal('Activity', (side * 94, -63.5, 8), circle(3, 8), FRONT)
            g.decal('Lagoon', (side * 118, -63, -1), rectangle(6, 26), FRONT)
        return
    g.box('Titanium', (0, 0, -17), (278, 119, 6), 12, 1.2)
    g.box('Board', (0, 0, -13), (274, 114, 2), 9)
    # Seat the cage 0.5 mm into the backing and step below the side fins.
    g.box('Carbon', (0, 0, -3.2), (275, 117, 18.4), 10, 1)
    g.box('Ceramic', (0, 1.5, 7), (280, 121, 9), 14, 2)
    g.box('Indigo', (0, 0, 11), (260, 117, 3), 15, 1)
    for x in (-65, 65):
        fan(g, x)
        g.box('Titanium', (x, 58, -4), (115, 4, 15))
        if not g.lod:
            for dx in row(30, 3.6, x):
                g.box('Socket', (dx, 60, -4), (2, 1, 11))
            for s in (-1, 1):
                screw(g, x * 1.81, s * 44, 12.5)
            g.box('Copper', (x, 0, -19.75), (82, 91, 1.8), 9, .6)
    for side in (-1, 1):
        # Front bezel, vent insert, recessed carrier ears and extraction bail.
        g.box('Indigo', (side * 57, -60, -1), (93, 4.4, 35), 3, .85, FRONT)
        g.box('Perforated', (side * 50, -62.2, -1), (72, 1.4, 29), 2, .42, FRONT)
        g.box('Socket', (side * 94, -62, 8), (11, 1.5, 6), 2, .45, FRONT)
        g.box('Activity', (side * 94, -62.7, 8), (7, 1, 2.8), 1, .4, FRONT)
        g.box('Carbon', (side * 118, -57.25, -1), (28, 5, 34), 3, 1, FRONT)
        for z in (-13, 11):
            g.box('Titanium', (side * 118, -61, z), (10, 4, 5), 1, .6, FRONT)
        g.box('Titanium', (side * 118, -62.5, -1), (7, 1.8, 24), 1, .65, FRONT)
        if side == 1:
            g.box('Socket', (94, -62.15, -12), (9, 1.1, 3), 1, .35, FRONT)
            g.box('Power', (94, -62.7, -12), (5.4, .7, 2.1), .9, .25, FRONT)
        else:
            g.box('Contact', (-94, -62.15, -12), (9, 1.1, 3), 1, .35, FRONT)
        if not g.lod:
            screw(g, side * 94, -62.3, -3, 3, FRONT)
            for z in row(5, 2, -1):
                g.box('Carbon', (side * 118, -63.4, z), (6, .2, .8))
        for y in row(19, 5):
            g.box('Titanium', (side * 135, y, -4), (7, 2.8, 16))
        g.box('Lagoon', (0, side * 35, 13), (12, 36, 5), 5, 1)
    if not g.lod:
        # Inspection label with a printed bar pattern on the port-side insert.
        g.box('Stencil', (-66, -62.95, 8), (29, .26, 5.2), .5, frame=FRONT)
        for i, x in enumerate(row(21, 1.2, -66)):
            width = (.34, .76, .35, .49, .37, .7, .55, .32)[i % 8]
            g.decal('Socket', (x, -63.14, 8), rectangle(width, 3.65), FRONT)


def package(g, x, y, z, w, h):
    g.box('Socket', (x, y, z), (w, h, 1.6), 1.5, .45)
    g.box('Titanium', (x, y, z + .84), (w - 1.6, h - 1.6, .9), 1, .29)
    if g.lod:
        return
    for dx in row(3, (w - 2.8) / 3, x):
        for dy in row(4, (h - 2.8) / 4, y):
            g.box('Indigo', (dx, dy, z + 1.35), ((w - 3.9) / 3, (h - 4) / 4, .22), .24)


def accelerator(g):
    socket(g, 0, -63, -1.5, .84)
    if g.lod == 2:
        g.box('Board', (0, 0, -4), (104, 125, 11), 6)
        g.box('Copper', (0, 2, 4), (78, 80, 7), 7)
        g.box('Activity', (0, 2, 8), (35, 33, 1))
        return
    g.box('Titanium', (0, 1, -8), (103, 123, 3.2), 6, .75)
    g.box('Board', (0, 1, -5.5), (102, 122, 2), 6)
    g.box('Carbon', (0, 2, -2), (85, 85, 5.5), 8, 1)
    g.box('Copper', (0, 2, .85), (80, 80, 3.25), 8, .8)
    g.box('Contact', (0, 2, 2.65), (71, 71, .95), 3, .3)
    g.box('Silver', (0, 2, 3.05), (68, 68, 1.15), 2, .25)
    g.box('Indigo', (0, 2, 3.7), (64, 64, .83), 2, .27)
    for side in (-1, 1):
        for dy in row(3, 18, 2):
            package(g, side * 22.8, dy, 4.6, 12, 15.5)
        g.box('Lagoon', (0, 2 + side * 21, 4.45), (30, 2, 1))
        for dy in (-49, 51):
            g.disc('Titanium', (side * 40, dy, -3.3), 6, 3, n=16)
            if not g.lod:
                screw(g, side * 40, dy, -1.7, 4)
        if g.lod:
            continue
        for y in row(21, 3.7, 2):
            for x in row(2, 3, side * 46):
                g.box('Contact', (x, y, -3.95), (2.1, 2.85, 1.2))
                g.box('Carbon', (x, y, -3.5), (1.35, 2.95, 1.1))
        for x in row(12, 4.8):
            y = 2 + side * 51
            if side == 1 or abs(x) > 11:
                g.box('Indigo', (x, y, -2.9), (4.1, 11, 3.5), .8, .45)
                g.box('Titanium', (x, y, -1), (3, 2.1, .5))
        for y in row(4, 2, 2 + side * 27):
            for x in row(13, 2.2):
                g.box('Contact', (x, y, 4.25), (1.4, 1.2, .5))
    g.box('Socket', (0, 2, 5), (31, 37, 2.3), 3, .7)
    g.box('Activity', (0, 2, 6.1), (29, 35, 1.3), 2, .38)
    g.box('Indigo', (0, 2, 6.75), (27, 33, 1.1), 2, .4)
    mark(g, 0, 2, 7.32, 12, 'Silver')


def nic(g):
    for x in (-17, 17):
        socket(g, x, -84, .5, 1.32)
    if g.lod == 2:
        g.box('Board', (0, 0, -8), (77, 157, 5))
        g.box('Titanium', (0, 5, 0), (53, 62, 19), 6)
        g.box('Titanium', (0, -80.5, 0), (92, 6, 27))
        g.box('Activity', (0, -83.5, 0), (73, 1, 7))
        return
    g.box('Board', (0, 0, -9.5), (76, 157, 2.4), 4, .45)
    g.box('Titanium', (0, -79, 0), (94, 2.4, 28), 3, .6, FRONT)
    g.box('Silver', (-45, -74, 0), (3, 10, 27), 1)
    g.box('Silver', (0, 6, -5.5), (56, 63, 5.7), 4, 1)
    g.box('Carbon', (0, 6, -1), (51, 60, 4.5), 3, .8)
    for x in row(15, 3.3):
        g.box('Titanium', (x, 6, 4), (1.65, 59, 13), .65, .35)
    g.box('Lagoon', (0, 6, 10.4), (53, 15, 1.8), 3, .55)
    mark(g, 0, 6, 11.4, 9, 'Carbon')
    for side in (-1, 1):
        g.box('Silver', (side * 17, -57, 0), (27, 45, 16), 2, .9)
        g.box('Indigo', (side * 17, -58, 8), (20, 34, 1.2), 2)
        g.box('Activity', (side * 17, -69, 8.65), (13, 2.5, .6))
        for x in (-32, 32):
            g.disc('Contact', (x, 6 + side * 26, -8), 3.4, .8, n=16)
            if not g.lod:
                screw(g, x, 6 + side * 26, -7.55)
        for y in row(4, 5.3, 55):
            g.box('Carbon', (side * 20, y, -6.7), (14.5, 4.4, 3.4), .85, .4)
    g.box('Board', (40, 15, -9.5), (11, 88, 1.9))
    if g.lod:
        g.box('Contact', (42, 15, -8.45), (6, 85, .4))
        return
    for y in row(56, 1.5, 15):
        if not -19 < y < -16:
            g.box('Contact', (42, y, -9.45), (6.7, 1, 2.14))
    for y in row(15, 7, 8):
        if abs(abs(y - 6) - 26) < 6:
            continue
        for x in (-34, 34):
            g.box('Copper', (x, y, -8.2), (4, 3, .45))
            g.box('Carbon', (x, y, -7.7), (2, 2.5, .9))
    for x in row(12, 1.4):
        g.decal('Contact', (x, 55, -8.2),
                [(-.23, -17), (.23, -17), (.23, 16), (-.23, 16)])
