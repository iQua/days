"""Shared machined details and front-panel conventions."""

import math

from geometry import FRONT, SIDE, TOP, circle, rectangle


def row(n, pitch, center=0):
    return [center + (i - (n - 1) / 2) * pitch for i in range(n)]


def screw(g, x, y, z, r=2.4, frame=TOP):
    g.disc('Titanium', (x, y, z), r, .55, frame, 16)
    g.disc('Socket', (x, y - .30 if frame == FRONT else y,
                      z + .30 if frame == TOP else z), r * .54, .12, frame, 6)


def mark(g, x, y, z, height, mat, frame=TOP):
    """Three inclined cuts stamped on lids, hubs and ejectors."""
    for i in (-1, 0, 1):
        u = i * .41
        points = [((a + u) * height, b * height)
                  for a, b in [(-.34, -.5), (-.08, -.5), (.34, .5), (.08, .5)]]
        g.decal(mat, (x, y, z), points, frame)


def number(g, value, x, y, z, height, mat='Ceramic', frame=FRONT):
    # Numeric legends are cut polygons, independent of installed fonts.
    segments = ('abcdef', 'bc', 'abged', 'abgcd', 'fgbc',
                'afgcd', 'afgecd', 'abc', 'abcdefg', 'abfgcd')
    centers = [(0, .46), (.25, .23), (.25, -.23), (0, -.46),
               (-.25, -.23), (-.25, .23), (0, 0)]
    for dx, digit in zip((-.375, .375), f'{value:02}'):
        for letter in segments[int(digit)]:
            u, v = centers[ord(letter) - ord('a')]
            points = rectangle(.37, .083, .027) if u == 0 else rectangle(.083, .33, .027)
            g.decal(mat, (x, y, z), [((a + u + dx) * height, (b + v) * height)
                                     for a, b in points], frame)


def socket(g, x, y, z, scale=1, lens='Activity'):
    """y is the mouth plane. Both optical paths point out along Blender -Y."""
    g.ports.append((x, y, z, 7 * scale))
    if g.lod == 2:
        return
    if g.lod == 1:
        g.box('Titanium', (x, y + 2.5, z), (19 * scale, 5, 11 * scale))
        g.decal('Socket', (x, y - .04, z), rectangle(16 * scale, 8 * scale), FRONT)
        g.decal(lens, (x, y - .08, z + 3 * scale), rectangle(10 * scale, scale), FRONT)
        return

    def profile(w, h, depth, cut):
        return rectangle(w * scale, h * scale, cut * scale), -depth, None

    # Folded steel shroud, bright leading bevel and recessed black throat.
    g.loft('Silver', (x, y, z), FRONT, [
        profile(19, 11, 5, 1.3), profile(19, 11, .4, 1.3),
        profile(18.2, 10.2, 0, 1.1), profile(16.8, 8.8, 0, .8),
        profile(16.2, 8.2, .5, .6), profile(16.2, 8.2, 5, .6)
    ], closed=True)
    g.box('Socket', (x, y + 3.8, z), (16.6 * scale, .78, 8.6 * scale))
    for side in (-1, 1):
        dx = x + side * 3.5 * scale
        g.box('Indigo', (dx, y + 3.7, z), (6.7 * scale, 1.35, 6 * scale),
              .75 * scale, frame=FRONT)
        # Stepped optical insert. Share the rims so the contact between
        # successive metals stays watertight at macro scale.
        center = (dx, y, z)
        radius0, depth0 = 2.42 * scale, 3.04
        rim = g.loop(center, FRONT, circle(radius0, 32), -depth0)
        for mat, radius, depth in [('Titanium', 2.15, 2.59), ('Silver', 1.82, 2.59),
                                   ('Socket', .97, 2.9)]:
            inner = g.loop(center, FRONT, circle(radius * scale, 32), -depth)
            angle = math.atan2(depth0 - depth, radius0 - radius * scale)
            normals = [(u, -math.cos(angle), v) for u, v in circle(math.sin(angle), 32)]
            for i in range(32):
                a, b = normals[i-1], normals[i]
                g.face(mat, [rim[i-1], rim[i], inner[i], inner[i-1]], [a, b, b, a])
            rim, radius0, depth0 = inner, radius * scale, depth
        g.face(lens, rim)
    for u in row(8, 1.45, 0):
        g.box('Contact', (x + u * scale, y + 2.65, z - 3.90 * scale),
              (.69 * scale, 2.4, .48 * scale))
    g.box(lens, (x, y - .04, z + 4.75 * scale), (6.6 * scale, .18, .44 * scale))


def side_grille(g, width, depth, height, color, *, marked=True):
    for side in (-1, 1):
        x = (width / 2 + .35) * side
        g.box('Carbon', (x, depth * .17, 0), (1, depth * .48, height * .58), 4, frame=SIDE)
        for y in row(23, depth * .019, depth * .17):
            g.box('Titanium', (x + .7 * side, y, 0), (1.6, depth * .008, height * .48),
                  1, frame=SIDE)
        g.box(color, (x, -depth * .36, 0), (1.2, depth * .12, height * .32), 3, frame=SIDE)
        if side == 1 and marked:
            mark(g, x + .7, -depth * .36, 0, height * .21, 'Indigo', SIDE)
