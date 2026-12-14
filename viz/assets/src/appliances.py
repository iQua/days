"""Rack appliances, including an eight-cartridge compute chassis."""

from details import mark, number, row, screw, side_grille, socket
from geometry import FRONT, SIDE, TOP, rectangle

# Envelope height, depth, accent and front-panel socket count in each appliance.
CHASSIS = {
    'gpu-server': (169, 740, 'Lagoon', 8),
    'host': (85, 610, 'Titanium', 2),
    'leaf': (41, 355, 'Iris', 32),
    'spine': (130, 500, 'Iris', 64),
    'wan-router': (85, 310, 'Titanium', 12),
}


def shell(g, h, d, color, site):
    z, y = h / 2, -d / 2
    if g.lod == 2:
        g.box('Indigo', (0, 3, 0), (440, d - 6, h), 12)
        g.box(color, (0, y + 4, 0), (476, 5, h * .76))
        g.box('Activity', (0, y + 1, 0), (380, 2, h * .23))
        if site:
            for x in row(3, 130):
                g.decal(color, (x, d * .31, z + .3), rectangle(112, d * .21))
        elif color == 'Lagoon':
            for x in row(8, 50):
                g.decal(color, (x, y + 72, z + .3), rectangle(40, 108))
                g.decal(color, (x, 38, z + .3), rectangle(12, d * .58))
        else:
            g.decal(color, (-152, 0, z + .3), rectangle(88, d - 44, 9))
            mark(g, 38, 0, z + .3, 119, color)
        return

    g.box('Indigo', (0, 1, 0), (438, d - 14, h - 5), 7, 1.8)
    g.box('Carbon', (0, y + 9, 0), (434, 9, h - 8), 4, 1.2, FRONT)
    g.box('Titanium', (0, 1, -z + 2), (437, d - 9, 4), 6, 1)
    # Recess the lid 0.5 mm from each side and clear the underside of the trim.
    g.box('Titanium', (0, 1, z - 2.5), (437, d - 10, 4), 8, 1)
    g.box(color, (0, y + 3.7, z - 2.8), (421, 5, 4.2), 1.6, .7)
    if not site:
        g.box('Activity', (0, y + 1, z - 2.85), (143, 1, 1.25))
    for s in (-1, 1):
        # Recessed ears and captive screws on the 19-inch rail centres.
        g.box('Ceramic', (s * 224, y + 10, 0), (32, 14, h - 2), 5, 1.6, FRONT)
        g.box(color, (s * 212, y + 2.8, 0), (5, 4, h * .68), 1.7, .65, FRONT)
        if g.lod == 0:
            for dz in (-z + 10, z - 10):
                screw(g, s * 230, y + 2.8, dz, 4, FRONT)
            for dy in (y + 18, 0, -y - 18):
                screw(g, s * 211, dy, z - .35)
    if g.lod == 1:
        return
    side_grille(g, 438, d, h, color, marked=not site)
    # Rear fan trays, paired power inlets and extraction tabs.
    for x in row(6, 68):
        g.box('Carbon', (x, -y - 5, 0), (65, 6, h - 12), 3, .9, FRONT)
        if abs(x) == 170:
            g.box('Titanium', (x, -y - 2, 0), (40, 3, 24), 4, .6, FRONT)
            g.box('Socket', (x, -y - 1, 0), (34, 2, 19), 3, frame=FRONT)
            for dx in row(3, 8, x):
                g.box('Contact', (dx, -y, 0), (3, 1, 7))
        else:
            for dx in row(10, 5, x - 4):
                g.box('Titanium', (dx, -y - 2, 0), (2, 2, h - 20))
            g.box(color, (x + 25, -y - 1.5, 0), (4, 3, h - 22), 1, frame=FRONT)


def cover(g, h, d, color, ports):
    if g.lod == 2:
        return
    z = h / 2
    # Offset armour plates and colour-coded longitudinal service strip.
    g.box('Indigo', (0, 0, z - .6), (402, d - 39, 1.6), 14, .55)
    g.box(color, (-158, 0, z + .4), (83, d - 44, 1.6), 12, .55)
    g.box('Ceramic', (45, -d * .11, z + .4), (304, d * .63, 1.6), 12, .55)
    mark(g, -157, -d * .31, z + 1.4, 33, 'Indigo')
    if g.lod:
        return
    number(g, ports, -157, d * .29, z + 1.4, 25, 'Indigo', frame=TOP)
    for x in row(26, 11, 45):
        g.box('Socket', (x, d * .32, z + .4), (6, d * .15, 1), 2.5)
        g.box('Titanium', (x, d * .32, z + .96), (1.4, d * .13, .35))
    # Dual diagonal intake banks, stepped at the ends.
    for base in (-72, 63):
        for i in range(12):
            x = base + 9 * i
            length = d * (.115 - .005 * abs(5.5 - i))
            g.decal('Indigo', (x, -d * .10, z + 1.42),
                    [(-16, -length), (-11, -length), (16, length), (11, length)])
    for dx in row(4, 72, 45):
        g.decal('Titanium', (dx, -d * .36, z + 1.38), rectangle(60, 1.8))


def switch(g, h, d, color, ports):
    y = -d / 2
    rows = ports // 16
    pitch = 16 if rows == 2 else 29
    for r, z in enumerate(reversed(row(rows, pitch))):
        if g.lod != 2:
            for x in row(4, 99):
                g.box('Titanium', (x, y + 5.3, z), (95, 3, pitch - 1.3),
                      1.8, .52, FRONT)
                if rows == 4:
                    g.box('Indigo', (x, y + 3.9, z - 9.3), (92, 1, 6))
                    g.box(color, (x - 43, y + 3, z - 9.2), (4, 1, 4))
        for col in range(16):
            x = (col - 7.5) * 24 + (col // 4 - 1.5) * 3
            socket(g, x, y, z)
            if g.lod == 0 and rows == 4:
                number(g, 16 * r + col, x, y + 3.2, z - 9.3, 3.8)
            if g.lod == 0 and rows == 2:
                # Row index ticks sit beside the cage rather than on its lip.
                g.box('Lagoon', (x - 10.4, y + 3.5, z), (1, .8, 6))


def compute(g, h, d, color):
    y, z = -d / 2, h / 2
    for i, x in enumerate(row(8, 50)):
        socket(g, x, y, -48, 1.45)
        if g.lod == 2:
            continue
        g.box('Titanium', (x, y + 7.8, 0), (48, 7.2, 155), 5, 1.4, FRONT)
        g.box('Carbon', (x, y + 4.3, 12), (43, 3.7, 100), 5, 1, FRONT)
        g.box(color, (x, y + 3, -67), (39, 5, 11), 3, 1.2, FRONT)
        g.box('Activity', (x, y + 1.7, 48), (25, 2, 3))
        g.box('Indigo', (x, 0, z - .5), (47, d - 48, 3), 9, 1)
        g.box(color, (x, y + 66, z + .7), (42, 76, 1.6), 6, .6)
        g.box('Carbon', (x, 4, z + .6), (38, d - 237, 1.6), 6, .5)
        if g.lod:
            continue
        number(g, i, x, y + 2.25, -18, 12)
        for v in row(11, 3.8, 17):
            g.box('Titanium', (x, y + 2.4, v), (33, 2.4, 1.9), .8, .34, FRONT)
        screw(g, x, y + 4, 69, 3, FRONT)
        for dx in row(6, 5, x):
            g.box('Titanium', (dx, 4, z + 1.4), (2.4, d - 250, 1.8), .9, .5)
        for dy in (-120, 133):
            g.box('Carbon', (x, dy, z + 2.1), (42, 34, 1.8), 5, .55)
            g.box('Copper', (x, dy, z + 3), (33, 24, 1.6), 4, .6)
        mark(g, x, y + 62, z + 1.65, 18, 'Indigo')
        number(g, i, x, -y - 66, z + 1.3, 16, frame=TOP)


def site_lid(g, h, d, ports):
    """Folded steel panel with a service label, stiffening ribs and exhaust slots."""
    if g.lod == 2:
        return
    z = h / 2 - .5
    front = -d / 2
    for x in row(3, 130):
        for y in row(2, 44, d / 2 - 67):
            if g.lod:
                g.decal('Carbon', (x, y, z + .15), rectangle(112, 34))
                continue
            for u in row(19, 6, x):
                g.decal('Socket', (u, y, z + .12), rectangle(3.6, 34, 1.5))
                g.decal('Ceramic', (u + 1.96, y, z + .13), rectangle(.32, 31))
    for x in (-186, -60, 60, 186):
        g.box('Titanium', (x, -18, z + .2), (6, d - 211, 1.4), 2.5, .6)
    # Split flange at the front edge, with captive screws and slide latches.
    g.box('Indigo', (0, front + 25, z), (406, 1.1, .5))
    for x in (-142, 142):
        g.box('Carbon', (x, front + 16, z), (49, 14, 1), 3, .4)
        g.box('Titanium', (x, front + 16, z + .55), (41, 10, 1.3), 2, .55)
        if not g.lod:
            for y in row(3, 2.6, front + 16):
                g.box('Indigo', (x, y, z + 1.2), (28, .9, .6))
    if g.lod:
        return
    for x in row(5, 96):
        screw(g, x, d / 2 - 14, z + .15)
        screw(g, x, front + 32, z + .15)
    x, y = -125, front + 64
    g.decal('Stencil', (x, y, z + .15), rectangle(81, 37, 1.6))
    for i, u in enumerate(row(52, 1.35, x)):
        width = (.4, .98, .56, .38, .84, .46, .95)[i % 7]
        g.decal('Socket', (u, y - 8, z + .26), rectangle(width, 12))
    for v, width in zip(row(4, 3.5, y + 8), (46, 34, 42, 29)):
        g.decal('Indigo', (x - 35 + width / 2, v, z + .26), rectangle(width, 1.3))
    number(g, ports, x + 25, y + 8, z + .26, 10, 'Carbon', TOP)
    # High-temperature caution label beside the fan bank.
    g.decal('Contact', (146, 0, z + .15), [(-14, -12), (14, -12), (0, 12)])
    g.decal('Carbon', (146, 0, z + .25), rectangle(2.6, 9))
    g.decal('Carbon', (146, -7, z + .25), rectangle(2.6, 2.6))


def status(g, x, y):
    # Only the chassis lamp is driven by peak activity. The viewer places
    # independent link LEDs at the otherwise passive cage mouths.
    g.box('Indigo', (x, y + 4, 0), (23, 4, 56), 3, 1, FRONT)
    g.disc('Socket', (x, y + 2, 13), 8, 2, FRONT, 20)
    g.disc('Titanium', (x, y + 1.2, 13), 6, 1, FRONT, 20)
    for z, mat in [(-6, 'Power'), (-17, 'Activity')]:
        g.box('Socket', (x, y + 1.8, z), (12, 2, 6), 1.5, .6, FRONT)
        g.box(mat, (x, y + .85, z), (7, 1, 3), 1, .4, FRONT)


def host(g, d):
    y = -d / 2
    for z in (15, -15):
        socket(g, -172, y, z, 1.4, 'Socket')
    if g.lod == 2:
        return
    status(g, 183, y)
    for i, x in enumerate(row(8, 40, 7)):
        # Hot-swap carriers with a perforated intake above the extraction bail.
        g.box('Titanium', (x, y + 6, 0), (38, 5, 69), 3, 1, FRONT)
        g.box('Indigo', (x, y + 3.9, 0), (35, 4, 66), 3, .7, FRONT)
        g.box('Perforated', (x, y + 1.9, 14), (29, 1.4, 31), 1.6, .4, FRONT)
        g.box('Carbon', (x, y + 1.9, -17), (28, 2, 25), 2, .7, FRONT)
        g.box('Ceramic', (x, y + .9, -10), (26, 1.4, 5), 1, .5, FRONT)
        if not g.lod:
            number(g, i, x + 4, y + .75, -22, 7, 'Stencil')
            g.box('Contact', (x - 9, y + .85, -22), (3.5, 1, 8), 1, .4, FRONT)
            for z in row(4, 2.2, -22):
                g.box('Titanium', (x - 9, y + .31, z), (3, .3, .5))


def router(g, d):
    y = -d / 2
    for r, z in enumerate((15, -15)):
        for i, x in enumerate(row(6, 40, 54)):
            socket(g, x, y, z, 1.7, 'Socket')
            if not g.lod:
                number(g, 6 * r + i, x, y + 4.2, 2 * z, 5, 'Stencil')
    if g.lod == 2:
        return
    status(g, -86, y)
    g.box('Indigo', (-151, y + 5, 0), (96, 6, 66), 5, 1, FRONT)
    g.box('Perforated', (-151, y + 2, 0), (85, 2, 55), 3, .65, FRONT)
    if not g.lod:
        for x in (-195, -107):
            for z in (-28, 28):
                screw(g, x, y + 1.9, z, 2.5, FRONT)
        for z in row(10, 6.4):
            g.box('Titanium', (190, y + 4.5, z), (21, 3, 3.2), 1, .6, FRONT)


def appliance(g, name):
    h, d, color, ports = CHASSIS[name]
    site = name in ('host', 'wan-router')
    shell(g, h, d, color, site)
    if name == 'gpu-server':
        compute(g, h, d, color)
    elif site:
        site_lid(g, h, d, ports)
        if name == 'host':
            host(g, d)
        else:
            router(g, d)
    else:
        cover(g, h, d, color, ports)
        switch(g, h, d, color, ports)


def rack(g):
    """42U cabinet. Mounting positions on 44.45 mm centres."""
    for x in (-270.5, 270.5):
        for y in (-459, 459):
            g.box('Indigo', (x, y, 0), (59, 82, 1872), 0 if g.lod == 2 else 8, 3)
    for z in (-968, 968):
        g.box('Titanium', (0, 0, z), (600, 1000, 64), 0 if g.lod == 2 else 16, 6)
    if g.lod == 2:
        g.decal('Activity', (0, -501.5, 968), rectangle(380, 13), FRONT)
        g.box('Indigo', (0, 490, 0), (484, 8, 1860))
        for side in (-1, 1):
            g.decal('Indigo', (side * 296, 0, 0), rectangle(840, 1872)[::side], SIDE)
        return
    g.box('Activity', (0, -499, 968), (380, 5, 13))
    for x in (207, 222):
        g.disc('Power', (x, -500.5, 968), 4, 2, FRONT, 12)
    for side in (-1, 1):
        # Split exhaust doors clear the enlarged sleds. Leave the cold
        # side open for individual cartridge removal and optical breakouts.
        g.box('Indigo', (side * 294, 0, 0), (6, 844, 1868), 7, 2, SIDE)
        g.box('Carbon', (side * 122, 488, 0), (240, 7, 1866), 6, 2, FRONT)
        g.box('Perforated', (side * 124, 491, 0), (206, 3, 1814), 12, 1, FRONT)
        g.box('Titanium', (side * 12, 494, 0), (12, 9, 200), 4, 2, FRONT)
        for z in (-810, -240, 240, 810):
            g.box('Carbon', (side * 240, 495, z), (14, 9, 58), 2, 1, FRONT)
        x = 269 * side
        g.box('Carbon', (x, -498, 0), (48, 6, 1866), 5, 1, FRONT)
        g.box('Cobalt', (side * 287, -501, 0), (5, 4, 1850))
        g.box('Ceramic', (side * 231, -484, 0), (23, 10, 1868), 2, 1)
        for i, z in enumerate(row(42, 44.45), 1):
            g.decal('Titanium', (x - side * 4, -501.15, z), rectangle(23, 5), FRONT)
            if g.lod:
                continue
            if i % 3 == 0:
                number(g, i, x - side * 4, -502, z - 13, 10, 'Stencil')
                g.box('Cobalt', (x - side * 4, -501.7, z + 12), (27, 1.6, 4))
            for dz in (-15.875, 0, 15.875):
                g.box('Socket', (side * 231, -489, z + dz), (10, 1, 10), 1.5, frame=FRONT)
        for z in (-845, 0, 845):
            g.box('Titanium', (x, 0, z), (45, 871, 47), 5, 1.5)
            g.box('Cobalt', (side * 291, 0, z), (6, 361, 17))
            if not g.lod:
                for y in (-348, 348):
                    g.box('Carbon', (side * 286, y, z), (12, 120, 39), 6, 2, frame=SIDE)
        if not g.lod:
            for z in (-968, 968):
                screw(g, x, -500, z, 13, FRONT)
            for y in (-455, 455):
                screw(g, x, y, 1000, 11)
    if not g.lod:
        for i in range(3):
            for y in row(16, 17, (i - 1) * 300):
                g.box('Carbon', (0, y, 1000), (415, 8, 2), 3)
        mark(g, 0, -500.4, -968, 39, 'Carbon', FRONT)
