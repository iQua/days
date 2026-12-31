"""The diagrams in the documentation of Days. See ../README.md."""

import math
from pathlib import Path

from style import MUTED, ROLE, WIDTH, arrow, bend, build, known, mark, rule, text, tile, width

HERE = Path(__file__).resolve().parent


# The events of six devices in three rounds. Every engine runs these 17 events.
ROUNDS = ((1, 1, 1, 0, 1, 1), (1, 0, 1, 1, 2, 1), (1, 1, 0, 1, 1, 1))


def architecture(E):
    gap, step = 38, 15

    # From the scenario to a checked image.
    h = 76
    tile(E, 0, 0, 140, h, "plain", "Scenario\n(TOML)")
    tile(E, 188, 0, 190, h, "plain")
    text(E, 283, 22, "Compiler")
    known(E, 283, 51, "part")
    x = 426
    tile(E, x, 0, WIDTH - x, h, "plain", "SimulationImage\ntables, first events")
    arrow(E, 144, h / 2, 184, h / 2)
    arrow(E, 382, h / 2, 422, h / 2)
    y = h + gap
    arrow(E, (x + WIDTH) / 2, h + 3, (x + WIDTH) / 2, y - 3)
    tile(E, 0, y, WIDTH, 48, "plain")
    text(E, WIDTH / 2 - 84, y + 24, "Validator")
    known(E, WIDTH / 2 + 48, y + 24, "part")

    # The engines, side by side.
    y += 48
    top = y + gap
    left, space = 40, 14
    w = (WIDTH - left - 3 * space) / 4
    events = sum(map(sum, ROUNDS))
    first = top + 54
    bottom = first + (events - 1) * step + 18
    names = ("Serial", "Multicore", "Metal", "CUDA")
    centre = [left + w / 2 + i * (w + space) for i in range(4)]
    for x, name in zip(centre, names, strict=True):
        tile(E, x - w / 2, top, w, bottom - top, name.lower())
        text(E, x, top + 23, name)
        arrow(E, x, y + 3, x, top - 3)

    # Events side by side, and a line at the end of each round.
    def rounds(i, lanes, pitch):
        role, y = names[i].lower(), first
        for row in ROUNDS:
            load = [sum(row[d] for d in lane) for lane in lanes]
            for lane, n in enumerate(load):
                for k in range(n):
                    dx = (lane - (len(lanes) - 1) / 2) * pitch
                    mark(E, centre[i] + dx, y + k * step, role, round_=i > 1)
            y += max(load) * step - 2
            rule(E, centre[i] - w / 2 + 14, y, centre[i] + w / 2 - 14, y, ROLE[role][0])
            y += step - 2
        return y

    low = rounds(1, ((0, 1), (2, 3), (4, 5)), 38)
    text(E, centre[1], low + 30, "threads,\nin rounds")
    known(E, centre[1], low + 80, "proved")
    for i in (2, 3):
        rounds(i, [(d,) for d in range(6)], 20)
        text(E, centre[i], low + 30, "kernels,\nin rounds")
        known(E, centre[i], low + 80, "tested")

    # Serial: one event after another.
    x = centre[0] - w / 2 + 22
    rule(E, x, first, x, first + (events - 1) * step, ROLE["serial"][0])
    for k in range(events):
        mark(E, x, first + k * step, "serial")
    text(E, centre[0] + 15, low + 30, "one event\nat a time")
    known(E, centre[0] + 15, low + 80, "proved")

    # Run time, downwards.
    middle, half = (top + bottom) / 2, width("run time") / 2 + 8
    rule(E, 12, top + 2, 12, middle - half, MUTED)
    arrow(E, 12, middle + half, 12, bottom - 2, MUTED)
    text(E, 12, middle, "run time", MUTED)["angle"] = 1.5 * math.pi

    for x in centre:
        arrow(E, x, bottom + 3, x, bottom + gap - 3)
    label = "One result, the same on every engine"
    tile(E, left, bottom + gap, WIDTH - left, 48, "plain", label)


def proofs(E):
    w, h = 300, 64
    right = WIDTH - w
    rows = (
        (0, "RFC, standard\nor paper", "Specification\nin Lean", "compared\nby people"),
        (right, "Rust code\nof Days", "The same code\nin Lean", "Charon\nand Aeneas"),
    )
    y2 = h + 66
    y = y2 + h + 38
    for x, source, lean, how in rows:
        tile(E, x, 0, w, h, "plain", source)
        tile(E, x, y2, w, h, "plain", lean)
        arrow(E, x + w / 2, h + 3, x + w / 2, y2 - 3)
        text(E, x + w / 2 + 14, h + 33, how, align="left")
        arrow(E, x + w / 2, y2 + h + 3, x + w / 2, y - 3)

    # What is proved: about one step, a serial run and a multicore run.
    size, step = 64, 15
    for i, (role, label) in enumerate(
        (
            ("plain", "One step of the code\nis as specified"),
            ("serial", "Every protocol step of a\nserial run is as specified"),
            ("multicore", "A multicore run returns\nthe same result"),
        )
    ):
        tile(E, 0, y, WIDTH, size, role)
        middle, x = y + size / 2, 26
        if i == 0:
            mark(E, x + 4 * step, middle, "ink")
        if i == 1:
            rule(E, x, middle, x + 8 * step, middle, ROLE[role][0])
            for k in range(9):
                mark(E, x + k * step, middle, role)
        if i == 2:
            for row in ((2, 1, 2), (1, 2, 1)):
                for lane, n in enumerate(row):
                    for k in range(n):
                        mark(E, x + 15 + k * step, middle + (lane - 1) * step, role)
                x += 15 + 2 * step - 1
                rule(E, x, middle - 22, x, middle + 22, ROLE[role][0])
                x += 1
        text(E, 190, middle, label, align="left")
        known(E, WIDTH - 72, middle, "proved")
        if i < 2:
            arrow(E, WIDTH / 2, y + size + 3, WIDTH / 2, y + size + 35)
        y += size + 38


def leanguard(E):
    # The run, and what it writes.
    w, h, row = 256, 64, 30
    tile(E, 0, 0, w, h, "serial", "Run of the\nserial engine")
    arrow(E, w / 2, h + 3, w / 2, h + 35)
    y = h + 38
    bottom = y + 60 + 5 * row
    tile(E, 0, y, w, bottom - y, "plain")
    text(E, w / 2, y + 30, "Certificate: one row\nper protocol step")
    y += 60
    third = w / 3
    line = ROLE["plain"][0]
    for i in range(5):
        rule(E, 0, y + i * row, w, y + i * row, line, w=1)
    for i, name in enumerate(("time", "event", "state")):
        x = (i + 0.5) * third
        text(E, x, y + row / 2, name)
        if i:
            rule(E, i * third, y, i * third, bottom, line, w=1)
        for k in range(1, 5):
            mark(E, x, y + (k + 0.5) * row, "plain", w=40 - 7 * ((i + k) % 3), h=8)

    # The part that is trusted.
    x, height = 324, bottom - 64 - 38
    w = WIDTH - x
    middle = 126 + (height - 24 - 126) / 2
    tile(E, x, 0, w, height, "guard")
    text(E, x + w / 2, 24, "Lean, trusted")
    tile(E, x + 28, 46, w - 56, 44, "empty", "Reference model")
    arrow(E, x + w / 2, 93, x + w / 2, 123)
    tile(E, x + 28, 126, w - 56, height - 24 - 126, "empty", "Checker replays\nthe rows")
    arrow(E, 260, middle, x + 24, middle)

    # Its answers.
    y, left = height + 38, 130
    tile(E, x, y, left, h, "guard", "ACCEPT")
    tile(E, x + left + 20, y, w - left - 20, h, "refused", "REJECT, with the\nfirst wrong row")
    for centre in (x + left / 2, x + (w + left + 20) / 2):
        arrow(E, centre, height + 3, centre, y - 3)


def visualization(E):
    h, gap = 56, 38
    ys = [i * (h + gap) for i in range(5)]
    a, b, c = (0, 166), (222, 226), (504, 176)

    def at(column, i, role, label, rows=1):
        x, w = column
        tile(E, x, ys[i], w, h + (rows - 1) * (h + gap), role, label)

    def go(first, i, second):
        arrow(E, sum(first) + 4, ys[i] + h / 2, second[0] - 4, ys[i] + h / 2)

    at(a, 0, "plain", "Scenario\n(TOML)")
    at(b, 0, "days", "days-viz record")
    at(c, 0, "plain", ".dvz file")
    at(b, 1, "days", "days-viz serve")
    at(c, 1, "plain", "Viewer\nin Chrome", rows=2)
    at(a, 2, "days", "Live run", rows=3)
    at(b, 2, "days", "days-viz serve --live")
    at(b, 3, "days", "days-viz record --live")
    at(c, 3, "plain", ".dvz file or\nstandard output")
    at(b, 4, "plain", "Your program")
    for first, i, second in (
        (a, 0, b),
        (b, 0, c),
        (b, 1, c),
        (a, 2, b),
        (b, 2, c),
        (a, 3, b),
        (b, 3, c),
        (a, 4, b),
    ):
        go(first, i, second)
    # The recorded file, back to the program that replays it.
    x, y, turn = c[0] + c[1] / 2, b[0] + b[1] / 2, h + gap / 2 - 6
    bend(E, ((x, h + 3), (x, turn), (y, turn), (y, ys[1] - 3)))
    # The viewer also opens the file itself.
    x = c[0] + 0.82 * c[1]
    arrow(E, x, h + 4, x, ys[1] - 4)


def partitions(E, w, height):
    """The backgrounds of two partitions, w wide, at the left and the right."""
    for i, x in enumerate((0, WIDTH - w)):
        tile(E, x, 0, w, height, "plain")
        text(E, x + w / 2, 24, f"Partition {i}")


def partition_cut(E):
    w, edge, inner = 330, 16, 14
    port = (w - 2 * edge - 3 * inner) / 2, 56
    spine = 46
    leaf = spine + port[1] + 2 * inner + 60
    host = leaf + 36 + port[1] + inner + 38
    partitions(E, w, host + 46 + edge)

    # The spine switch lies on the cut. Coloured boxes are processes.
    tile(E, edge, spine, WIDTH - 2 * edge, port[1] + 2 * inner, "empty")
    text(E, WIDTH / 2, spine + inner + port[1] / 2, "Switch S")
    centre = []
    for i, x in enumerate((edge, WIDTH - w + edge)):
        tile(E, x, leaf, w - 2 * edge, 36 + port[1] + inner, "empty")
        ports = [x + inner + k * (port[0] + inner) for k in (0, 1)]
        centre.append([left + port[0] / 2 for left in ports])
        text(E, centre[i][0], leaf + 19, f"Switch L{i}")
        tile(E, ports[i], spine + inner, *port, "switch", f"Port to L{i}")
        labels = (f"Port to\nhost {2 * i + 1}", "Port to S")
        for left, label in zip(ports, labels[:: 1 - 2 * i], strict=True):
            tile(E, left, leaf + 36, *port, "switch", label)
        tile(E, x, host, w - 2 * edge, 46, "host", f"Host {2 * i + 1}")

    # The way of a packet from host 1 to host 3.
    up, down = centre[0][1], centre[1][1] + 24
    low, turn = spine + inner + port[1] + 3, leaf - 30
    arrow(E, up, host - 3, up, leaf + 36 + port[1] + 3)
    bend(E, ((up, leaf + 33), (up, turn), (down - 48, turn), (down - 48, low)))
    arrow(E, down, low, down, leaf + 33)
    arrow(E, down, leaf + 36 + port[1] + 3, down, host - 3)


def partition_exchange(E):
    w, edge, h, gap = 240, 14, 60, 38
    ys = [46 + i * (h + gap) for i in range(4)]
    partitions(E, w, ys[-1] + h + edge)
    steps = (
        "Round r:\nhandles its events",
        "Sends a message,\nreceives one",
        "Computes the\nnext horizon",
        "Round r + 1:\nhandles its events",
    )
    for x in (0, WIDTH - w):
        for i, (y, label) in enumerate(zip(ys, steps, strict=True)):
            tile(E, x + edge, y, w - 2 * edge, h, "empty", label)
            if i:
                arrow(E, x + w / 2, y - gap + 3, x + w / 2, y - 3)

    middle = [y + h / 2 for y in ys]
    text(E, WIDTH / 2, middle[2], "the same horizon")
    left, right = w - edge + 4, WIDTH - w + edge - 4
    arrow(E, left, middle[1] - 10, right, middle[1] - 10)
    arrow(E, right, middle[1] + 10, left, middle[1] + 10)
    text(E, WIDTH / 2, middle[1] - 38, "earliest time,\nevents for 1")
    text(E, WIDTH / 2, middle[1] + 38, "earliest time,\nevents for 0")


def slots(E):
    """The same eleven events in slots of 1 us and in rounds with a least delay of 3 us."""
    events = (0.2, 0.5, 0.8, 1.3, 1.7, 2.5, 8.3, 8.7, 9.3, 9.7, 10.5)
    left, h, space = 104, 56, 34

    def x(us):
        return left + us * (WIDTH - left - 2) / 12

    for i, (name, spans) in enumerate(
        (
            ("Slots", [(k, k + 1) for k in range(12)]),
            ("Rounds", [(0.2, 3.2), (8.3, 11.3)]),
        )
    ):
        y = i * (h + space)
        text(E, 88, y + h / 2, name, align="right")
        rule(E, left, y + h / 2, WIDTH, y + h / 2, MUTED, w=1)
        for a, b in spans:
            tile(E, x(a) + 1 - 8 * i, y, x(b) - x(a) - 2, h, "plain", radius=0)
        for t in events:
            mark(E, x(t), y + h / 2, "multicore")
    y = 2 * h + space + 24
    for us in range(0, 12, 2):
        text(E, x(us), y, str(us), MUTED)
    text(E, WIDTH - 20, y, "µs", MUTED)


def shape(E, points, role):
    """A filled shape without an outline of its own."""
    x, y = points[0]
    points = [[px - x, py - y] for px, py in (*points, points[0])]
    line, _, solid = ROLE[role]
    s = rule(E, x, y, x, y, line, w=1)
    xs, ys = [p[0] for p in points], [p[1] for p in points]
    s.update(points=points, width=max(xs) - min(xs), height=max(ys) - min(ys))
    s.update(backgroundColor=solid, fillStyle="solid")
    return s


def packet(E):
    # Two hosts send to a third one.
    h, y = 56, 42
    for i, top in enumerate((0, 2 * y)):
        tile(E, 0, top, 88, h, "host", f"Host {i}")
        tile(E, 128, top, 178, h, "switch", f"Switch {i},\nport to switch 2")
        arrow(E, 91, top + h / 2, 125, top + h / 2)
        arrow(E, 309, top + h / 2, 355, y + h / 2 + 14 * (2 * i - 1))
    tile(E, 358, y, 178, h, "switch", "Switch 2,\nport to host 2")
    tile(E, 592, y, 88, h, "host", "Host 2")
    arrow(E, 539, y + h / 2, 589, y + h / 2)

    # The first packet of host 1 in place and time, with the one of host 0 before it.
    left, top, step = 104, 206, 92
    rows = [top + i * step for i in range(4)]

    def x(ns):
        return left + ns * (WIDTH - left - 24) / 3400

    for name, y in zip(("Host 1", "Switch 1", "Switch 2", "Host 2"), rows, strict=True):
        text(E, 88, y, name, align="right")
    legs = ((0, "flow1", 0, 80), (1, "flow1", 580, 80), (2, "flow0", 1160, 80), (2, "flow1", 1240, 80))
    for row, role, start, ns in legs:
        a, b, up, down = x(start), x(start + ns), rows[row], rows[row + 1]
        fly = x(500) - x(0)
        shape(E, ((a, up), (b, up), (b + fly, down), (a + fly, down)), role)
    for row, start in ((3, 1820), (2, 2326), (1, 2832)):
        rule(E, x(start), rows[row], x(start + 506), rows[row - 1], ROLE["flow1"][0], w=3)
    for y in rows:
        rule(E, left, y, WIDTH, y, MUTED)
    text(E, x(330) + 10, (rows[0] + rows[1]) / 2 - 12, "Packet of host 1, 1,000 bytes", align="left")
    text(E, x(1240) + 14, rows[2] - 18, "waits 80 ns", align="left")
    text(E, x(1240) - 18, rows[2] + 50, "Packet of\nhost 0", align="right")
    text(E, x(2580) + 12, (rows[2] + rows[3]) / 2, "ACK, 64 bytes", align="left")

    # The time.
    y = rows[3]
    for ns in (0, 1160, 1820, 3338):
        rule(E, x(ns), y, x(ns), y + 8, MUTED)
        text(E, x(ns) if ns else x(ns) + 4, y + 24, f"{ns:,}")
    text(E, x(2580), y + 24, "time in ns", MUTED)


def round_(E):
    """The rounds of the three hosts. The times are those of a run."""
    pair = [580 + 80 * k for k in range(5)]
    busy = (
        ("Host 0", "host", [80 * k for k in range(5)]),
        ("Host 1", "host", [80 * k for k in range(5)]),
        ("Switch 0", "switch", pair),
        ("Switch 1", "switch", pair),
        ("Switch 2", "switch", [1160 + 80 * k for k in range(9)]),
        ("Host 2", "host", [t for k in range(6) for t in (1740 + 80 * k, 1746 + 80 * k)]),
    )
    left, step, first = 104, 44, 64
    bottom = first + 5 * step + 28

    def x(ns):
        return left + ns * (WIDTH - left) / 2240

    for i, start in enumerate((0, 580, 1160, 1720)):
        tile(E, x(start) - 7, 0, x(506) - x(0) + 1, bottom, "plain", radius=0)
        text(E, x(start + 253) - 6, 22, f"Round {i + 1}")
        text(E, x(start) + 4 if start else x(start), bottom + 20, f"{start:,}")
    text(E, WIDTH - 40, bottom + 20, "ns", MUTED)
    rows = {}
    for i, (name, role, times) in enumerate(busy):
        y = rows[name] = first + i * step
        text(E, 88, y, name, align="right")
        rule(E, left, y, WIDTH, y, MUTED, w=1)
        for t in times:
            mark(E, x(t), y, role)
    # The first packet of host 0, from process to process.
    way = ((0, "Host 0", "Switch 0"), (580, "Switch 0", "Switch 2"), (1160, "Switch 2", "Host 2"))
    for start, a, b in way:
        arrow(E, x(start) + 3, rows[a] + 8, x(start + 580) - 4, rows[b] - 9)


def rail_fabric(E):
    """Eight GPUs in four servers: two rails, two segments, two spines."""
    gap, pad = 10, 5
    server = (WIDTH - 3 * gap) / 4
    gpu = (server - 3 * pad) / 2
    rails = ("flow0", "flow1")
    leaf_y, server_y, h = 152, 304, 48

    def left(i):
        return i * (server + gap)

    spines = [WIDTH / 2 + 170 * side for side in (-1, 1)]
    leaves = [left(i) + server / 2 for i in range(4)]
    for i, x in enumerate(leaves):
        for s in spines:
            rule(E, s, h, x, leaf_y, MUTED)
        for k in range(2):  # the two servers of its segment
            g = 4 * (i // 2) + 2 * k + i % 2
            at = left(g // 2) + pad + (g % 2) * (gpu + pad) + gpu / 2
            rule(E, x, leaf_y + h, at, server_y + pad, ROLE[rails[i % 2]][0], w=3)
    for i, s in enumerate(spines):
        tile(E, s - 60, 0, 120, h, "switch", f"Spine {i}")
    for i, x in enumerate(leaves):
        tile(E, x - 60, leaf_y, 120, h, "switch", f"Leaf {i}")
    for i in range(4):
        tile(E, left(i), server_y, server, 104, "plain")
        text(E, left(i) + server / 2, server_y + 82, f"Server {i}")
        for k in range(2):
            x = left(i) + pad + k * (gpu + pad)
            tile(E, x, server_y + pad, gpu, h, rails[k])
            text(E, x + gpu / 2, server_y + pad + h / 2, f"GPU {2 * i + k}")
    for i, name in enumerate(("Segment 0", "Segment 1")):
        a, b = left(2 * i), left(2 * i + 1) + server
        rule(E, a, server_y + 122, b, server_y + 122, MUTED)
        text(E, (a + b) / 2, server_y + 142, name)


# In which order five schedulers send the packets of two flows. A has 1,500 bytes, B has 500.
ORDERS = {
    "FIFO": "BBBBABBBABBBABBBABBBABBA",
    "SP": "BBBBBBBBBBBBBBBBBBAAAAAA",
    "WFQ": "BBBBBBABBBBBBABBBBBBAAAA",
    "DRR": "BABBBBBBABBBBBBABBBBBAAA",
    "WRR": "BBABBABBABBABBABBABBBBBB",
}


def port(E):
    # A port of a switch.
    h, y = 64, 58
    tile(E, 96, 0, WIDTH - 96 - 74, 150, "switch")
    text(E, 112, 22, "Egress port", align="left")
    tile(E, 116, y, 90, h, "plain", "Fits?")
    tile(E, 246, y, 150, h, "empty")
    tile(E, 436, y, 124, h, "plain", "Scheduler")
    text(E, 321, 22, "Queue")
    middle = y + h / 2
    x = 386
    for role in ("flow1", "flow0", "flow1", "flow1", "flow0"):
        w = 39 if role == "flow0" else 13
        mark(E, x - w / 2, middle, role, w, 34)
        x -= w + 4
    arrow(E, 72, middle, 112, middle)
    mark(E, 20, middle, "flow0", 39, 34)
    mark(E, 52, middle, "flow1", 13, 34)
    for a, b in ((210, 242), (400, 432), (564, 632)):
        arrow(E, a, middle, b, middle)
    text(E, 660, middle, "Link")
    arrow(E, 161, y + h + 3, 161, 178)
    text(E, 161, 194, "no: dropped or trimmed")

    # What leaves it.
    left, top, step = 84, 262, 48
    unit = (WIDTH - left) / 36
    for i, (name, order) in enumerate(ORDERS.items()):
        y = top + i * step
        text(E, 0, y, name, align="left")
        x = left
        for packet in order:
            w = unit * (3 if packet == "A" else 1)
            mark(E, x + w / 2, y, "flow0" if packet == "A" else "flow1", w, 30)
            x += w
    y = top + 5 * step - 14
    arrow(E, left, y, WIDTH, y, MUTED)
    text(E, left, y + 20, "time on the link", MUTED, align="left")
    x = WIDTH - 312
    for role, w, name in (("flow0", 39, "flow 0"), ("flow1", 13, "flow 1")):
        mark(E, x + w / 2, y + 22, role, w, 24)
        text(E, x + w + 10, y + 22, name, align="left")
        x += 176


def collectives(E):
    """Who sends to whom among four GPUs, in four algorithms of an all-reduce."""
    w, h, r = 318, 244, 23  # a panel, and half of a GPU
    first, second = ROLE["flow0"][0], ROLE["flow1"][0]

    def panel(column, row, title):
        x, y = column * (WIDTH - w), row * (h + 22)
        tile(E, x, y, w, h, "plain")
        text(E, x + w / 2, y + 22, title)
        return x, y

    def gpus(places):
        for i, (x, y) in places.items():
            tile(E, x - r, y - r, 2 * r, 2 * r, "host", str(i))

    def link(a, b, colour, both=False):
        (x, y), (u, v) = a, b
        d = ((u - x) ** 2 + (v - y) ** 2) ** 0.5
        k = (r + 5) / max(abs(u - x), abs(v - y)) * d  # leave at the edge of the box
        dx, dy = (u - x) / d * k, (v - y) / d * k
        arrow(E, x + dx, y + dy, u - dx, v - dy, colour, both=both)

    def square(x, y, order):
        corners = [(x + 72, y + 78), (x + w - 72, y + 78), (x + w - 72, y + 196), (x + 72, y + 196)]
        return dict(zip(order, corners, strict=True))

    x, y = panel(0, 0, "Ring")
    at = square(x, y, (0, 1, 2, 3))
    gpus(at)
    for i in range(4):
        link(at[i], at[(i + 1) % 4], first)

    x, y = panel(1, 0, "Two trees")
    for side, (root, relay, leaves), colour in (
        (0, (0, 2, (1, 3)), first),
        (1, (3, 1, (0, 2)), second),
    ):
        c = x + 82 + side * 154
        at = {root: (c, y + 66), relay: (c, y + 134), leaves[0]: (c - 38, y + 205)}
        at[leaves[1]] = (c + 38, y + 205)
        for a, b in ((root, relay), (relay, leaves[0]), (relay, leaves[1])):
            rule(E, *at[a], *at[b], colour, w=3)
        gpus(at)

    for column, title, names in (
        (0, "Halving and doubling", ("first and last step", "in between")),
        (1, "Hierarchical", ("within a server", "network")),
    ):
        x, y = panel(column, 1, title)
        at = square(x, y - 10, (0, 1, 3, 2))
        if column:
            for k in (0, 1):
                tile(E, x + 36, at[2 * k][1] - r - 8, w - 72, 2 * r + 16, "empty")
        gpus(at)
        for a, b in ((0, 1), (2, 3)):
            link(at[a], at[b], first, both=True)
        for a, b in ((0, 2), (1, 3)):
            link(at[a], at[b], second, both=True)
        text(E, x + 12, y + 226, names[0], first, align="left")
        text(E, x + w - 12, y + 226, names[1], second, align="right")


def gpu_events(E):
    # Where the events of one process wait on a GPU, with their times.
    rows = (
        ("From link A", ("120", "340", "500"), 6),
        ("From link B", ("90", "410"), 6),
        ("New packets", ("200",), 1),
        ("Transmission", ("150",), 1),
        ("Timers", ("700", "900"), 6),
    )
    left, w, h, step = 136, 58, 34, 50
    middle = 2 * step + h / 2
    right = left + 6 * w
    for i, (name, times, slots) in enumerate(rows):
        y = i * step
        text(E, 0, y + h / 2, name, align="left")
        for k in range(slots):
            full = k < len(times)
            role = "empty" if not full else "multicore" if times[k] == "90" else "plain"
            tile(E, left + k * w, y, w - 6, h, role, times[k] if full else None, radius=4)
        rule(E, right + 4, y + h / 2, right + 34, y + h / 2)
    rule(E, right + 34, h / 2, right + 34, 4 * step + h / 2)
    arrow(E, right + 34, middle, right + 66, middle)
    x = right + 70
    tile(E, x, middle - 38, WIDTH - x, 76, "plain", "First event:\n90, link B")


FIGURES = {
    "collectives": collectives,
    "port": port,
    "slots": slots,
    "round": round_,
    "packet": packet,
    "rail-fabric": rail_fabric,
    "architecture": architecture,
    "proofs": proofs,
    "leanguard": leanguard,
    "visualization": visualization,
    "partition-cut": partition_cut,
    "partition-exchange": partition_exchange,
    "gpu-events": gpu_events,
}
SVG = HERE.parent / "public/figures"

if __name__ == "__main__":
    build(FIGURES, {name: SVG / f"{name}.svg" for name in FIGURES}, HERE)
