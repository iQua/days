"""The diagrams in the documentation of Days. See ../README.md."""

import itertools
import json
import math
from pathlib import Path

from style import (
    CURVE,
    INK,
    LINE,
    MUTED,
    ROLE,
    WIDTH,
    arrow,
    bend,
    build,
    known,
    link,
    lost,
    mark,
    packet,
    queue,
    rule,
    step,
    text,
    tile,
    width,
)

HERE = Path(__file__).resolve().parent
NUMBERS = json.loads((HERE.parent / "data/numbers.json").read_text())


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


def packet_path(E):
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
    legs = (
        (0, "flow2", 0, 80),
        (1, "flow2", 580, 80),
        (2, "flow1", 1160, 80),
        (2, "flow2", 1240, 80),
    )
    for row, role, start, ns in legs:
        a, b, up, down = x(start), x(start + ns), rows[row], rows[row + 1]
        fly = x(500) - x(0)
        shape(E, ((a, up), (b, up), (b + fly, down), (a + fly, down)), role)
    for row, start in ((3, 1820), (2, 2326), (1, 2832)):
        rule(E, x(start), rows[row], x(start + 506), rows[row - 1], ROLE["flow2"][0], w=3)
    for y in rows:
        rule(E, left, y, WIDTH, y, MUTED)
    text(
        E, x(330) + 10, (rows[0] + rows[1]) / 2 - 12, "Packet of host 1, 1,000 bytes", align="left"
    )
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
    rails = ("flow1", "flow2")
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
    for role in ("flow2", "flow1", "flow2", "flow2", "flow1"):
        w = 39 if role == "flow1" else 13
        mark(E, x - w / 2, middle, role, w, 34)
        x -= w + 4
    arrow(E, 72, middle, 112, middle)
    mark(E, 20, middle, "flow1", 39, 34)
    mark(E, 52, middle, "flow2", 13, 34)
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
        for flow in order:
            w = unit * (3 if flow == "A" else 1)
            mark(E, x + w / 2, y, "flow1" if flow == "A" else "flow2", w, 30)
            x += w
    y = top + 5 * step - 14
    arrow(E, left, y, WIDTH, y, MUTED)
    text(E, left, y + 20, "time on the link", MUTED, align="left")
    x = WIDTH - 312
    for role, w, name in (("flow1", 39, "flow 0"), ("flow2", 13, "flow 1")):
        mark(E, x + w / 2, y + 22, role, w, 24)
        text(E, x + w + 10, y + 22, name, align="left")
        x += 176


def collectives(E):
    """Who sends to whom among four GPUs, in four algorithms of an all-reduce."""
    w, h, r = 318, 244, 23  # a panel, and half of a GPU
    first, second = ROLE["flow1"][0], ROLE["flow2"][0]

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


def fat_tree(E):
    """The fat tree of the page, k = 8 with 128 hosts. One pod is in colour."""
    k, half, h = 8, 4, 30
    pod = WIDTH / k
    pitch = (pod - 6) / half
    core_y, agg_y, edge_y, host_y = 42, 150, 222, 268

    def place(p, i):
        return p * pod + 3 + (i + 0.5) * pitch

    def core(i):
        return WIDTH / 2 + (i - 7.5) * 41

    order = [p for p in range(k) if p != 1] + [1]  # the pod in colour is on top
    for p in order:
        blue = CURVE["flow1" if p == 1 else "link"]
        for a in range(half):
            for c in range(half):
                rule(
                    E,
                    place(p, a),
                    agg_y,
                    core(a * half + c),
                    core_y + h,
                    blue,
                    w=2 if p == 1 else 1,
                )
    for p in range(k):
        x, blue = p * pod, p == 1
        tile(E, x + 1, agg_y - 8, pod - 2, 168, "flow1" if blue else "empty")
        for a in range(half):
            for e in range(half):
                rule(
                    E,
                    place(p, a),
                    agg_y + h,
                    place(p, e),
                    edge_y,
                    CURVE["flow2" if blue else "link"],
                    w=1,
                )
        for i in range(half):
            rule(E, place(p, i), edge_y + h, place(p, i), host_y, CURVE["link"], w=1)
            tile(E, place(p, i) - 7, agg_y, 14, h, "switch", radius=3)
            tile(E, place(p, i) - 7, edge_y, 14, h, "switch", radius=3)
            for n in range(half):
                mark(E, place(p, i) + (n % 2 - 0.5) * 9, host_y + 8 + n // 2 * 10, "host", 8, 8)
    for i in range(half * half):
        tile(E, core(i) - 12, core_y, 24, h, "switch", radius=3)
    text(E, WIDTH / 2, 14, "16 core switches")
    text(E, 1.5 * pod, 334, "one pod")
    text(E, 2 * pod + 10, 334, "4 aggregation switches, 4 edge switches, 16 hosts", MUTED, "left")


def torus_dragonfly(E):
    """The torus with 4 x 4 switches, and the dragonfly with nine groups of four."""
    # Host i is on switch i, and the first dimension changes fastest.
    step, left, top, r = 66, 44, 76, 17
    at = [(left + i % 4 * step, top + i // 4 * step) for i in range(16)]
    near = {4, 6, 1, 9}
    for i in range(4):
        x, y, end = i * step, i * step, 3 * step
        blue, pink = (
            (CURVE["flow1"] if i == 1 else CURVE["link"]),
            (CURVE["flow2"] if i == 1 else CURVE["link"]),
        )
        w = 3 if i == 1 else LINE
        # A row and a column, each closed to a ring around its end.
        rule(E, left, top + y, left + end, top + y, blue, w=w)
        rule(E, left + x, top, left + x, top + end, pink, w=w)
        for points, colour in (
            (((0, y), (-30, y), (-30, y - 26), (end + 30, y - 26), (end + 30, y), (end, y)), blue),
            (((x, 0), (x, -40), (x + 26, -40), (x + 26, end + 30), (x, end + 30), (x, end)), pink),
        ):
            for (a, b), (c, d) in itertools.pairwise(points):
                rule(E, left + a, top + b, left + c, top + d, colour, w=w if i == 1 else 1)
    for i, (x, y) in enumerate(at):
        role = "host" if i == 5 else "flow1" if i in (4, 6) else "flow2" if i in near else "switch"
        tile(E, x - r, y - 14, 2 * r, 28, role, radius=6)
        text(E, x, y, str(i))
    text(E, left + 1.5 * step, top + 3 * step + 62, "Torus: each row and column\nis a ring")

    # The rule of Days: port p of group g leads to group g + p + 1.
    cx, cy, big, small = 510, 154, 128, 19
    groups = [
        (cx + big * math.sin(math.tau * g / 9), cy - big * math.cos(math.tau * g / 9))
        for g in range(9)
    ]

    def switch(g, i):
        x, y = groups[g]
        turn = math.tau * (g / 9 + (i + 0.5) / 4)
        return x + small * math.sin(turn), y - small * math.cos(turn)

    for first in (False, True):  # the cables of group 0 on top
        for g in range(9):
            for p in range(8):
                other = (g + p + 1) % 9
                if g < other and first == (g == 0):
                    a, b = switch(g, p // 2), switch(other, (9 - p - 2) // 2)
                    rule(E, *a, *b, CURVE["flow1" if first else "link"], w=3 if first else 1)
    for g, (x, y) in enumerate(groups):
        ring = tile(E, x - 33, y - 33, 66, 66, "flow1" if g == 0 else "empty", radius=33)
        ring["roundness"] = {"type": 2}
        for i in range(4):
            for j in range(i):
                rule(E, *switch(g, i), *switch(g, j), CURVE["flow2"], w=1)
        for i in range(4):
            mark(E, *switch(g, i), "switch", 15, 15)
    text(E, cx, top + 3 * step + 62, "Dragonfly: one cable\nbetween any two groups")


def adaptive(E):
    """One choice among four links, with the numbers of the page."""
    left, w, high, top = 270, 40, 82, 52
    rows = (
        (3, "first drawn link", False),
        (1, "the choice before", True),
        (5, "second drawn link", False),
        (0, "not looked at", None),
    )
    centre = top + 1.5 * high
    tile(E, 96, 0, 500, 4 * high + 10, "empty")
    packet(E, 28, centre, "flow1", 38, 26)
    arrow(E, 54, centre, 92, centre)
    packet(E, 128, centre, "flow1", 38, 26)
    for i, (n, words, best) in enumerate(rows):
        y = top + i * high
        if best is not None:
            a = arrow(E, 152, centre, left - 8, y, CURVE["flow1"] if best else MUTED)
            a["strokeWidth"] = 4 if best else LINE
        queue(E, left + 3.5 * w, y, ["flow3"] * n, 7, w=w, h=32)
        text(
            E, left, y - 31, f"{n * 1000:,} bytes, {words}", MUTED if best is None else INK, "left"
        )
        link(E, 600, y, WIDTH, y)


def trimming(E):
    """A full queue of 20 packets, and the way of a packet that does not fit."""
    w, left, high, low, new = 19, 150, 66, 190, 125
    right = left + 20 * w
    tile(E, 104, 0, right - 104 + 36, 262, "empty")
    for x, name in ((0, "Host 0"), (WIDTH - 84, "Host 1")):
        tile(E, x, 104, 84, 52, "host", name)
    text(E, left, 28, "Headers, 64 bytes each", align="left")
    text(E, left, 236, "Data, full with 20 packets", align="left")
    queue(E, left + 10 * w, high, ["flow1"] * 3, 20, w=w, h=34)
    queue(E, left + 10 * w, low, ["flow1"] * 20, 20, w=w, h=40)
    bend(E, [(42, 160), (42, low), (new - w / 2 - 4, low)])
    tile(E, new - w / 2, low - 20, w, 40, "flow1", radius=3)
    way = bend(E, [(new, low - 23), (new, high), (left - 5, high)], CURVE["flow1"])
    way["strokeWidth"] = 3
    text(E, new + 24, 128, "does not fit: cut to its header", align="left")
    join = right + 18
    rule(E, right, low, join, low)
    rule(E, join, low, join, high)
    rule(E, right, high, join, high, CURVE["flow1"], w=4)
    arrow(E, join, 130, WIDTH - 88, 130)
    bend(E, [(WIDTH - 42, 160), (WIDTH - 42, 300), (20, 300), (20, 160)], CURVE["ack"])
    text(E, WIDTH / 2, 322, "NACK: this packet is missing, send it again")
    step(E, 72, low + 24, 1)
    step(E, new, 128, 2)
    step(E, right - 14, 28, 3)
    step(E, WIDTH - 66, 276, 4)


def sack(E):
    """Ten packets, three of them lost, and what one acknowledgment says about them."""
    w, left = 50, 180
    missing = (3, 5, 6)

    def row(y, name, state):
        text(E, 0, y, name, align="left")
        for n in range(1, 11):
            x = left + (n - 0.5) * w
            s = state(n)
            if s == "lost":
                lost(E, x, y, w - 8, 34)
                continue
            r = tile(
                E,
                x - w / 2 + 4,
                y - 17,
                w - 8,
                34,
                "flow1" if s == "there" else "empty",
                str(n),
                radius=3,
            )
            if s == "unknown":
                r["strokeStyle"] = "dashed"

    row(20, "Arrived", lambda n: "lost" if n in missing else "there")
    for y, name, words, state in (
        (
            104,
            "Without SACK",
            "next byte 2,000",
            lambda n: "there" if n < 3 else "lost" if n == 3 else "unknown",
        ),
        (
            224,
            "With SACK",
            "next byte 2,000, and 3,000 to 4,000, 6,000 to 10,000",
            lambda n: "lost" if n in missing else "there",
        ),
    ):
        rule(E, 0, y - 34, WIDTH, y - 34, CURVE["link"])
        text(E, 0, y, "ACK: " + words, MUTED, "left")
        row(y + 42, name, state)


def roce_recovery(E):
    """Packet 3 is lost. What is sent, and what the receiver does with it."""
    w, left = 47, 110

    def at(slot):
        return left + (slot + 0.5) * w

    def number(slot, y, n, role="flow1", again=False, dashed=False):
        r = tile(E, at(slot) - w / 2 + 5, y - 15, w - 10, 30, role, str(n), radius=3)
        if dashed:
            r["strokeStyle"] = "dashed"
        if again:
            o = tile(E, at(slot) - w / 2 + 1, y - 19, w - 2, 38, "empty", radius=3)
            o.update(strokeColor=ROLE["flow1"][0], backgroundColor="transparent")

    for top, title, sent, again, came, thrown in (
        (
            0,
            "Go-back-N: everything from the gap on is sent again",
            (1, 2, 3, 4, 5, 6),
            {7: 3, 8: 4, 9: 5, 10: 6},
            {1: 1, 2: 2},
            (4, 5, 6),
        ),
        (
            228,
            "Selective: only what is missing is sent again",
            (1, 2, 3, 4, 5, 6, 7, 8),
            {10: 3},
            {1: 1, 2: 2, 4: 4, 5: 5, 6: 6, 7: 7, 8: 8},
            (),
        ),
    ):
        send, receive = top + 62, top + 150
        text(E, 0, top + 14, title, align="left")
        text(E, 0, send, "Sender", align="left")
        text(E, 0, receive, "Receiver", align="left")
        flights = [(i, n) for i, n in enumerate(sent)] + list(again.items())
        for slot, n in flights:
            number(slot, send, n, again=slot in again)
            if slot == 2:
                lost_y = (send + receive) / 2
                rule(E, at(2) + 8, send + 18, at(2) + w / 2, lost_y, CURVE["flow1"])
                for k in (1, -1):
                    rule(
                        E,
                        at(2.5) - 8,
                        lost_y + 4 - 8 * k,
                        at(2.5) + 8,
                        lost_y + 4 + 8 * k,
                        CURVE["dropped"],
                        w=4,
                    )
            elif slot + 1 <= 11:
                arrow(E, at(slot) + 8, send + 21, at(slot + 1) - 8, receive - 19, CURVE["flow1"])
        for slot, n in came.items():
            number(slot, receive, n)
        for n in thrown:
            number(n, receive, n, "empty", dashed=True)
        for slot, n in again.items():
            number(slot + 1, receive, n)
        if thrown:
            text(E, at(5), receive + 32, "thrown away", MUTED)
            bend(
                E,
                [(at(4) + 14, receive - 18), (at(6) - 2, send + 40), (at(7) - 6, send + 22)],
                CURVE["ack"],
            )
            text(E, at(6.85), receive - 26, "NACK", MUTED)
        else:
            text(E, at(6), receive + 32, "kept", MUTED)
            text(E, at(8.65), send, "timeout", CURVE["marked"])


def hpcc_reports(E):
    """One packet of the run on the page, its 41st, and what the two switches write into it."""
    y, h = 62, 72
    for x, w, role, name in (
        (0, 76, "host", "Host 0"),
        (152, 140, "switch", None),
        (396, 140, "switch", None),
        (604, 76, "host", "Host 1"),
    ):
        tile(E, x, y - h / 2, w, h, role, name)
    for x, n, name in ((152, 6, "Switch 0"), (396, 1, "Switch 1")):
        text(E, x + 70, y - 54, name)
        queue(E, x + 70, y, ["flow1"] * n, 6, w=21, h=36)
    link(E, 82, y, 146, y, 10)
    link(E, 298, y, 390, y, 5)
    link(E, 542, y, 598, y, 10)
    # The packet on each of the three links, longer with each report.
    top = 142
    reports = (
        ("waiting", "11,000", "0"),
        ("sent", "40,000", "40,000"),
        ("time, ns", "6,980", "7,640"),
    )
    for x, n in ((114, 0), (344, 1), (570, 2)):
        rule(E, x, y + 14, x, top - 4, MUTED, dashed=True)
        tile(E, x - 46, top, 92, 32, "flow1", "data", radius=3)
        for k in range(n):
            yy = top + 32 + k * 78
            tile(E, x - 46, yy, 92, 78, "switch", radius=3)
            text(E, x, yy + 39, "\n".join(row[k + 1] for row in reports))
    text(E, 344 - 54, top + 32 + 39, "\n".join(row[0] for row in reports), MUTED, "right")
    text(E, 570 - 54, top + 32 + 39, "Switch 0", MUTED, "right")
    text(E, 570 - 54, top + 32 + 117, "Switch 1", MUTED, "right")
    bottom = top + 32 + 2 * 78
    bend(
        E,
        [(642, y + h / 2 + 4), (642, bottom + 30), (38, bottom + 30), (38, y + h / 2 + 4)],
        CURVE["ack"],
    )
    text(E, 300, bottom + 52, "The ACK brings both reports back")


def ring_parts(E):
    """How many GPUs each part of the vector has the sum of, after each step of a ring of four."""
    w, left, high = 33, 92, 44
    group = (WIDTH - left + 12) / 4
    have = {(g, p): {g} for g in range(4) for p in range(4)}
    for g in range(4):
        text(E, left + g * group + 2 * w, 12, f"GPU {g}")
    for step_ in range(7):
        y = 32 + step_ * high + (14 if step_ else 0) + (14 if step_ > 3 else 0)
        text(E, 0, y + w / 2, f"Step {step_}" if step_ else "Start", align="left")
        if step_:
            new = {
                ((g + 1) % 4, (g - step_ + 1) % 4): have[g, (g - step_ + 1) % 4] for g in range(4)
            }
            for key, value in new.items():
                have[key] = have[key] | value
        for (g, p), value in have.items():
            n, role = len(value), f"flow{p + 1}"
            x = left + g * group + p * w
            r = tile(E, x, y, w, w, role if n > 1 else "empty", str(n), radius=0)
            if n == 4:
                r["backgroundColor"] = ROLE[role][2]
            r["strokeWidth"] = 1
    for y in (32 + high + 1, 32 + 4 * high + 15):
        rule(E, 0, y, WIDTH, y, CURVE["link"])


def chakra(E):
    """The graph in the trace of one GPU, and when its nodes run in the example."""
    nodes = (
        ("forward", "host", "computes", 0, 100),
        ("gradients", "flow2", "all-reduce", 100, 729.7),
        ("update", "host", "computes", 729.7, 749.7),
    )
    scale, y = WIDTH / 760, 150
    for i, (name, role, kind, start, end) in enumerate(nodes):
        x = i * 250
        tile(E, x, 0, 180, 66, role, f"{name}\n{kind}")
        if i:
            arrow(E, x - 66, 33, x - 4, 33)
        bar = tile(E, start * scale, y, (end - start) * scale, 40, role, radius=3)
        bar["backgroundColor"] = ROLE[role][2]
    for ns, align in ((0, "left"), (100, "center"), (729.7, "right"), (749.7, "left")):
        x = ns * scale
        rule(E, x, y + 40, x, y + 50, MUTED)
    text(E, 0, y + 66, "0", MUTED, "left")
    text(E, 100 * scale, y + 66, "100 µs", MUTED)
    text(E, WIDTH, y + 66, "729.7 and 749.7 µs", MUTED, "right")
    text(E, 0, y - 26, "On each GPU", align="left")


def event_key(E):
    """The four events at 1,240 ns in their order, and the part of the key that decides."""
    columns = ((0, 84, "Time"), (88, 74, "Phase"), (166, 74, "Origin"), (244, 104, "Sequence"))
    events = (
        ((1240, 0, 4, 5), "The 2nd packet of host 0 arrives"),
        ((1240, 0, 6, 5), "The 2nd packet of host 1 arrives"),
        ((1240, 1, 7, 1), "A transmission ends"),
        ((1240, 2, 7, 3), "The port chooses a packet"),
    )
    decides = (
        (2, "flow1", "4 is less than 6"),
        (1, "flow2", "0 is less than 1"),
        (1, "flow2", "1 is less than 2"),
    )
    high = 78
    for x, w, name in columns:
        text(E, x + w / 2, 12, name, MUTED)
    for i, (key, words) in enumerate(events):
        y = 30 + i * high
        for k, (x, w, _) in enumerate(columns):
            roles = [role for j, (c, role, _) in enumerate(decides) if c == k and i in (j, j + 1)]
            tile(E, x, y, w, 40, roles[0] if roles else "empty", f"{key[k]:,}", radius=4)
        text(E, 362, y + 20, words, align="left")
        if i < 3:
            k, role, why = decides[i]
            x, w, _ = columns[k]
            arrow(E, x + w / 2, y + 42, x + w / 2, y + high - 2, ROLE[role][0])
            text(E, x + w / 2 + 14, y + 59, why, ROLE[role][0], "left")


def one_round(E):
    """One round of the multicore engine, and one on a GPU, with the same twelve processes."""
    w, gap = 326, 28
    events = (2, 1, 0, 3, 1, 1, 0, 2, 1, 0, 2, 1)
    for side, (title, role) in enumerate((("Multicore", "multicore"), ("Metal, CUDA", "metal"))):
        x = side * (w + gap)
        text(E, x + w / 2, 12, title)
        top, cell = 62, (w - 20) / 6
        text(
            E,
            x,
            44,
            "Three threads, four processes each" if not side else "One GPU thread for each process",
            MUTED,
            "left",
        )
        if side:
            for i, n in enumerate(events):
                cx, cy = x + 10 + (i % 6) * cell, top + i // 6 * 62
                tile(E, cx + 2, cy, cell - 4, 56, role if n else "empty")
                for k in range(n):
                    mark(E, cx + cell / 2, cy + 28 + (k - (n - 1) / 2) * 15, role, round_=True)
        else:
            third = (w - 16) / 3
            for t in range(3):
                tx = x + t * (third + 8)
                tile(E, tx, top, third, 118, role)
                for i in range(4):
                    n = events[4 * t + i]
                    cx, cy = tx + 6 + (i % 2) * (third - 12) / 2, top + 7 + i // 2 * 53
                    tile(E, cx + 2, cy, (third - 12) / 2 - 4, 50, "empty", radius=5)
                    for k in range(n):
                        mark(E, cx + (third - 12) / 4, cy + 25 + (k - (n - 1) / 2) * 14, role)
        words = (
            (
                "New events go as messages\nto the thread of their process",
                "The coordinator computes\nthe next safe horizon",
            )
            if not side
            else ("The GPU delivers\nthe new events", "The GPU computes\nthe next safe horizon")
        )
        y = top + 118
        for s in words:
            arrow(E, x + w / 2, y + 3, x + w / 2, y + 27)
            tile(E, x, y + 30, w, 62, "plain", s)
            y += 92


def gpu_memory(E):
    """Two attempts: the first plan is too small for one part, the second is not."""
    parts = ("hosts, ports", "events", "packets")
    for a, (title, sizes, used, stop) in enumerate(
        (
            ("First attempt", (6, 4, 4), (5, 4, 2), 210),
            ("Second attempt", (6, 8, 4), (5, 6, 2), 338),
        )
    ):
        y = a * 196
        text(E, 0, y + 12, title, align="left")
        x, h = 0, 44
        for name, size, n in zip(parts, sizes, used, strict=True):
            full = size == n
            for k in range(size):
                tile(E, x + k * 20, y + 36, 20, h, "cuda" if k < n else "empty", radius=0)
            if full:
                r = tile(E, x - 3, y + 33, size * 20 + 6, h + 6, "empty", radius=4)
                r.update(strokeColor=CURVE["dropped"], strokeWidth=4, backgroundColor="transparent")
            text(E, x + size * 10, y + 100, name, MUTED)
            x += size * 20 + 44
        text(
            E,
            480,
            y + 58,
            "full: start again\nwith more space" if not a else "enough space",
            CURVE["dropped"] if not a else INK,
            "left",
        )
        rule(E, 0, y + 138, 620, y + 138, CURVE["link"], w=LINE)
        bar = tile(E, 0, y + 126, stop if not a else 620, 24, "cuda", radius=0)
        bar["backgroundColor"] = ROLE["cuda"][2 if a else 1]
        if not a:
            for k in (1, -1):
                rule(
                    E,
                    stop - 10,
                    y + 138 - 10 * k,
                    stop + 10,
                    y + 138 + 10 * k,
                    CURVE["dropped"],
                    w=4,
                )
            text(E, stop, y + 166, "discarded", CURVE["dropped"])
        text(E, 0, y + 166, "time 0", MUTED, "left")
        text(E, 620, y + 166, "end", MUTED)


def viewer_signs(E):
    """What the viewer draws at a link, in its own colours."""
    scene, pale = "#0c2233", "#dfeaf0"
    ramp = ("#407bab", "#33bfff", "#38ffd5", "#ffd476", "#ff662f")
    wait, ecn, xoff, xon, paused = "#ffde7c", "#cc88ff", "#ff7644", "#94ff85", "#ff579b"

    def block(x, y, w, h, colour):
        r = mark(E, x + w / 2, y + h / 2, "empty", w, h)
        r.update(backgroundColor=colour, strokeColor=colour)

    block(0, 0, WIDTH, 300, scene)
    for x, name in ((20, "Switch"), (WIDTH - 130, "Neighbour")):
        r = tile(E, x, 110, 110, 80, "empty", name)
        r.update(strokeColor=pale, backgroundColor=scene)
        E[-1]["strokeColor"] = pale
    left, right = 132, WIDTH - 132
    for k in range(12):
        step_ = (right - left) / 12
        block(left + k * step_ + 2, 144, step_ - 8, 12, ramp[3])
    text(E, WIDTH / 2, 124, "light: how busy the link is", pale)
    block(146, 76, 16, 62, wait)
    text(E, 146, 54, "bytes that wait", wait, "left")
    for x, y, colour, words, ty, align in (
        (176, 164, ecn, "ECN marks", 216, "left"),
        (146, 164, paused, "paused priorities", 246, "left"),
        (right - 64, 164, xon, "resume sent", 216, "right"),
        (right - 34, 164, xoff, "pause sent", 246, "right"),
    ):
        block(x, y, 18, 22, colour)
        rule(E, x + 9, y + 24, x + 9, ty - 13, colour)
        text(E, x - 2 if align == "left" else x + 20, ty, words, colour, align)
    for k, colour in enumerate(ramp):
        block(240 + k * 40, 276, 40, 10, colour)
    text(E, 228, 281, "0 %", pale, "right")
    text(E, 452, 281, "100 % busy", pale, "left")


def compare_engines(E):
    """What is compared with what. A solid line is a proof, a dashed one a test."""
    equal = NUMBERS["exactness"]["equal"]
    w, h, mid = 150, 62, 180
    tile(E, 0, mid - h / 2, w, h, "plain", "Specification\nof a protocol")
    tile(E, 226, mid - h / 2, 110, h, "serial", "Serial")
    rule(E, w + 4, mid, 222, mid, INK, w=4)
    text(E, 188, mid - 20, "proof", MUTED)
    rows = (
        ("Multicore", "multicore", "proof, and tests", 0, True),
        ("Metal", "metal", f"{equal['metal']:,} comparisons", 1, False),
        ("CUDA", "cuda", f"{equal['cuda']:,} comparisons", 2, False),
        ("ns.py", "nspy", f"{NUMBERS['nspy']['scenarios']} scenarios", 3, False),
    )
    for name, role, words, i, proof in rows:
        y = 31 + i * 99
        tile(E, WIDTH - 110, y - 26, 110, 52, role, name)
        x1 = 340
        rule(
            E,
            x1,
            mid + (i - 1.5) * 12,
            374,
            y,
            INK if proof else MUTED,
            dashed=not proof,
            w=4 if proof else LINE,
        )
        rule(
            E,
            374,
            y,
            WIDTH - 114,
            y,
            INK if proof else MUTED,
            dashed=not proof,
            w=4 if proof else LINE,
        )
        text(E, WIDTH - 118, y - 17, words, MUTED, "right")


def verdicts(E):
    """Two rows of a certificate for one TCP connection, and where the four questions look."""
    columns = (
        (36, 108, "Key", "plain"),
        (166, 120, "Before", "flow1"),
        (308, 110, "Event", "plain"),
        (440, 116, "After", "flow1"),
        (564, 116, "finer unit", "flow1"),
    )
    rows = (
        ("earlier", "2,000", "ACK", "3,000", "3 × 10⁹"),
        ("later", "3,000", "ACK", "4,000", "4 × 10⁹"),
    )
    for x, w, name, _ in columns:
        text(E, x + w / 2, 14, name, MUTED)
    for y, row in zip((40, 164), rows, strict=True):
        for (x, w, _, role), s in zip(columns, row, strict=True):
            tile(E, x, y, w, 48, role, s, radius=4)
    arrow(E, 90, 91, 90, 161)
    step(E, 62, 126, 1)
    bend(E, [(498, 91), (498, 126), (226, 126), (226, 161)], CURVE["flow1"])
    step(E, 362, 126, 2)
    bend(E, [(524, 91), (524, 126), (622, 126), (622, 91)], CURVE["flow2"])
    step(E, 573, 126, 3)
    bend(E, [(226, 215), (226, 250), (498, 250), (498, 215)], CURVE["marked"])
    rule(E, 363, 215, 363, 250, CURVE["marked"])
    step(E, 430, 250, 4)


def test_generator(E):
    """What the generator does with each scenario, and the ten cases of deficit round robin."""
    w, h = 190, 58
    for x, y, role, words in (
        (0, 0, "plain", "Take one of the\nsmall scenarios"),
        (245, 0, "flow3", "Change it\nat random"),
        (490, 0, "serial", "Run it, and write\ncertificates"),
        (490, 130, "plain", "Check every step"),
        (245, 130, "plain", "Accepted: keep it,\nnote its cases"),
    ):
        tile(E, x, y, w, h, role, words)
    text(E, 0, 92, "20 times, always\nfrom the same list", MUTED, "left")
    arrow(E, 194, 29, 241, 29)
    arrow(E, 439, 29, 486, 29)
    arrow(E, 585, 62, 585, 126)
    arrow(E, 486, 159, 439, 159)
    arrow(E, 585, 192, 585, 238, CURVE["dropped"])
    tile(E, 490, 242, w, 58, "plain", "Rejected: keep it\nwith its report")["strokeColor"] = CURVE[
        "dropped"
    ]
    arrow(E, 326, 192, 326, 246)
    for i in range(10):
        tile(E, i * 44, 250, 36, 36, "flow2", radius=4)
    text(E, 0, 310, "20 scenarios reached all 10 cases", CURVE["flow2"], "left")


def protocol_parts(E):
    """The parts of a protocol in Days. A solid line is a proof, a dashed one a test."""

    def part(x, y, w, number, words, role="plain"):
        tile(E, x, y, w, 64, role)
        step(E, x + 22, y + 32, number)
        text(E, x + 44, y + 32, words, align="left")

    part(0, 0, 210, 1, "Specification\nin Lean", "flow3")
    part(0, 190, 210, 2, "Rules\nin Rust", "serial")
    part(0, 300, 210, 3, "Hosts, ports\nand packets", "serial")
    part(480, 300, 200, 4, "Keys of\nthe scenario")
    part(250, 300, 190, 5, "Validator")
    part(480, 190, 200, 6, "Rules for\nthe GPU", "metal")
    part(250, 190, 190, 7, "Tests")
    part(250, 95, 190, 8, "Proof", "serial")
    part(480, 0, 200, 9, "Checker\nand page")
    rule(E, 105, 68, 105, 186, INK, w=4)
    text(E, 117, 127, "proof", MUTED, "left")
    rule(E, 177, 127, 246, 127, MUTED)
    arrow(E, 105, 296, 105, 258)
    arrow(E, 476, 332, 444, 332)
    arrow(E, 246, 332, 214, 332)
    rule(E, 214, 222, 246, 222, MUTED, dashed=True)
    rule(E, 444, 222, 476, 222, MUTED, dashed=True)
    arrow(E, 214, 32, 476, 32)


def viewer_moment(E):
    """Two ports that are at different times, and the end of the round."""
    left, scale, high = 90, 4.2, 54
    at = (90, 20)
    for i, now in enumerate(at):
        y = 34 + i * high
        text(E, 0, y, f"Port {i + 1}", align="left")
        rule(E, left, y, left + 114 * scale, y, CURVE["link"], w=10)
        rule(E, left, y, left + now * scale, y, ROLE["multicore"][0], w=10)
        text(E, left + now * scale, y - 18, f"{now} ns")
    x = left + 114 * scale
    rule(E, x, 6, x, 34 + 2 * high - 10, CURVE["marked"], w=4)
    text(E, x + 12, 34 + high / 2, "end of\nthe round", CURVE["marked"], "left")
    text(E, left, 34 + 2 * high + 14, "0 ns", MUTED, "left")
    text(E, x, 34 + 2 * high + 14, "114 ns: the picture", CURVE["marked"])


FIGURES = {
    "collectives": collectives,
    "port": port,
    "slots": slots,
    "round": round_,
    "packet": packet_path,
    "rail-fabric": rail_fabric,
    "architecture": architecture,
    "proofs": proofs,
    "leanguard": leanguard,
    "visualization": visualization,
    "partition-cut": partition_cut,
    "partition-exchange": partition_exchange,
    "gpu-events": gpu_events,
    "fat-tree": fat_tree,
    "torus-dragonfly": torus_dragonfly,
    "adaptive": adaptive,
    "trimming": trimming,
    "tcp-sack": sack,
    "roce-recovery": roce_recovery,
    "hpcc-reports": hpcc_reports,
    "ring-parts": ring_parts,
    "chakra": chakra,
    "event-key": event_key,
    "one-round": one_round,
    "gpu-memory": gpu_memory,
    "viewer-signs": viewer_signs,
    "compare-engines": compare_engines,
    "verdicts": verdicts,
    "test-generator": test_generator,
    "protocol-parts": protocol_parts,
    "viewer-moment": viewer_moment,
}
SVG = HERE.parent / "public/figures"

if __name__ == "__main__":
    build(FIGURES, {name: SVG / f"{name}.svg" for name in FIGURES}, HERE)
