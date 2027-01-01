"""Plots of runs for the documentation of Days. See ../README.md.

Every plot shows the scenario that stands on its page. This program takes it from
there, runs `days` with --observe full, and draws the files that come out:

    DAYS=../target/release/days python3 figures/plots.py [NAME...]

Results are kept in the folder RUNS, by default below the temporary folder.
"""

import collections
import contextlib
import csv
import functools
import hashlib
import itertools
import math
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import plot

HERE = Path(__file__).resolve().parent
PAGES = HERE.parent / "content/docs"
ROOT = HERE.parents[1]
DAYS = os.environ.get("DAYS", str(ROOT / "target/release/days"))
RUNS = Path(os.environ.get("RUNS", Path(tempfile.gettempdir()) / "days-figures"))
plot.FOLDER = HERE.parent / "public/figures"
LEFT, WIDTH = 82, 594  # of a pair of axes


class Canvas(plot.Canvas):
    """A figure that is as high as its axes need."""

    def __init__(self, height=0):
        super().__init__(height)

    def axes(self, *args, **options):
        a = super().axes(*args, **options)
        name = args[8] if len(args) > 8 else ""
        self.height = max(self.height, a.top + a.h + (64 if name else 36))
        return a


@functools.cache
def run(page, *changes, file=None):
    """Run the scenario of a page, after the changes (old text, new text)."""
    text = (PAGES / f"{page}.mdx").read_text()
    file = file or page.split("/")[-1]
    text = re.search(rf'```toml title="{file}\.toml"\n(.*?)```', text, re.DOTALL)[1]
    for old, new in changes:
        if text.count(old) != 1:
            sys.exit(f"{page}: {old!r} is there {text.count(old)} times")
        text = text.replace(old, new)
    key = hashlib.sha256((text + DAYS).encode()).hexdigest()[:10]
    folder = RUNS / f"{file}-{key}"
    if not (folder / "summary.json").exists():
        RUNS.mkdir(parents=True, exist_ok=True)
        scenario = RUNS / f"{file}-{key}.toml"
        scenario.write_text(text)
        options = ["--engine", "serial", "--observe", "full", "--quiet", "--force"]
        subprocess.run(
            [DAYS, scenario, *options, "--output", folder],
            check=True,
            stdout=subprocess.DEVNULL,
            cwd=ROOT,
        )
    return folder


@functools.cache
def rows(folder, name):
    with (folder / f"{name}.csv").open(newline="") as stream:
        return list(csv.DictReader(stream))


@functools.cache
def packets(folder):
    return {row["payload"]: row for row in rows(folder, "packets")}


def waiting(folder, port):
    """The bytes that wait at a port after each change: (ns, bytes)."""
    size = {key: int(row["size_bytes"]) for key, row in packets(folder).items()}
    changes = [
        (int(r["time_ns"]), 0, size[r["payload"]])
        for r in rows(folder, "arrivals")
        if r["node"] == str(port) and r["disposition"] == "admitted"
    ]
    changes += [
        (int(r["time_ns"]), 1, -size[r["payload"]])
        for r in rows(folder, "fifo")
        if r["node_id"] == str(port) and r["kind"] == "schedule"
    ]
    level, found = 0, [(0, 0)]
    for ns, _, change in sorted(changes):
        level += change
        found.append((ns, level))
    return found


def is_data(packet):
    return not packet["kind"].endswith(("ack", "cnp"))


def sent(folder, source, bin_ns, end_ns):
    """Gbit/s with data that leave a host or a port, for each interval: (middle in ns, rate)."""
    of, total = packets(folder), [0] * (end_ns // bin_ns)
    for r in rows(folder, "departures"):
        packet = of[r["payload"]]
        if r["source"] == str(source) and is_data(packet) and int(r["time_ns"]) <= end_ns:
            total[(int(r["time_ns"]) - 1) // bin_ns] += int(packet["size_bytes"])
    return [((i + 0.5) * bin_ns, 8 * b / bin_ns) for i, b in enumerate(total)]


def thin(points, step):
    """The same curve with at most four points in each interval of this length."""
    found, group, edge = [], [], None
    for p in [*points, None]:
        if p is None or p[0] // step != edge:
            if group:
                low, high = min(group, key=lambda q: q[1]), max(group, key=lambda q: q[1])
                found += sorted({group[0], low, high, group[-1]}, key=group.index)
            group, edge = [], p and p[0] // step
        group.append(p)
    return found


def until(points, end):
    """The part of a curve up to this time, with its last value held until then."""
    part = [p for p in points if p[0] <= end]
    return [*part, (end, part[-1][1])]


def us(points, scale=1):
    return [(ns / 1000, value / scale) for ns, value in points]


FIGURES = {}


def figure(f):
    FIGURES[f.__name__.strip("_").replace("_", "-")] = f
    return f


# Chapter 2

FLOWS = ("flow1", "flow2", "flow3", "flow4")


def box(c, x, y, w, h, role, label=None):
    """A box of a drawing, with round corners."""
    c.add(
        "rect",
        x=x,
        y=y,
        width=w,
        height=h,
        rx=6,
        fill=f"[{role}.pale]",
        stroke=f"[{role}.line]",
        stroke_width=2,
    )
    if label:
        c.text(x + w / 2, y + h / 2, label)


def segment(c, a, b, colour, w=2):
    c.add("line", x1=a[0], y1=a[1], x2=b[0], y2=b[1], stroke=f"[{colour}]", stroke_width=w)


def fat_tree_places(top, steps=(70, 70, 60)):
    """Where the switches and the hosts of the fat tree with k = 4 and 16 hosts are."""
    step = 680 / 16
    rank = [
        top + 15 + y for y in itertools.accumulate((0, *steps))
    ]  # core, aggregation, edge, hosts
    order = [e + 8 * k for e in range(8) for k in (0, 1)]
    host = {n: (10 + (i + 0.5) * step, rank[3]) for i, n in enumerate(order)}
    switch = {e: (10 + (2 * e + 1) * step, rank[2]) for e in range(8)}
    switch |= {8 + a: (10 + (2 * a + 1) * step, rank[1]) for a in range(8)}
    switch |= {16 + k: (95 + k * 170, rank[0]) for k in range(4)}
    return host, switch


def bare_fat_tree(c, host, switch):
    for e in range(8):
        for k in (0, 1):
            segment(c, switch[e], host[e + 8 * k], "link")
            segment(c, switch[e], switch[8 + e // 2 * 2 + k], "link")
            segment(c, switch[8 + e], switch[16 + 2 * (e % 2) + k], "link")


def boxes(c, host, switch):
    for x, y in switch.values():
        box(c, x - 30, y - 15, 60, 30, "switch")
    for n, (x, y) in host.items():
        box(c, x - 17, y - 14, 34, 28, "host", str(n))


def stops(route, host, switch):
    """The places that a packet visits. A route is the numbers of its ports, as in packets.csv."""
    ports = [int(p) for p in route.split(";")]
    last = ports[-1] - 16
    return [
        host[ports[0]],
        *(switch[(p - 16) // 4] for p in ports[1:]),
        host[last // 4 + 8 * (last % 4)],
    ]


def fat_tree(c, top, routes):
    """The fat tree with k = 4, two hosts on each edge switch, and a few routes in it.

    A route is the list of the numbers of its ports, as in packets.csv. The ports of a
    switch have four numbers in a row, from 16 on. Edge switches come first.
    """
    host, switch = fat_tree_places(top)
    bare_fat_tree(c, host, switch)
    for i, route in enumerate(routes):
        places = stops(route, host, switch)
        d = (i - (len(routes) - 1) / 2) * 5
        c.add(
            "polyline",
            points=" ".join(f"{x + d:.1f},{y:.1f}" for x, y in places),
            fill="none",
            stroke=f"[{FLOWS[i]}]",
            stroke_width=4,
            stroke_linejoin="round",
        )
    boxes(c, host, switch)


# The first page

CHOICES = (  # the three rows of the table, and how the scenario of network/routing changes for them
    ("Always the same shortest path", "network/routing", [("FatTreeEcmp", "ShortestPath")]),
    ("One path for each flow", "network/routing", []),
    ("Another path for each packet", "network/spraying", []),
)


@figure
def transfers():
    """16 transfers with three choices of a path. A line is as wide as its part of the data."""
    c = Canvas()
    for i, (name, page, changes) in enumerate(CHOICES):
        folder, top = run(page, *changes), i * 262
        host, switch = fat_tree_places(top + 72, (56, 50, 46))
        pod_of = {xy: n % 8 // 2 for n, xy in host.items()}
        of, load, end = packets(folder), collections.Counter(), {}
        for row in of.values():
            if is_data(row):
                places = stops(row["route"], host, switch)
                pod = pod_of[places[0]]
                for a, b in itertools.pairwise(places):
                    load[(*sorted((a, b)), pod)] += int(row["size_bytes"]) / 1e6
        for r in rows(folder, "arrivals"):
            if r["disposition"] == "delivered" and is_data(of[r["payload"]]):
                pod = pod_of[stops(of[r["payload"]]["route"], host, switch)[0]]
                end[pod] = int(r["time_ns"]) / 1000
        bare_fat_tree(c, host, switch)
        for a, b in sorted({key[:2] for key in load}):
            parts = [(pod, 3.2 * load[a, b, pod]) for pod in range(4) if load[a, b, pod]]
            at, (dx, dy) = -sum(w for _, w in parts) / 2, (b[0] - a[0], b[1] - a[1])
            length = math.hypot(dx, dy)
            for pod, w in parts:
                u, v = -dy / length * (at + w / 2), dx / length * (at + w / 2)
                segment(c, (a[0] + u, a[1] + v), (b[0] + u, b[1] + v), FLOWS[pod], w)
                at += w
        boxes(c, host, switch)
        c.text(10, top + 14, name, align="start")
        for pod in range(4):
            c.add(
                "rect",
                x=10,
                y=top + 32 + pod * 7,
                width=end[pod] * 1.8,
                height=6,
                fill=f"[{FLOWS[pod]}]",
            )
        c.text(
            10 + max(end.values()) * 1.8 + 12,
            top + 46,
            f"{max(end.values()):.0f} µs",
            align="start",
        )
    c.height = 2 * 262 + 72 + 186
    return c


@figure
def routing():
    c = Canvas(560)
    for i, (name, change, text) in enumerate(
        (
            ("ShortestPath", ("FatTreeEcmp", "ShortestPath"), "all four flows share two links"),
            ("FatTreeEcmp", None, "at most two flows share a link"),
        )
    ):
        folder = run("network/routing", *([change] if change else []))
        first = {}
        for row in rows(folder, "packets"):
            if is_data(row):
                first.setdefault(int(row["flow"]), row["route"])
        y = i * 288
        c.text(10, y + 14, name, align="start")
        c.text(690, y + 14, text, "quiet", "end")
        fat_tree(c, y + 36, [first[n] for n in (0, 8, 1, 9)])
    return c


@figure
def spraying_order():
    folder = run("network/spraying")
    of = packets(folder)
    mine = [
        r["payload"]
        for r in rows(folder, "departures")
        if r["source"] == "0" and is_data(of[r["payload"]])
    ]
    number = {key: i for i, key in enumerate(mine)}
    count = 32
    came = [
        (int(r["time_ns"]) / 1000, number[r["payload"]], of[r["payload"]]["route"])
        for r in rows(folder, "arrivals")
        if r["disposition"] == "delivered" and number.get(r["payload"], count) < count
    ]
    paths = sorted({route for _, _, route in came})
    c = Canvas()
    c.text(10, 14, "The four paths of flow 0", align="start")
    fat_tree(c, 36, paths)
    a = c.axes(
        LEFT,
        330,
        WIDTH,
        260,
        (3.4, 6.4),
        (-1, count),
        range(4, 7),
        range(0, count, 10),
        "Arrival at host 4, µs",
        "Number of the packet, in the colour of its path",
    )
    top, late = -1, []
    for us_, n, _ in came:
        if n < top:
            late.append((us_, n))
        top = max(top, n)
    for us_, n, route in came:
        a.dots([(us_, n)], FLOWS[paths.index(route)], 7)
    us_, n = late[1]
    a.label(us_, n, f"Packet {n} arrives after packet {n + 1}", dx=16, dy=18, halo=True)
    return c


@figure
def plb():
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        270,
        (0, 1.25),
        (0, 100),
        (0, 0.25, 0.5, 0.75, 1),
        range(0, 101, 20),
        "Time, ms",
        "Rate of the Swift flow, Gbit/s",
    )
    old = (", plb = {} }", " }")
    for folder, colour, where, name in (
        (run("network/plb", old), "quiet", (0.77, 12), "without PLB, it stays"),
        (run("network/plb"), "flow1", (0.56, 88), "with PLB"),
    ):
        points = [(ns / 1e6, v) for ns, v in sent(folder, 0, 20_000, 1_240_000)]
        while points[-1][1] == 0:
            points.pop()
        a.line(points[:-1], colour)  # the last interval is not full
        a.label(*where, name, colour)
    a.c.add(
        "line",
        x1=a.x(0.52),
        x2=a.x(0.52),
        y1=a.top,
        y2=a.top + a.h,
        stroke="[marked]",
        stroke_width=2,
        stroke_dasharray="8 6",
    )
    a.label(0.52, 100, "moves to a free path", "marked", "end", dx=-10, dy=14)
    return c


@figure
def ecn_queue():
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        270,
        (0, 0.7),
        (0, 100),
        (0, 0.2, 0.4, 0.6),
        range(0, 101, 20),
        "Time, ms",
        "Bytes waiting for the slow link, thousands",
    )
    plain = (
        "ecn = { kmin_bytes = 30000, kmax_bytes = 30000, pmax = 1 }   # mark from 30,000 waiting bytes on\n",
        "",
    )
    limit = ("ecn_capacity_bytes = 100000      # drop what does not fit into 100,000 bytes\n", "")
    for folder, colour, at, name in (
        (
            run("network/ecn", plain, limit, ("DCTCP", "Reno"), file="ecn"),
            "quiet",
            (0.12, 84),
            "Reno, without marks",
        ),
        (run("network/ecn"), "queue", (0.24, 9), "DCTCP, with marks"),
    ):
        points = [(ns / 1e6, b / 1000) for ns, b in thin(until(waiting(folder, 3), 700_000), 2400)]
        a.line(points, colour, width=2, fill="queue.pale" if colour == "queue" else None)
        a.label(*at, name, "ink" if colour == "queue" else colour)
    a.level(30, colour="marked")
    a.label(0.7, 30, "marks from 30,000 on", "marked", "end", dy=-14, halo=True)
    return c


@figure
def ecn_probability():
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        210,
        (0, 70),
        (0, 1),
        (0, 10, 30, 50, 70),
        (0, (0.2, "0.2"), 0.5, 1),
        "Waiting bytes with the new packet, thousands",
        "Probability of a mark",
    )
    a.line([(0, 0), (10, 0), (50, 0.2)], "marked")
    a.line([(50, 0.2), (50, 1)], "marked", width=2, dashed=True)
    a.line([(50, 1), (70, 1)], "marked")
    a.dots([(30, 0.1)], "marked", 7)
    a.label(30, 0.1, "30,000 bytes: 0.1", dy=-24, align="middle")
    a.label(5, 0, "never", "quiet", "middle", dy=-16)
    a.label(60, 1, "always", "quiet", "middle", dy=20)
    return c


@figure
def trimming_run():
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        270,
        (0, 70),
        (0, 100),
        range(0, 71, 10),
        range(0, 101, 20),
        "Time, µs",
        "Packets with data that have arrived",
    )
    for folder, colour, at, name in (
        (
            run(
                "network/trimming",
                (
                    "trim = { trimmed_capacity_bytes = 4096 }   # headers that can wait, in bytes\n",
                    "",
                ),
            ),
            "quiet",
            (36, 58),
            "without trimming:\na timeout of 50 µs",
        ),
        (run("network/trimming"), "flow1", (19, 94), "with trimming"),
    ):
        of, have, points = packets(folder), 0, [(0, 0)]
        for r in rows(folder, "arrivals"):
            if r["disposition"] == "delivered" and is_data(of[r["payload"]]):
                have += 1
                points.append((int(r["time_ns"]) / 1000, have))
        a.line(points, colour, steps=True)
        a.label(*at, name, colour)
    return c


@figure
def pfc():
    folder = run("network/pfc")
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        270,
        (0, 20),
        (0, 55),
        range(0, 21, 5),
        range(0, 51, 10),
        "Time, µs",
        "Bytes waiting for the slow link, thousands",
    )
    halts, begin = [], None
    for r in rows(folder, "pfc"):
        if r["kind"] == "control" and r["node_id"] == "0":
            if r["control_action"] == "pause":
                begin = int(r["time_ns"])
            elif begin is not None:
                halts.append((begin / 1000, int(r["time_ns"]) / 1000))
                begin = None
    for i, (x1, x2) in enumerate(h for h in halts if h[0] < 20):
        a.band(x1, min(x2, 20), "paused")
        if i == 0:
            a.label((x1 + x2) / 2, 0, "host\npaused", "paused", "middle", dy=-34)
    a.line(
        [(ns / 1000, b / 1000) for ns, b in until(waiting(folder, 3), 20_000)], "queue", steps=True
    )
    a.level(40, colour="marked")
    a.level(30, colour="quiet")
    a.label(0, 40, "xoff: pause", "marked", dx=8, dy=-14)
    a.label(0, 30, "xon: go on", "quiet", dx=8, dy=-14)
    return c


def arrow(c, points, colour, w=3, dashed=False):
    """A line through these points with a head at its end."""
    (x1, y1), (x, y) = points[-2:]
    length = ((x - x1) ** 2 + (y - y1) ** 2) ** 0.5
    dx, dy = (x - x1) / length, (y - y1) / length
    back, side = 13, 4.5
    c.add(
        "polyline",
        points=" ".join(
            f"{px:.1f},{py:.1f}" for px, py in [*points[:-1], (x - back * dx, y - back * dy)]
        ),
        fill="none",
        stroke=f"[{colour}]",
        stroke_width=w,
        stroke_linejoin="round",
        stroke_dasharray="8 6" if dashed else None,
    )
    left = (x - back * dx - side * dy, y - back * dy + side * dx)
    right = (x - back * dx + side * dy, y - back * dy - side * dx)
    corners = " ".join(f"{px:.1f},{py:.1f}" for px, py in ((x, y), left, right))
    c.add("polygon", points=corners, fill=f"[{colour}]")


@figure
def wan():
    folder = run("network/links", file="wan")
    of, have, points = packets(folder), 0, [(0, 0)]
    for r in rows(folder, "arrivals"):
        if r["disposition"] == "delivered" and is_data(of[r["payload"]]):
            have += int(of[r["payload"]]["size_bytes"])
            points.append((int(r["time_ns"]) / 1e6, have / 1000))
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        270,
        (0, 520),
        (0, 1000),
        range(0, 501, 100),
        range(0, 1001, 250),
        "Time, ms",
        "Data that has arrived in Denver, thousands of bytes",
    )
    a.line(points, "flow1", steps=True)
    a.c.add(
        "line",
        x1=a.x(360),
        x2=a.x(386.6),
        y1=a.y(450),
        y2=a.y(450),
        stroke="[marked]",
        stroke_width=3,
    )
    a.label(373, 450, "one round trip,\n26.6 ms", "marked", "middle", dy=32)
    return c


@figure
def credits():
    """The first packets of the host if it has six credits, and the credits that come back."""
    folder = run("network/credits", ("initial_credits = 20", "initial_credits = 6"))
    start = [int(r["time_ns"]) - 80 for r in rows(folder, "departures") if r["source"] == "0"]
    leave = [
        int(r["time_ns"])
        for r in rows(folder, "fifo")
        if r["node_id"] == "3" and r["kind"] == "schedule"
    ]
    end, c = 2000, Canvas(360)
    top, low = 70, 250

    def x(ns):
        return LEFT + ns * WIDTH / end

    for ns in start:
        if ns < end - 200:
            fly = [(x(ns), top), (x(ns + 80), top), (x(ns + 580), low), (x(ns + 500), low)]
            edge = (
                [(min(px, x(end)), py) for px, py in fly]
                if ns + 580 <= end
                else fly[:2]
                + [
                    (x(end), top + (end - ns - 80) / 500 * (low - top)),
                    (x(end), top + (end - ns) / 500 * (low - top)),
                ]
            )
            c.add(
                "polygon",
                points=" ".join(f"{px:.1f},{py:.1f}" for px, py in edge),
                fill="[flow1.fill]",
                stroke="[flow1.line]",
                stroke_width=1,
            )
    for ns in leave:
        if ns + 506 <= end:
            arrow(c, [(x(ns), low), (x(ns + 506), top)], "flow3", 2)
    for name, y in (("Host", top), ("Switch", low)):
        c.text(LEFT - 12, y, name, align="end")
        c.add("line", x1=LEFT, x2=LEFT + WIDTH, y1=y, y2=y, stroke="[quiet]", stroke_width=2)
    c.text((x(480) + x(1086)) / 2, top - 22, "no credit left: the host waits")
    for ns in (480, 1086):
        c.add("line", x1=x(ns), x2=x(ns), y1=top - 10, y2=top, stroke="[ink]", stroke_width=2)
    for ns in range(0, end + 1, 500):
        c.add("line", x1=x(ns), x2=x(ns), y1=low, y2=low + 8, stroke="[quiet]", stroke_width=2)
        c.text(x(ns), low + 24, f"{ns:,}", "quiet", "middle" if ns < end else "end")
    c.text(LEFT + WIDTH, low + 52, "Time, ns", align="end")
    c.rect(LEFT, low + 44, 26, 16, "flow1")
    c.text(LEFT + 36, low + 52, "packet", align="start")
    arrow(c, [(LEFT + 130, low + 60), (LEFT + 156, low + 44)], "flow3", 2)
    c.text(LEFT + 166, low + 52, "credit on its way back", align="start")
    c.height = low + 72
    return c


# Chapter 3


def last_data(folder):
    """When the last packet with data reached its host, in ns."""
    of = packets(folder)
    return max(
        int(r["time_ns"])
        for r in rows(folder, "arrivals")
        if r["disposition"] == "delivered" and is_data(of[r["payload"]])
    )


def drops(folder, port):
    """When packets with data were dropped at a port, in ns."""
    of = packets(folder)
    return [
        int(r["time_ns"])
        for r in rows(folder, "arrivals")
        if r["node"] == str(port) and r["disposition"] == "dropped" and is_data(of[r["payload"]])
    ]


def queue(
    c,
    folder,
    top,
    height,
    end,
    unit,
    peak,
    ticks,
    xticks,
    xname,
    name="Bytes waiting for the slow link, thousands",
    start=0,
):
    """A pair of axes with the queue of a port."""
    a = c.axes(LEFT, top, WIDTH, height, (start, end), (0, peak), xticks, ticks, xname, name)
    points = until(waiting(folder, 3), end * unit)
    points = thin([p for p in points if p[0] >= start * unit], (end - start) * unit / 300)
    a.line([(ns / unit, b / 1000) for ns, b in points], "queue", True, 2, fill="queue.pale")
    return a


@figure
def senders():
    c = Canvas()
    names = ("DCQCN", "HPCC", "Swift", "NSCC")
    for i, name in enumerate(names):
        folder, top = run(f"transport/{name.lower()}"), 54 + i * 132
        last = i == len(names) - 1
        a = queue(
            c,
            folder,
            top,
            96,
            0.9,
            1e6,
            120,
            (0, 50, 100),
            [(t / 10, f"{t / 10:g}" if last else "") for t in range(0, 10, 2)],
            "Time, ms" if last else "",
            "Bytes waiting for the slow link, thousands" if i == 0 else "",
        )
        ms = last_data(folder) / 1e6
        a.c.add(
            "line",
            x1=a.x(ms),
            x2=a.x(ms),
            y1=a.top,
            y2=a.top + a.h,
            stroke="[flow1]",
            stroke_width=3,
        )
        a.label(ms, 120, f"done after {ms:.2f} ms", "flow1", "end", dx=-10, dy=14, halo=True)
        a.label(0.2, 120, name, dy=14, halo=True)
    return c


@figure
def tcp_window():
    folder = run("transport/tcp")
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        230,
        (0, 0.68),
        (0, 80),
        [(t / 10, "") for t in range(7)],
        range(0, 81, 20),
        "",
        "Congestion window, thousands of bytes",
    )
    parts, begin = [[(0, 2)]], None
    for r in rows(folder, "tcp"):
        ms = int(r["time_ns"]) / 1e6
        if r["after_phase"] == "fast_recovery":
            begin = ms if begin is None else begin
            continue
        if begin is not None:
            a.band(begin, ms, "ack")
            begin = None
            parts.append([])
        parts[-1].append((ms, int(r["after_cwnd_bytes"]) / 1000))
    for part in parts:
        a.line(part, "flow1")
    a.label(0.072, 80, "repairs the losses", "quiet", dy=16)
    a.label(0.308, 20, "one packet more\nin each round trip", "flow1")
    b = queue(
        c,
        folder,
        348,
        190,
        0.68,
        1e6,
        50,
        range(0, 51, 10),
        [(t / 10, f"{t / 10:g}") for t in range(0, 7, 2)],
        "Time, ms",
    )
    b.crosses([(ns / 1e6, 43) for ns in drops(folder, 3)], 6)
    b.label(0.045, 43, "packets lost", "dropped", dy=0)
    return c


@figure
def tcp_growth():
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        300,
        (0, 0.68),
        (0, 80),
        [(t / 10, f"{t / 10:g}") for t in range(0, 7, 2)],
        range(0, 81, 20),
        "Time, ms",
        "Congestion window, thousands of bytes",
    )
    for folder, colour, name, at in (
        (run("transport/tcp"), "flow1", "Reno", (0.44, 66)),
        (
            run("transport/tcp", ('"Reno" }   # or "CUBIC", "DCTCP", "BBR"', '"CUBIC" }')),
            "flow2",
            "CUBIC",
            (0.2, 66),
        ),
        (run("network/ecn"), "flow4", "DCTCP, with marks", (0.06, 20)),
    ):
        parts = [[(0, 1 if name == "CUBIC" else 2)]]
        for r in rows(folder, "tcp"):
            if r["after_phase"] != "fast_recovery":
                parts[-1].append((int(r["time_ns"]) / 1e6, int(r["after_cwnd_bytes"]) / 1000))
            elif parts[-1]:
                parts.append([])  # no line while losses are repaired
        for part in parts:
            a.line(part, colour)
        a.label(*at, name, colour)
    return c


@figure
def bbr():
    folder = run("transport/bbr")
    c = Canvas()
    a = c.axes(
        LEFT,
        76,
        WIDTH,
        190,
        (0, 0.9),
        (0, 3),
        [(t / 10, "") for t in range(0, 10, 2)],
        range(4),
        "",
        "Rate of the sender, Gbit/s",
    )
    ms = 1e9
    a.band(0, 0.16, "link")
    a.band(0.16, 0.185, "ack")
    a.label(0.01, 3, "Startup", dy=16)
    a.label(0.195, 3, "ProbeBW", dy=16)
    a.label(0.172, 2.2, "Drain", "ink", "middle")
    points = [(ns / ms, v) for ns, v in sent(folder, 0, 10_000_000, 870_000_000)]
    a.line(points[:-1], "flow1")
    a.label(0.82, 1.6, "tries for more", "flow1", "end")
    queue(
        c,
        folder,
        340,
        190,
        0.9,
        ms,
        1500,
        [(0, "0"), (500, "0.5"), (1000, "1"), (1500, "1.5")],
        [(t / 10, f"{t / 10:g}") for t in range(0, 10, 2)],
        "Time, s",
        "Bytes waiting for the slow link, millions",
    )
    return c


def dcqcn_steps(folder):
    """Rate and target in Gbit/s, and alpha, each with the time in ms at which it changes.

    The timers create no events: a row of dcqcn.csv holds all steps that were due since the
    row before. So each step gets the time at which it was due, and not that of its row.
    """
    one = 2**63
    rate, target, alpha = [(0, 100)], [(0, 100)], [(0, 1)]
    for r in rows(folder, "dcqcn"):
        n = {k: int(v) for k, v in r.items() if k != "kind"}
        value, keep = n["before_alpha_q63"], one - n["g_q63"]
        for k in range(n["alpha_ticks"]):
            reported = k == 0 and n["before_alpha_pending"]
            value = value * keep // one + (n["g_q63"] if reported else 0)
            due = n["before_next_alpha_ns"] + k * n["alpha_interval_ns"]
            alpha.append((due / 1e6, value / one))
        steps = [
            n[f"before_next_{step}_ns"]
            for step, happened in (("increase", "increase_fires"), ("decrease", "decrease_cuts"))
            if n[happened]
        ]
        changed = n["before_current_rate_bps"] != n["after_current_rate_bps"]
        if value != n["after_alpha_q63"] or len(steps) != changed:
            sys.exit(f"dcqcn.csv: the steps of the row at {n['time_ns']} ns are not clear")
        if steps:
            rate.append((steps[0] / 1e6, n["after_current_rate_bps"] / 1e9))
            target.append((steps[0] / 1e6, n["after_target_rate_bps"] / 1e9))
    for line in (rate, target, alpha):
        line.append((n["time_ns"] / 1e6, line[-1][1]))
    return rate, target, alpha


@figure
def dcqcn():
    folder = run("transport/dcqcn")
    c = Canvas()
    ticks = [(t / 10, "") for t in range(0, 9, 2)]
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        220,
        (0, 0.84),
        (0, 105),
        ticks,
        range(0, 101, 25),
        "",
        "Rate of the sender, Gbit/s",
    )
    b = c.axes(LEFT, 332, WIDTH, 100, (0, 0.84), (0, 1.05), ticks, (0, 0.5, 1), "", "alpha")
    rate, target, alpha = dcqcn_steps(folder)
    a.line(target, "quiet", steps=True, width=2, dashed=True)
    a.line(rate, "flow1", steps=True)
    b.line(alpha, "marked", steps=True)
    a.label(0.2, 75, "target", "quiet", dy=-14)
    a.label(0.275, 25, "rate", "flow1")
    b = queue(
        c,
        folder,
        500,
        190,
        0.84,
        1e6,
        120,
        range(0, 121, 40),
        [(t / 10, f"{t / 10:g}") for t in range(0, 9, 2)],
        "Time, ms",
    )
    b.level(30, colour="marked")
    b.label(0.4, 30, "marks begin", "marked", dy=-14)
    return c


@figure
def hpcc():
    folder = run("transport/hpcc")
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        190,
        (0, 60),
        (0, 105),
        [(t, "") for t in range(0, 61, 10)],
        range(0, 101, 25),
        "",
        "Rate of the sender, Gbit/s",
    )
    a.level(50, "the slow link", "quiet")
    of, count = packets(folder), 10
    left = [
        int(r["time_ns"])
        for r in rows(folder, "departures")
        if r["source"] == "0" and is_data(of[r["payload"]])
    ]
    speed = [
        (b / 1000, count * 8000 / (b - a_))
        for a_, b in zip(left, left[count:], strict=False)
        if b < 60_000
    ]
    a.line([(0, 100), *speed], "flow1")
    a.label(5.5, 88, "first window", "flow1")
    queue(c, folder, 306, 150, 60, 1e3, 25, range(0, 26, 10), range(0, 61, 10), "Time, µs")
    return c


@figure
def swift():
    folder = run("transport/swift")
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        190,
        (0, 300),
        (0, 8),
        [(t, "") for t in range(0, 301, 50)],
        range(0, 9, 2),
        "",
        "Time of a packet and its ACK in the network, µs",
    )
    of = packets(folder)
    start = [
        int(r["time_ns"]) - 80
        for r in rows(folder, "departures")
        if r["source"] == "0" and is_data(of[r["payload"]])
    ]
    end = [
        int(r["time_ns"])
        for r in rows(folder, "arrivals")
        if r["node"] == "0" and not is_data(of[r["payload"]])
    ]
    a.line(
        [(e / 1000, (e - s) / 1000) for s, e in zip(start, end, strict=True) if e < 300_000],
        "flow1",
    )
    a.level(6, "target", "marked", "left")
    a.label(300, 3.34, "without a queue", "quiet", "end", dy=16)
    a.c.add(
        "line",
        x1=a.left,
        x2=a.left + a.w,
        y1=a.y(3.34),
        y2=a.y(3.34),
        stroke="[quiet]",
        stroke_width=2,
        stroke_dasharray="8 6",
    )
    queue(c, folder, 306, 150, 300, 1e3, 25, range(0, 26, 10), range(0, 301, 50), "Time, µs")
    return c


@figure
def nscc():
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        270,
        (0, 150),
        (0, 50),
        range(0, 151, 25),
        range(0, 51, 10),
        "Time, µs",
        "Bytes waiting for the slow link, thousands",
    )
    lines = re.findall(r"^ecn.*\n", (PAGES / "transport/nscc.mdx").read_text(), re.MULTILINE)[:3]
    for folder, colour, at, name in (
        (run("transport/nscc", *((x, "") for x in lines)), "quiet", (60, 46), "without marks"),
        (run("transport/nscc"), "queue", (60, 16), "with marks"),
    ):
        points = [(ns / 1000, b / 1000) for ns, b in thin(until(waiting(folder, 3), 150_000), 500)]
        a.line(points, colour, width=2, fill="queue.pale" if colour == "queue" else None)
        a.label(*at, name, "ink" if colour == "queue" else colour)
    return c


@figure
def falcon():
    c = Canvas()
    change = (
        "falcon = { base_target_ns = 3000 }",
        "falcon = { base_target_ns = 3000, ack_request_log2 = 0 }",
    )
    for i, (folder, name) in enumerate(
        (
            (run("transport/falcon"), "An ACK for 16 packets"),
            (run("transport/falcon", change), "An ACK for each packet"),
        )
    ):
        a = queue(
            c,
            folder,
            54 + i * 200,
            140,
            150,
            1e3,
            25,
            range(0, 21, 10),
            [(t, str(t) if i else "") for t in range(80, 151, 10)],
            "Time, µs" if i else "",
            "" if i else "Bytes waiting for the slow link, thousands",
            80,
        )
        a.level(20, colour="dropped")
        if not i:
            a.label(80, 20, "full", "dropped", dx=8, dy=-14)
        a.crosses([(ns / 1000, 22.5) for ns in drops(folder, 3) if ns < 150_000], 6)
        a.label(112, 25, name, "ink", "end", dy=12)
    return c


@figure
def pairing():
    """To whom hosts 0 to 3 of the fat tree send. Hosts e and e + 8 are at edge switch e."""
    c, step, high = Canvas(520), 680 / 8, 176
    for i, name in enumerate(("SwitchOffsetHalf", "SameSwitchNext", "Random")):
        change = [('pairing = "SwitchOffsetHalf"', f'pairing = "{name}"')] if i else []
        folder, pairs = run("transport/flows", *change), {}
        for row in rows(folder, "packets"):
            ports = [int(p) for p in row["route"].split(";")]
            if is_data(row) and row["flow"] != "0":
                last = ports[-1] - 16
                pairs[ports[0]] = last // 4 + 8 * (last % 4)
        top = i * high + 84
        c.text(10, top - 70, name, align="start")
        at = {}
        for e in range(8):
            x = 10 + (e + 0.5) * step
            box(c, x - 38, top + 32, 76, 26, "switch", f"{e}")
            for k in (0, 1):
                at[e + 8 * k] = x - 19 + 38 * k, top
                box(c, x - 19 + 38 * k - 17, top, 34, 28, "host", str(e + 8 * k))
        for n in range(4):
            (x1, y), (x2, _) = at[n], at[pairs[n]]
            x1, x2, rise = x1 - 7, x2 + 7, y - 44 + 10 * n
            arrow(c, [(x1, y - 2), (x1, rise), (x2, rise), (x2, y - 2)], FLOWS[n])
    c.height = 2 * high + 84 + 66
    return c


# Chapter 4


def activity(folder, hosts):
    """What each host does: the times of its computations, and of its messages with their first data.

    A computation is (start, end), and a message (start, end, bytes, number of the flow), in µs.
    """
    computes = {h: {} for h in hosts}
    for r in rows(folder, "collective"):
        h, end = int(r["node_id"]), int(r["after_next_time_ns"])
        if h in computes and r["stage_kind"] == "compute" and r["activated"] == "1":
            computes[h][r["flow_id"]] = (end - int(r["duration_ns"])) / 1000, end / 1000
        h = int(r["cause_target_node"] or -1)
        if h in computes and r["cause_kind"] == "compute":  # also those that waited for nothing
            end = int(r["time_ns"])
            computes[h][r["cause_flow_id"]] = (end - int(r["cause_delay_ns"])) / 1000, end / 1000
    of, messages = packets(folder), {h: {} for h in hosts}
    for r in rows(folder, "departures"):
        packet, h = of[r["payload"]], int(r["source"])
        if h in messages and is_data(packet):
            end, size = int(r["time_ns"]) / 1000, int(packet["size_bytes"])
            start, _, total, _ = messages[h].get(packet["flow"], (end - 0.08, 0, 0, 0))
            messages[h][packet["flow"]] = start, end, total + size, int(packet["flow"])
    return (
        {h: sorted(x.values()) for h, x in computes.items()},
        {h: sorted(x.values()) for h, x in messages.items()},
    )


def timeline(c, top, hosts, begin, end, ticks, name, label="Host", high=46, xname="Time, µs"):
    """Axes with a row for each host. Returns them, and a function that draws a bar."""
    n = len(hosts)
    a = c.axes(
        LEFT,
        top,
        WIDTH,
        n * high,
        (begin, end),
        (0, n),
        ticks,
        [(n - i - 0.5, f"{label} {h}") for i, h in enumerate(hosts)],
        xname,
        name,
        grid=False,
    )

    def bar(row, x1, x2, role, text=None, part=(0, 1)):
        x1, x2 = max(x1, begin), min(x2, end)
        if x1 >= x2:
            return
        y = top + row * high + 5 + part[0] * (high - 10)
        w = max(a.x(x2) - a.x(x1), 1.5)
        h = (part[1] - part[0]) * (high - 10)
        if w > 6:
            c.rect(a.x(x1), y, w, h, role)
        else:
            c.add("rect", x=a.x(x1), y=y, width=w, height=h, fill=f"[{role}.line]")
        if text:
            c.text(a.x(x1) + w / 2, y + h / 2, text)

    return a, bar


PARTS = ("flow1", "flow2", "flow3", "flow4")  # the four parts of a vector


@figure
def ring_time():
    c = Canvas()
    _, messages = activity(run("workloads/collectives", file="ring"), range(4))
    _, bar = timeline(
        c, 50, range(4), 0, 560, range(0, 501, 100), "Which part of the vector each host sends"
    )
    for h in range(4):
        for step, (start, end, _, _) in enumerate(messages[h]):
            part = (h - step) % 4
            bar(h, start, end, PARTS[part], str(part))
    return c


@figure
def order():
    c = Canvas()
    computes, messages = activity(run("workloads/order", file="step"), range(4))
    _, bar = timeline(c, 50, range(4), 0, 730, range(0, 701, 100), "What each host does")
    for h in range(4):
        for start, end in computes[h]:
            bar(h, start, end, "host", "computes" if end - start > 120 else None)
        for step, (start, end, _, _) in enumerate(messages[h]):
            part = (h - step) % 4
            bar(h, start, end, PARTS[part], str(part))
    return c


@figure
def alltoall():
    """How much each host gets, with the program for the draw that stands on the page."""
    page = (PAGES / "workloads/algorithms.mdx").read_text()
    names = {}
    with contextlib.redirect_stdout(None):
        exec(re.search(r"```python\n(M = .*?)```", page, re.DOTALL)[1], names)  # noqa: S102
    drawn = names["draw"](4, 7, 8, 2, 1000, 1000)
    equal = [[500_000] * 4 for _ in range(4)]
    c = Canvas()
    for i, (matrix, name) in enumerate(((equal, "Equal parts"), (drawn, "Popular experts"))):
        last = i == 1
        a = c.axes(
            LEFT,
            54 + i * 218,
            WIDTH,
            150,
            (0, 3.2),
            (0, 4),
            [(x, f"{x:g}" if last else "") for x in (0, 1, 2, 3)],
            [(3.5 - h, f"Host {h}") for h in range(4)],
            "Millions of bytes that a host receives" if last else "",
            name,
            grid=False,
        )
        for to in range(4):
            x = 0
            for source in range(4):
                if source != to:
                    w = matrix[source][to] / 1e6
                    c.rect(a.x(x), a.top + to * 37.5 + 4, w * WIDTH / 3.2, 29, PARTS[source])
                    if w > 0.16:
                        c.text(a.x(x + w / 2), a.top + to * 37.5 + 19, str(source))
                    x += w
    return c


@figure
def training_step():
    """One training step on four GPUs."""
    computes, messages = activity(run("workloads/training-step", file="train"), range(4))
    gradients = max(m[2] for m in messages[0])

    def role(m):
        if m[2] == gradients:
            return "flow2"
        return "flow4" if m[2] > 500_000 else "flow1" if m[0] < 205 else "flow3"

    c = Canvas()
    _, bar = timeline(c, 104, range(4), 0, 600, range(0, 601, 100), "", "GPU", 50)
    for i, (x, r, words) in enumerate(
        (
            (10, "host", "computes, or exchanges data within its server"),
            (10, "flow1", "tokens for experts, and results"),
            (370, "flow2", "gradients"),
            (10, "flow3", "small messages at the end"),
            (370, "flow4", "changed parameters"),
        )
    ):
        y = 16 + (i + 1) // 2 * 30
        c.rect(x, y - 8, 22, 16, r)
        c.text(x + 32, y, words, align="start")
    for g in range(4):
        for start, end in computes[g]:
            bar(g, start, end, "host", part=(0, 0.45))
        for m in messages[g]:
            bar(g, m[0], m[1], role(m), part=(0.5, 1))
    return c


@figure
def inference():
    computes, messages = activity(run("workloads/inference"), range(2))
    c = Canvas()
    for top, begin, end, ticks, name in (
        (110, 0, 240, range(0, 241, 50), "The whole run"),
        (330, 182.504, 208.672, range(185, 209, 5), "The first decode step"),
    ):
        a, bar = timeline(c, top, range(2), begin, end, ticks, name, "GPU", 54)
        for g in range(2):
            for start, stop in computes[g]:
                bar(g, start, stop, "host", part=(0, 0.45))
            for i, m in enumerate(messages[g]):
                bar(g, m[0], m[1], "flow2" if i % 2 else "flow1", part=(0.5, 1))
        if begin == 0:
            for t in (182.504, 208.672, 234.84):
                c.add(
                    "line",
                    x1=a.x(t),
                    x2=a.x(t),
                    y1=top,
                    y2=top + 108,
                    stroke="[ink]",
                    stroke_width=2,
                )
            a.label(182.5, 2, "prefill", "ink", "end", dx=-4, dy=-14)
            a.label(212, 2, "2 tokens", "ink", "middle", dy=-14)
    for x, r, words in (
        (10, "host", "computes"),
        (160, "flow1", "tokens to the experts"),
        (420, "flow2", "results"),
    ):
        c.rect(x, 8, 22, 16, r)
        c.text(x + 32, 16, words, align="start")
    return c


# Chapter 5


@figure
def gpu_round():
    """The line that page run/engine gives for an RTX 4090: 55 µs for each round, 0.62 ns for each event."""
    page = (PAGES / "run/engine.mdx").read_text()
    fixed, each = map(
        float, re.search(r"about (\d+) µs for each round, and ([\d.]+) ns for each", page).groups()
    )
    c = Canvas()
    a = c.axes(
        LEFT,
        50,
        WIDTH,
        260,
        (0, 200),
        (0, 200),
        range(0, 201, 50),
        range(0, 201, 50),
        "Events in a round, thousands",
        "Time of a round on the GPU, µs",
    )
    c.add(
        "rect", x=a.x(0), y=a.y(fixed), width=WIDTH, height=a.y(0) - a.y(fixed), fill="[link.fill]"
    )
    top = fixed + 200 * each
    corners = ((0, fixed), (200, top), (200, fixed))
    c.add(
        "polygon",
        points=" ".join(f"{a.x(x):.1f},{a.y(y):.1f}" for x, y in corners),
        fill="[cuda.pale]",
    )
    a.line([(0, fixed), (200, top)], "ink")
    a.label(100, 14, "the round itself, 55 µs", "ink", "middle")
    a.label(172, 80, "its events", "ink", "middle")
    for events in (3, 100):
        a.dots([(events, fixed + events * each)], "marked", 7)
    a.label(3, 57, "3,000 events", "ink", dx=12, dy=20)
    a.label(100, 117, "100,000 events", "ink", "end", dx=-12, dy=-14)
    return c


@figure
def two_flows():
    """The data of both flows that has arrived. The time between 250 µs and one second is left out."""
    folder = run("run/results", file="two-flows")
    of, have, curves = packets(folder), collections.Counter(), {"0": [(0, 0)], "1": [(0, 0)]}
    for r in rows(folder, "arrivals"):
        flow = of[r["payload"]]["flow"]
        if r["disposition"] == "delivered" and is_data(of[r["payload"]]):
            have[flow] += int(of[r["payload"]]["size_bytes"]) / 1000
            curves[flow].append((int(r["time_ns"]) / 1000, have[flow]))
    c, name = Canvas(), "Data that has arrived, thousands of bytes"
    a = c.axes(LEFT, 50, 200, 250, (0, 250), (0, 210), (0, 100, 200), range(0, 201, 50), "", name)
    late, ticks = 1_000_000, [(1_000_000, "1 s"), (1_000_200, "+ 200 µs"), (1_000_400, "+ 400 µs")]
    grid = [(y, "") for y in range(0, 201, 50)]
    b = c.axes(LEFT + 234, 50, 360, 250, (late, late + 450), (0, 210), ticks, grid, "Time", "")
    c.text(LEFT + 200, 348, "Time, µs", align="end")
    for flow, colour in (("0", "flow1"), ("1", "flow2")):
        first = [p for p in curves[flow] if p[0] < 250]
        then = [p for p in curves[flow] if p[0] > 250]
        height = first[-1][1]
        a.line([*first, (250, height)], colour, steps=True)
        b.line([(late, height), *then, (late + 450, 200)], colour, steps=True)
    b.label(late + 20, 200, "flow 0 is complete", "flow1", dy=18)
    b.label(late + 20, 93, "flow 1 begins again\nafter its timeout", "flow2")
    return c


if __name__ == "__main__":
    for name in sys.argv[1:] or FIGURES:
        canvas = FIGURES[name]()
        canvas.save(name)
        print(name, canvas.height)
