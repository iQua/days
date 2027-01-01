"""Runs for the figures of the documentation of Days. See ../README.md.

Every figure shows the scenario that stands on its page. This program takes it from
there, runs `days` with --observe full, and writes data/NAME.csv, which plots.R draws.
Five drawings of networks and packets, which also need a run, it draws itself:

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


def table(name, x, y, **series):
    """Writes data/NAME.csv, which plots.R draws. A series is a list of points, or of beginnings and ends."""
    lines = [f"series,{x},{y}"]
    for key, points in series.items():
        lines += [f"{key},{round(at, 6)},{value:.7g}" for at, value in points]
    (HERE / "data" / f"{name}.csv").write_text("\n".join(lines) + "\n")


def kept(points):
    """The points of a curve that keeps its value until the next one, without those that change nothing."""
    last = len(points) - 1
    return [p for i, p in enumerate(points) if i in (0, last) or p[1] != points[i - 1][1]]


def bytes_waiting(folder, end, unit=1e6, start=0, port=3, step=None):
    """What waits at a port, in thousands of bytes, up to a time in ns. At most about 1,300 points."""
    points = [p for p in until(waiting(folder, port), end) if p[0] >= start]
    points = thin(points, step or (end - start) / 300)
    return kept([(ns / unit, b / 1000) for ns, b in points])


def arrived(folder, unit, weight=lambda packet: 1, flow=None):
    """The sum of the data that has reached its host, after each packet."""
    of, have, points = packets(folder), 0, [(0, 0)]
    for r in rows(folder, "arrivals"):
        packet = of[r["payload"]]
        if r["disposition"] == "delivered" and is_data(packet) and flow in (None, packet["flow"]):
            have += weight(packet)
            points.append((int(r["time_ns"]) / unit, have))
    return points


def size(packet):
    return int(packet["size_bytes"]) / 1000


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
def spraying_paths():
    c = Canvas()
    fat_tree(c, 0, sprayed()[1])
    c.height = 246
    return c


def sprayed():
    """The first 32 packets of flow 0 when they arrive, and the routes that it uses."""
    folder = run("network/spraying")
    of = packets(folder)
    mine = [
        r["payload"]
        for r in rows(folder, "departures")
        if r["source"] == "0" and is_data(of[r["payload"]])
    ]
    number = {key: i for i, key in enumerate(mine[:32])}
    came = [
        (int(r["time_ns"]) / 1000, number[r["payload"]], of[r["payload"]]["route"])
        for r in rows(folder, "arrivals")
        if r["disposition"] == "delivered" and r["payload"] in number
    ]
    return came, sorted({route for _, _, route in came})


@figure
def spraying_order():
    came, paths = sprayed()
    of_path = {
        f"path{i + 1}": [(us_, n) for us_, n, route in came if route == path]
        for i, path in enumerate(paths)
    }
    table("spraying-order", "us", "packet", **of_path)


@figure
def plb():
    curves = {}
    for name, changes in (("without", [(", plb = {} }", " }")]), ("with", [])):
        points = [
            (ns / 1e6, v) for ns, v in sent(run("network/plb", *changes), 0, 20_000, 1_240_000)
        ]
        while points[-1][1] == 0:
            points.pop()
        curves[name] = points[:-1]  # the last interval is not full
    table("plb", "ms", "value", **curves)


@figure
def ecn_queue():
    plain = (
        "ecn = { kmin_bytes = 30000, kmax_bytes = 30000, pmax = 1 }   # mark from 30,000 waiting bytes on\n",
        "",
    )
    limit = ("ecn_capacity_bytes = 100000      # drop what does not fit into 100,000 bytes\n", "")
    reno = run("network/ecn", plain, limit, ("DCTCP", "Reno"), file="ecn")
    table(
        "ecn-queue",
        "ms",
        "value",
        reno=bytes_waiting(reno, 700_000),
        dctcp=bytes_waiting(run("network/ecn"), 700_000),
    )


@figure
def ecn_probability():
    """The example of the page, in thousands of bytes."""
    page = (PAGES / "network/ecn.mdx").read_text()
    low, high, most = map(
        float,
        re.search(
            r"take `kmin_bytes = (\d+)`, `kmax_bytes = (\d+)` and `pmax = ([\d.]+)`", page
        ).groups(),
    )
    low, high = low / 1000, high / 1000
    table(
        "ecn-probability",
        "kb",
        "value",
        low=[(0, 0), (low, 0), (high, most)],
        high=[(high, 1), (high + 20, 1)],
        example=[(30, most * (30 - low) / (high - low))],
    )


@figure
def trimming_run():
    change = (
        "trim = { trimmed_capacity_bytes = 4096 }   # headers that can wait, in bytes\n",
        "",
    )
    table(
        "trimming-run",
        "us",
        "packets",
        without=arrived(run("network/trimming", change), 1000),
        trimming=arrived(run("network/trimming"), 1000),
    )


@figure
def pfc():
    folder, halts, begin = run("network/pfc"), [], None
    for r in rows(folder, "pfc"):
        if r["kind"] == "control" and r["node_id"] == "0":
            if r["control_action"] == "pause":
                begin = int(r["time_ns"])
            elif begin is not None:
                if begin < 20_000:
                    halts.append((begin / 1000, min(int(r["time_ns"]) / 1000, 20)))
                begin = None
    table("pfc", "us", "value", queue=bytes_waiting(folder, 20_000, 1e3), paused=halts)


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
    table("wan", "ms", "value", arrived=arrived(run("network/links", file="wan"), 1e6, size))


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


@figure
def senders():
    curves = {}
    for name in ("DCQCN", "HPCC", "Swift", "NSCC"):
        folder = run(f"transport/{name.lower()}")
        curves[name] = bytes_waiting(folder, 900_000)
        curves[f"{name} done"] = [(last_data(folder) / 1e6, 0)]
    table("senders", "ms", "value", **curves)


@figure
def tcp_window():
    folder = run("transport/tcp")
    parts, repairs, begin = [[(0, 2)]], [], None
    for r in rows(folder, "tcp"):
        ms = int(r["time_ns"]) / 1e6
        if r["after_phase"] == "fast_recovery":
            begin = ms if begin is None else begin
            continue
        if begin is not None:
            repairs.append((begin, ms))
            begin = None
            parts.append([])
        parts[-1].append((ms, int(r["after_cwnd_bytes"]) / 1000))
    table(
        "tcp-window",
        "ms",
        "value",
        **{f"window{i}": thin(part, 0.002) for i, part in enumerate(parts)},
        repair=repairs,
        queue=bytes_waiting(folder, 680_000),
        lost=[(ns / 1e6, 0) for ns in drops(folder, 3)],
    )


@figure
def tcp_growth():
    curves = {}
    cubic = ('"Reno" }   # or "CUBIC", "DCTCP", "BBR"', '"CUBIC" }')
    for folder, name in (
        (run("transport/tcp"), "Reno"),
        (run("transport/tcp", cubic), "CUBIC"),
        (run("network/ecn"), "DCTCP"),
    ):
        part, points = 0, [(0, 1 if name == "CUBIC" else 2)]
        for r in rows(folder, "tcp"):
            if r["after_phase"] != "fast_recovery":
                points.append((int(r["time_ns"]) / 1e6, int(r["after_cwnd_bytes"]) / 1000))
            elif points:  # no line while losses are repaired
                curves[f"{name} {part}"] = thin(points, 0.002)
                part, points = part + 1, []
        if points:
            curves[f"{name} {part}"] = thin(points, 0.002)
    table("tcp-growth", "ms", "value", **curves)


@figure
def bbr():
    folder = run("transport/bbr")
    rate = [(ns / 1e9, v) for ns, v in sent(folder, 0, 10_000_000, 870_000_000)]
    table("bbr", "s", "value", rate=rate[:-1], queue=bytes_waiting(folder, 900_000_000, 1e9))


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
    rate, target, alpha = (kept(points) for points in dcqcn_steps(folder))
    waits = bytes_waiting(folder, waiting(folder, 3)[-1][0], step=2800)
    table("dcqcn", "ms", "value", rate=rate, target=target, alpha=alpha, queue=waits)


@figure
def hpcc():
    folder = run("transport/hpcc")
    of, count = packets(folder), 10
    left = [
        int(r["time_ns"])
        for r in rows(folder, "departures")
        if r["source"] == "0" and is_data(of[r["payload"]])
    ]
    speed = [
        (b / 1000, count * 8000 / (b - a))
        for a, b in zip(left, left[count:], strict=False)
        if b < 60_000
    ]
    table("hpcc", "us", "value", rate=[(0, 100), *speed], queue=bytes_waiting(folder, 60_000, 1e3))


@figure
def swift():
    folder = run("transport/swift")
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
    delay = [(e / 1000, (e - s) / 1000) for s, e in zip(start, end, strict=True) if e < 300_000]
    table("swift", "us", "value", delay=delay, queue=bytes_waiting(folder, 300_000, 1e3))


@figure
def nscc():
    lines = re.findall(r"^ecn.*\n", (PAGES / "transport/nscc.mdx").read_text(), re.MULTILINE)[:3]
    table(
        "nscc",
        "us",
        "value",
        without=bytes_waiting(run("transport/nscc", *((x, "") for x in lines)), 150_000, 1e3),
        marks=bytes_waiting(run("transport/nscc"), 150_000, 1e3),
    )


@figure
def falcon():
    change = (
        "falcon = { base_target_ns = 3000 }",
        "falcon = { base_target_ns = 3000, ack_request_log2 = 0 }",
    )
    curves = {}
    for name, changes in (("sixteen", []), ("each", [change])):
        folder = run("transport/falcon", *changes)
        curves[name] = bytes_waiting(folder, 150_000, 1e3, 80_000)
        curves[f"{name} lost"] = [(ns / 1e3, 0) for ns in drops(folder, 3) if ns < 150_000]
    table("falcon", "us", "value", **curves)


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


def bars(name, found):
    """Writes data/NAME.csv with a line for each bar of a time line: who, from when to when, and what."""
    lines = ["row,start,end,what,label"]
    lines += [f"{row},{a:.6g},{b:.6g},{what},{label}" for row, a, b, what, label in found]
    (HERE / "data" / f"{name}.csv").write_text("\n".join(lines) + "\n")


def ring_bars(messages):
    """The messages of four hosts in a ring, with the part of the vector that each one carries."""
    for h in range(4):
        for step, (start, end, _, _) in enumerate(messages[h]):
            part = (h - step) % 4
            yield h, start, end, FLOWS[part], part


@figure
def ring_time():
    _, messages = activity(run("workloads/collectives", file="ring"), range(4))
    bars("ring-time", ring_bars(messages))


@figure
def order():
    computes, messages = activity(run("workloads/order", file="step"), range(4))
    work = [
        (h, a, b, "host", "computes" if b - a > 120 else "")
        for h in range(4)
        for a, b in computes[h]
    ]
    bars("order", [*work, *ring_bars(messages)])


@figure
def alltoall():
    """How much each host gets, with the program for the draw that stands on the page."""
    page = (PAGES / "workloads/algorithms.mdx").read_text()
    names = {}
    with contextlib.redirect_stdout(None):
        exec(re.search(r"```python\n(M = .*?)```", page, re.DOTALL)[1], names)  # noqa: S102
    drawn = names["draw"](4, 7, 8, 2, 1000, 1000)
    lines = ["panel,to,source,bytes"]
    for panel, matrix in (("equal", [[500_000] * 4] * 4), ("popular", drawn)):
        lines += [
            f"{panel},{to},{source},{matrix[source][to]}"
            for to in range(4)
            for source in range(4)
            if source != to
        ]
    (HERE / "data/alltoall.csv").write_text("\n".join(lines) + "\n")


@figure
def training_step():
    """One training step on four GPUs."""
    computes, messages = activity(run("workloads/training-step", file="train"), range(4))
    gradients = max(m[2] for m in messages[0])

    def what(m):
        if m[2] == gradients:
            return "gradients"
        return "parameters" if m[2] > 500_000 else "tokens" if m[0] < 205 else "small"

    work = [(g, a, b, "host", "") for g in range(4) for a, b in computes[g]]
    bars(
        "training-step",
        [*work, *((g, m[0], m[1], what(m), "") for g in range(4) for m in messages[g])],
    )


@figure
def inference():
    computes, messages = activity(run("workloads/inference"), range(2))
    work = [(g, a, b, "host", "") for g in range(2) for a, b in computes[g]]
    kinds = ("tokens", "results")
    bars(
        "inference",
        [
            *work,
            *(
                (g, m[0], m[1], kinds[i % 2], "")
                for g in range(2)
                for i, m in enumerate(messages[g])
            ),
        ],
    )


# Chapter 5


@figure
def two_flows():
    """The data of both flows that has arrived."""
    folder = run("run/results", file="two-flows")
    table("two-flows", "us", "value", **{f"flow{f}": arrived(folder, 1e3, size, f) for f in "01"})


if __name__ == "__main__":
    for name in sys.argv[1:] or FIGURES:
        canvas = FIGURES[name]()
        if canvas:
            canvas.save(name)
            print(name, canvas.height)
        else:
            print(f"data/{name}.csv: now run Rscript plots.R {name}")
