#!/usr/bin/env python3
"""Report switch queues from a fresh serial or multicore run with --observe full.

Run python3 examples/port_stats.py DIR. Each switch port in a Days TOML
scenario has one queue. With adaptive routing a node is a whole switch with
several queues. The route of a packet tells which queue it joins. Admissions add waiting bytes. A schedule or select
in fifo.csv removes them at service start. Departures count completed sends.
Max and mean sample after each change, including simultaneous changes in
event order (admissions before service). The time-weighted mean integrates
waiting bytes from zero to simulated_ns, including idle time and the tail.

A trimmed packet counts with the size of its header from the port that trims it.

ECN marks count AQM mark decisions at this queue. PFC pauses count received
pause controls. Paused time is the union of intervals in which at least one
priority has a pause controller, even if other priorities can transmit.
"""

import argparse
import csv
import heapq
import json
import sys
from dataclasses import dataclass, field
from pathlib import Path


@dataclass
class Queue:
    queue_id: int
    link: int
    enqueued_packets: int = 0
    enqueued_bytes: int = 0
    departed_packets: int = 0
    departed_bytes: int = 0
    dropped_packets: int = 0
    dropped_bytes: int = 0
    ecn_marks: int = 0
    pfc_pauses: int = 0
    paused_ns: int = 0
    paused_since: int = 0
    header: int = 0  # The size that a trimmed packet has from this port on.
    paused: set = field(default_factory=set)
    waiting: int = 0
    previous_ns: int = 0
    maximum: int = 0
    samples: int = 0
    total: int = 0
    byte_ns: int = 0

    def control(self, row):
        time = int(row["time_ns"])
        self.pfc_pauses += row["control_action"] == "pause"
        if row["after_controllers"]:
            if not self.paused:
                self.paused_since = time
            self.paused.add(row["priority"])
        elif self.paused:
            self.paused.discard(row["priority"])
            if not self.paused:
                self.paused_ns += time - self.paused_since

    def change(self, time, delta):
        self.byte_ns += self.waiting * (time - self.previous_ns)
        self.waiting += delta
        if self.waiting < 0 or time < self.previous_ns:
            raise ValueError(f"inconsistent queue history for link {self.link}")
        self.previous_ns = time
        self.maximum = max(self.maximum, self.waiting)
        self.samples += 1
        self.total += self.waiting

    def occupancy(self, end):
        area = self.byte_ns + self.waiting * (end - self.previous_ns)
        return self.maximum, self.total / max(1, self.samples), area / end


def report(directory):
    with (directory / "summary.json").open(encoding="utf-8") as stream:
        summary = json.load(stream)
    files = summary.get("files", {})
    if "fifo.csv" not in files:
        raise ValueError("need a serial or multicore --observe full run with switch queues")
    end = summary["simulated_ns"]
    if end <= 0:
        raise ValueError("time-weighted occupancy requires positive simulated time")

    # A reused --force directory may contain files from an earlier run.
    def rows(name):
        if name not in files:
            raise ValueError(f"missing {name} in summary.json")
        path = directory / name
        if path.stat().st_size != files[name]["bytes"]:
            raise ValueError(f"{name} size differs from summary.json")
        count = 0
        with path.open(newline="", encoding="utf-8") as stream:
            for count, row in enumerate(csv.DictReader(stream), 1):
                yield row
        if count != files[name]["records"]:
            raise ValueError(f"{name} record count differs from summary.json")

    sizes, routes = {}, {}
    for row in rows("packets.csv"):
        sizes[row["payload"]] = int(row["size_bytes"])
        routes[row["payload"]] = iter(row["route"].split(";")[1:])
    ports, links, whole = {}, {}, {}
    # Both streams are in event order. Read declarations first, then admissions
    # before starts on ties, without keeping a second copy of the packet history.
    arrivals = (
        r for r in rows("arrivals.csv") if r["disposition"] not in ("delivered", "feedback")
    )
    service = (
        r for r in rows("fifo.csv")
        # "trim" and "enqueue_high" are the second queue's rows; arrivals.csv counts both.
        if r["kind"]
        not in ("enqueue", "enqueue_high", "trim", "depart", "external_depart", "external_drop")
    )
    for row in heapq.merge(arrivals, service, key=lambda r: int(r["time_ns"] or -1)):
        if "disposition" in row:
            kind, link = row["disposition"], next(routes[row["payload"]], None)
            if kind == "trimmed" and link is None:
                continue  # The receiver took the header.
            port = links[int(link)]
        else:
            kind, key = row["kind"], (int(row["node_id"]), int(row["queue_id"]))
        if kind in ("initial", "initial_trim", "SP", "DRR", "WRR", "WFQ"):
            link = int(row["egress_link"])
            if key in ports or link in links or row["paused_priorities"]:
                raise ValueError("expected one initially unpaused queue per switch port")
            ports[key] = links[link] = Queue(key[1], link)
            if kind == "initial_trim":
                links[link].header = int(row["size_bytes"])
            continue
        if kind in ("initial_queued", "initial_in_service", "checkpoint_arrival"):
            raise ValueError("checkpoint queues are unsupported")
        if "disposition" not in row:
            port = ports[key]
        time = int(row["time_ns"])
        if kind == "trimmed":
            # Earlier ports sent the whole packet; from here on only its header moves.
            whole[row["payload"]] = time, sizes[row["payload"]]
            sizes[row["payload"]] = port.header
        size = sizes[row["payload"]]
        if kind in ("admitted", "trimmed"):
            port.enqueued_packets += 1
            port.enqueued_bytes += size
            port.change(time, size)
        elif kind in ("schedule", "select"):
            port.change(time, -size)
        elif kind == "dropped":
            port.dropped_packets += 1
            port.dropped_bytes += size
        else:
            raise ValueError(f"unknown queue event {kind}")
    if not ports:
        raise ValueError("no switch ports declared in fifo.csv")

    for row in rows("departures.csv"):
        port = links.get(int(row["link"]))
        if port:
            port.departed_packets += 1
            trimmed_ns, size = whole.get(row["payload"], (-1, 0))
            if int(row["time_ns"]) > trimmed_ns:
                size = sizes[row["payload"]]
            port.departed_bytes += size

    if "aqm.csv" in files:
        for row in rows("aqm.csv"):
            if row["action"] == "mark":
                ports[int(row["node_id"]), int(row["queue_id"])].ecn_marks += 1
    if "pfc.csv" in files:
        for row in rows("pfc.csv"):
            port = ports.get((int(row["node_id"]), int(row["queue_id"])))
            if port and row["kind"] == "control":
                port.control(row)

    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow([
        "node_id", "queue_id", "egress_link", "enqueued_packets", "enqueued_bytes",
        "departed_packets", "departed_bytes", "dropped_packets", "dropped_bytes",
        "ecn_marks", "pfc_pauses", "paused_ns", "max_waiting_bytes",
        "mean_waiting_bytes", "time_weighted_waiting_bytes",
    ])
    for (node, _), port in sorted(ports.items()):
        paused_ns = port.paused_ns + (end - port.paused_since if port.paused else 0)
        writer.writerow([
            node, port.queue_id, port.link, port.enqueued_packets, port.enqueued_bytes,
            port.departed_packets, port.departed_bytes, port.dropped_packets,
            port.dropped_bytes, port.ecn_marks, port.pfc_pauses, paused_ns,
            *port.occupancy(end),
        ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("directory", metavar="DIR", type=Path)
    args = parser.parse_args()
    try:
        report(args.directory)
    except (OSError, ValueError, csv.Error, KeyError, TypeError) as error:
        parser.error(f"cannot read Days observations ({error})")
