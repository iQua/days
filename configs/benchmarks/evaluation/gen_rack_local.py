#!/usr/bin/env python3
"""Generate byte-terminated rack-local fixtures for the legacy and current engines.

Run from the repository root with
    python3 configs/benchmarks/evaluation/gen_rack_local.py

The legacy simulator emits an extra packet per duration-terminated flow. Exact
byte counts make packet totals comparable across engines. Both use the default
shortest-path table because the legacy simulator lacks ECMP. That table can
concentrate cross-pod traffic on one aggregation switch and one core per source
pod for an offset permutation. Keeping most traffic within racks spreads the work.

With the defaults, 16,896 flows send 1,000-byte packets. The k = 32 fat tree
numbers hosts by ordinal first, with host(o, s) = o * 512 + s.

  A  Each host sends to the next ordinal in its rack, wrapping modulo 16
     (8,192 flows at 320 packets/s).
  B  Each host sends to the same ordinal on the next edge switch in its pod,
     wrapping within the pod (8,192 flows at 20 packets/s).
  C  Ordinal zero on each edge sends to ordinal zero one pod ahead, wrapping
     modulo 512 edge switches (512 flows at 20 packets/s).

The single-threaded and accelerated two-worker legacy configurations share
the same flow order. The current compiler lowers both to the same image.
The original generator is in days-gpu/evidence/P11/slide-preview/gen_slide.py
(measured at 60d13ad).
"""

import argparse
import os

K = 32
SWITCHES_PER_POD = K // 2  # 16
EDGE_SWITCHES = K * K // 2  # 512
HOSTS_PER_EDGE = K // 2  # 16
PACKET_BYTES = 1000

HEADER = '''# Rack-local legacy comparison (%(arm)s). Generated file. Do not edit by hand.
#
# Regenerate with python3 configs/benchmarks/evaluation/gen_rack_local.py
# Both engines use default shortest paths. The legacy simulator lacks ECMP,
# so most packets stay within racks to avoid concentrating traffic at the core.
# Exact byte limits avoid an extra legacy packet on duration-terminated flows.
#
# %(flows)d flows on a k = 32 fat tree with 16 hosts per edge switch
#   A intra-rack             %(count_a)6d flows, %(rate_a)d pkt/s, %(size_a)d B
#   B intra-pod cross-rack   %(count_b)6d flows, %(rate_b)d pkt/s, %(size_b)d B
#   C cross-pod              %(count_c)6d flows, %(rate_c)d pkt/s, %(size_c)d B
seed = 1000
duration = %(stop)g
threading = "%(threading)s"
%(extra)slog_path = "logs/evaluation/rack_local_%(arm)s"

[topology]
    category = "FatTree"
[topology.fat_tree]
    k = 32
    hosts_per_edge = 16

[switch]
    port_rate = 3200000
    capacity = 100
    weights = [1]
    discipline = "FIFO"
    drop = "TailDrop"

'''


def interval(rate):
    """Exact decimal seconds per packet. Rates are chosen so the reciprocal terminates."""
    value = 1.0 / rate
    return f"{value:.12f}".rstrip("0")


def host(ordinal, switch):
    return ordinal * EDGE_SWITCHES + switch


def build_flows(send_seconds, rate_a, rate_b, rate_c):
    interval_a, interval_b, interval_c = interval(rate_a), interval(rate_b), interval(rate_c)
    size_a = int(rate_a * send_seconds) * PACKET_BYTES
    size_b = int(rate_b * send_seconds) * PACKET_BYTES
    size_c = int(rate_c * send_seconds) * PACKET_BYTES

    body = []
    counts = {"A": 0, "B": 0, "C": 0}

    def flow(component, source, target, size, step):
        counts[component] += 1
        body.append(
            '[[flow]]\nflow_type = "PacketDistribution"\ngraph = [[%d, %d]]\n'
            'traffic = {initial_delay = 1.0, size = %d, '
            'arr_dist = {type = "Uniform", low = %s, high = %s}, '
            'pkt_size_dist = {type = "Uniform", low = 1000, high = 1000}}\n'
            % (source, target, size, step, step)
        )

    # A: intra-rack permutation, both endpoints on the same edge switch.
    if size_a > 0:
        for switch in range(EDGE_SWITCHES):
            for ordinal in range(HOSTS_PER_EDGE):
                flow(
                    "A",
                    host(ordinal, switch),
                    host((ordinal + 1) % HOSTS_PER_EDGE, switch),
                    size_a,
                    interval_a,
                )
    # B: intra-pod, cross-rack permutation.
    if size_b > 0:
        for switch in range(EDGE_SWITCHES):
            pod, index = switch // SWITCHES_PER_POD, switch % SWITCHES_PER_POD
            partner = pod * SWITCHES_PER_POD + (index + 1) % SWITCHES_PER_POD
            for ordinal in range(HOSTS_PER_EDGE):
                flow("B", host(ordinal, switch), host(ordinal, partner), size_b, interval_b)
    # C: cross-pod, the component that reaches aggregation and core switches.
    if size_c > 0:
        for switch in range(EDGE_SWITCHES):
            partner = (switch + SWITCHES_PER_POD) % EDGE_SWITCHES
            flow("C", host(0, switch), host(0, partner), size_c, interval_c)

    return "".join(body), counts, (size_a, size_b, size_c)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--send-seconds", type=float, default=15.0)
    parser.add_argument("--rate-a", type=int, default=320, help="intra-rack packets per second")
    parser.add_argument("--rate-b", type=int, default=20, help="intra-pod cross-rack packets/s")
    parser.add_argument("--rate-c", type=int, default=20, help="cross-pod packets per second")
    parser.add_argument("--out-dir", default=os.path.dirname(os.path.abspath(__file__)))
    arguments = parser.parse_args()

    flows, counts, sizes = build_flows(
        arguments.send_seconds, arguments.rate_a, arguments.rate_b, arguments.rate_c
    )
    total = counts["A"] + counts["B"] + counts["C"]
    # Start after one second and allow two seconds for the fabric to drain.
    stop = 1.0 + arguments.send_seconds + 2.0

    for arm, threading, extra in (
        ("st", "single", ""),
        ("mt", "multiple", 'concurrency_level = "accelerated"\nhot_workers = 2\n'),
    ):
        path = os.path.join(arguments.out_dir, "rack_local_%s.toml" % arm)
        with open(path, "w") as handle:
            handle.write(
                HEADER
                % {
                    "arm": arm,
                    "flows": total,
                    "count_a": counts["A"],
                    "count_b": counts["B"],
                    "count_c": counts["C"],
                    "rate_a": arguments.rate_a,
                    "rate_b": arguments.rate_b,
                    "rate_c": arguments.rate_c,
                    "size_a": sizes[0],
                    "size_b": sizes[1],
                    "size_c": sizes[2],
                    "stop": stop,
                    "threading": threading,
                    "extra": extra,
                }
            )
            handle.write(flows)
        print(path, total, "flows")


if __name__ == "__main__":
    main()
