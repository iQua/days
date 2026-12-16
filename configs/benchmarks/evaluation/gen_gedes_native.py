#!/usr/bin/env python3
"""Generate the native GeDES k = 32 TCP completion workload for Days.

Run from the repository root with
    python3 configs/benchmarks/evaluation/gen_gedes_native.py

The default output is `gedes_native_k32.toml` beside this generator.
`tests/gedes_native_fixtures.rs` checks regeneration byte for byte, the
source digest, every transfer and the independent endpoint permutation.

Source and reproducibility
--------------------------
GeDES revision 1376c638a0ae66116430f953da137d0c536675ad uses this published
sweep row in `script.py:99-105`:

    --ft_k=32 --packet_pool_size=10000000 --average_flow_size=10000 --flow_time_range=10000000

The seeded build used `--rng_seed=41` in place of the random-device seed.
The original output on boston was `~/gedes-bench/runs/k32pub_seed41_a.csv`.
Its MD5 f9eec61c11a29a998d2c849f120eb396 matched the run on madrid (GB10,
sm_121, CUDA 13.0, aarch64). The saturated variant used a different time
range of 1,000 ns and has a different digest starting with e94a96ea.

Use the emitted `gedes_k32_seed41_flows.csv` directly. This preserves the
exact draws from std::mt19937 and std::uniform_real_distribution across
platforms. In `GeDES_code/code/c++/src/components/topology.cc:1504-1690`,
GeDES draws exponential flow sizes capped at 20,000 segments of 1,460 bytes
and exponential start times with a mean of 10 ms.

Mapping to Days
---------------
GeDES assigns address 0xC0A80000 + switch * 48 + ordinal to host
n = switch * 16 + ordinal (topology.cc:169). Days numbers hosts in
ordinal-major order, so the corresponding ID is (n % 16) * 512 + n // 16.
The GeDES half-offset permutation maps to the same rack ordinal on the
switch 256 positions away modulo 512. Applying the offset directly to
Days host IDs would put both endpoints in one rack.

Sort by Days source ID to match SwitchOffsetHalf order. Each of the 8,192
explicit flow blocks carries its own payload size and start time. Nine
decimal places in seconds preserve the exact nanosecond timestamp.
The total demand is 104,063,174,620 B and the latest start is 95,787,147 ns.

Transport and fabric
--------------------
The native GeDES build used DCTCP, Go-Back-N, one ACK per five packets,
a 1 ms retransmission timeout and per-packet round-robin ECMP. Its controller
admitted up to 38 packets per node per timeslot (tcp_controller.cu:639).
Days uses Reno with NewReno recovery, a per-flow segment ledger and one
hashed ECMP route per flow. Compare the offered transfers across engines.
Packet trajectories, losses and retransmission counts can differ.

The shared fabric parameters are 16 hosts per edge switch, 100 Gbit/s ports
and 1,000 ns propagation per link (main.cc:55-71). GeDES used separate
100-packet ingress and 200-packet egress queues. This fixture uses a single
1,024-packet FIFO per egress, matching the Days closed-loop Reno fixture.

In the original 200-packet Days experiment, 776 tail drops among 142,738,118
sourced packets affected seven flows. With a 1 s retransmission timeout floor
and 25–36 us measured RTTs, the affected flows advanced about 39 kB per timeout.
Only 8,185 flows finished by 150 ms and 8,189 by 4 s. See the queue-depth
comparison in days-gpu/evidence/P12/e4-authoring.md.
"""

import argparse
import hashlib
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
FLOW_TABLE = HERE / "gedes_k32_seed41_flows.csv"
OUTPUT = HERE / "gedes_native_k32.toml"

# The committed GeDES flow table, exactly as GeDES wrote it.
FLOW_TABLE_MD5 = "f9eec61c11a29a998d2c849f120eb396"

# GeDES fabric constants (main.cc:55-71, include/conf.h, topology.cc).
GEDES_IP_BASE = 0xC0A80000
GEDES_IP_GROUP_SIZE = 48
FT_K = 32
HOSTS_PER_EDGE = 16
EDGE_SWITCHES = FT_K * FT_K // 2  # 512
HOSTS = EDGE_SWITCHES * HOSTS_PER_EDGE  # 8192
SEGMENT_BYTES = 1460
PORT_RATE_BPS = 100_000_000_000
PROPAGATION_NS = 1000
SWITCH_CAPACITY_PACKETS = 1024

# The 4 s stop allows one doubled backoff after the 1,013,783,350 ns
# deadline observed with 200-packet queues. A further doubling exceeds
# the stop, so the completion checks would detect a stalled flow.
DURATION_S = "4.000000000"

# The Days scenario seed is independent of the seed used to generate the CSV.
SEED = 21032


def gedes_host_index(ip: int) -> int:
    """GeDES address -> GeDES host index, inverting topology.cc:169's assignment."""
    offset = ip - GEDES_IP_BASE
    group, ordinal = divmod(offset, GEDES_IP_GROUP_SIZE)
    if not 0 <= ordinal < HOSTS_PER_EDGE:
        raise ValueError(f"address {ip} has rack ordinal {ordinal}, outside 0..{HOSTS_PER_EDGE}")
    if not 0 <= group < EDGE_SWITCHES:
        raise ValueError(f"address {ip} has edge switch {group}, outside 0..{EDGE_SWITCHES}")
    return group * HOSTS_PER_EDGE + ordinal


def days_host_id(gedes_index: int) -> int:
    """GeDES switch-major host index -> Days ordinal-major host id."""
    switch, ordinal = divmod(gedes_index, HOSTS_PER_EDGE)
    return ordinal * EDGE_SWITCHES + switch


def exact_seconds(nanoseconds: int) -> str:
    """Nanoseconds -> the exact decimal-seconds literal Days' lowering scales by 1e9."""
    whole, fraction = divmod(nanoseconds, 1_000_000_000)
    return f"{whole}.{fraction:09d}"


def read_flow_table():
    digest = hashlib.md5(FLOW_TABLE.read_bytes()).hexdigest()
    if digest != FLOW_TABLE_MD5:
        raise SystemExit(
            f"{FLOW_TABLE.name} md5 {digest} != the GeDES-emitted {FLOW_TABLE_MD5}; refusing to "
            "generate the native workload from a modified table"
        )

    lines = FLOW_TABLE.read_text().splitlines()
    header = lines[0].split(",")
    if header[:4] != ["source_ip", "dst_ip", "flow_size", "start_timestamp"]:
        raise SystemExit(f"unexpected GeDES CSV header: {lines[0]}")

    flows = []
    for row, line in enumerate(lines[1:]):
        fields = line.split(",")
        source_ip, dst_ip, flow_size, start_ns = (int(field) for field in fields[:4])
        source = gedes_host_index(source_ip)
        target = gedes_host_index(dst_ip)
        # GeDES emits one row per source host, in host-index order; anything else means the
        # table is not the one this mapping was verified against.
        if source != row:
            raise SystemExit(f"row {row}: source host {source} breaks GeDES's emission order")
        if target != (source + HOSTS // 2) % HOSTS:
            raise SystemExit(
                f"row {row}: {source} -> {target} is not GeDES's i <-> i + N/2 pairing"
            )
        if flow_size <= 0 or flow_size % SEGMENT_BYTES != 0:
            raise SystemExit(f"row {row}: flow_size {flow_size} is not a positive segment multiple")
        if start_ns < 0:
            raise SystemExit(f"row {row}: negative start {start_ns}")
        flows.append((days_host_id(source), days_host_id(target), flow_size, start_ns))

    if len(flows) != HOSTS:
        raise SystemExit(f"expected {HOSTS} flows, got {len(flows)}")
    flows.sort()
    if [flow[0] for flow in flows] != list(range(HOSTS)):
        raise SystemExit("sources are not a permutation of the host set")
    return flows


def render(flows) -> str:
    total_bytes = sum(flow[2] for flow in flows)
    latest_start = max(flow[3] for flow in flows)
    smallest = min(flow[2] for flow in flows)
    largest = max(flow[2] for flow in flows)

    out = []
    w = out.append
    w("# Native GeDES TCP workload, k = 32. Generated file. Do not edit by hand.")
    w("#")
    w("# Regenerate with python3 configs/benchmarks/evaluation/gen_gedes_native.py")
    w("# Source: gedes_k32_seed41_flows.csv from the published GeDES k = 32 sweep")
    w(f"# (--flow_time_range=10000000, --rng_seed=41, MD5 {FLOW_TABLE_MD5}).")
    w("# Each flow keeps its endpoints, payload and start time. Days uses TCP Reno")
    w("# with NewReno recovery, per-flow ECMP and 1,024-packet FIFO queues.")
    w("# The generator documents the transport and queue differences from GeDES.")
    w("#")
    w("# All flows must finish before the 4 s stop. The historical drop-free Scalar")
    w("# run drained at 96,054,393 ns after 78,999 rounds with no retransmissions.")
    w("# Tests in tests/gedes_native_fixtures.rs check the flow table and drain.")
    w("#")
    w(f"#   flows                 {len(flows):>18,}")
    w(f"#   total payload         {total_bytes:>18,} B   ({total_bytes / SEGMENT_BYTES:,.0f} segments)")
    w(f"#   smallest / largest    {smallest:>18,} B / {largest:,} B  (1 and 20,000 segments)")
    w(f"#   latest arrival        {latest_start:>18,} ns  ({latest_start / 1e6:.6f} ms)")
    w("#   mean offered load     about 1.06% per 100 Gbit/s host over the arrival window")
    w(f"seed = {SEED}")
    w(f"duration = {DURATION_S}")
    w('threading = "single"')
    w('log_path = "logs/evaluation/gedes_native_k32"')
    w("")
    w("[topology]")
    w('category = "FatTree"')
    w("")
    w("[topology.fat_tree]")
    w(f"k = {FT_K}")
    w(f"hosts_per_edge = {HOSTS_PER_EDGE}")
    w("")
    w("[switch]")
    w(f"port_rate = {PORT_RATE_BPS}")
    w(f"capacity = {SWITCH_CAPACITY_PACKETS}")
    w("weights = [1]")
    w('discipline = "FIFO"')
    w('drop = "TailDrop"')
    w("")
    w("[link]")
    w(f"propagation_ns = {PROPAGATION_NS}")
    w("")
    w("[routing]")
    w('policy = "FatTreeEcmp"')
    w("")
    for source, target, size, start_ns in flows:
        w("[[flow]]")
        w('flow_type = "TCP"')
        w(f"graph = [[{source}, {target}]]")
        w(
            "traffic = {"
            f"initial_delay = {exact_seconds(start_ns)}, size = {size}, "
            'arr_dist = {type = "Uniform", low = 1.0, high = 1.0}, '
            'pkt_size_dist = {type = "DiscreteUniform", low = 1460, high = 1460}, '
            'tcp = {cc_algorithm = "TCPReno"}'
            "}"
        )
    return "\n".join(out) + "\n"


def main(argv) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--out-dir",
        type=pathlib.Path,
        default=HERE,
        help="directory to write gedes_native_k32.toml into (default: beside this script)",
    )
    arguments = parser.parse_args(argv)
    flows = read_flow_table()
    output = arguments.out_dir / OUTPUT.name
    output.write_text(render(flows))
    print(f"wrote {output} ({len(flows)} flows, {sum(f[2] for f in flows):,} B)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
