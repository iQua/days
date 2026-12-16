#!/usr/bin/env python3
"""Generate wide TCP Reno and CUBIC fixtures on a k = 32 fat tree.

Run from the repository root with
    python3 configs/benchmarks/evaluation/gen_tcp_wide.py
    python3 configs/benchmarks/evaluation/gen_tcp_wide.py --controller cubic

Keep the single `[[flow_set]]`. FatTreeEcmp hashes semantic flow identity.
Expanding the same pairs into explicit flows rerouted 8,158 of 8,192 flows
in the original comparison.

The drop counts and excess data attempts in the headers are historical.
The 200-packet Reno protocol reference is
`tcp_reno_wide_k32_q200_protocol_golden.csv`. It records per-flow endpoints,
timing, traffic, drops, retransmissions and final TCP state, then aggregates
the work counters. With NewReno recovery, flow 3909 was measured finishing
at 3,000,353,231 ns, beyond the 3 s stop used by these repository fixtures.
The ignored full-observation check `tcp_reno_q200_protocol_golden_vectors_match`
therefore cannot reproduce that reference. Keep `DAYS_UPDATE_TCP_PROTOCOL_GOLDEN` unset.
"""

import argparse
import pathlib
import sys


HERE = pathlib.Path(__file__).resolve().parent

FT_K = 32
HOSTS_PER_EDGE = 16
EDGE_SWITCHES = FT_K * FT_K // 2
HOSTS = EDGE_SWITCHES * HOSTS_PER_EDGE
PORT_RATE_BPS = 100_000_000_000
PROPAGATION_NS = 1_000
FLOW_BYTES = 1_048_576
MSS_BYTES = 1_460
SEED = 51_001
DURATION_S = "3.000000000"

VARIANTS = (
    ("tcp_reno_wide_k32_q200.toml", 200, "PRIMARY", 549, 9_551),
    ("tcp_reno_wide_k32_q256.toml", 256, "BACKUP", 157, 8_508),
)
CUBIC_VARIANT = ("tcp_cubic_wide_k32_q200.toml", 200, "CUBIC SENSITIVITY", 1_140, 27_537)


def render(
    name: str,
    queue_packets: int,
    role: str,
    drops: int,
    data_attempt_excess: int,
    controller: str = "reno",
) -> str:
    total_bytes = HOSTS * FLOW_BYTES
    out: list[str] = []
    write = out.append
    write(f"# Wide TCP ({role}), k = 32, queue depth {queue_packets}. Generated file. Do not edit by hand.")
    write("#")
    regenerate = "python3 configs/benchmarks/evaluation/gen_tcp_wide.py"
    if controller == "cubic":
        regenerate += " --controller cubic"
    write(f"# Regenerate with {regenerate}")
    write("# Keep a single `[[flow_set]]`. Expanding it changes flow identity and ECMP routes.")
    if controller == "cubic":
        write("# The controller also affects the route hash, even with identical endpoints.")
    write("#")
    write("#   topology              FatTree k=32, hosts_per_edge=16 (8,192 hosts)")
    write("#   fabric                100 Gbit/s, 1,000 ns propagation, FatTreeEcmp")
    write(f"#   queue                 FIFO TailDrop, {queue_packets} packets ({role})")
    transport = "fixed-point CUBIC" if controller == "cubic" else "Reno with NewReno recovery"
    write(f"#   transport             {transport}, MSS 1,460 B, immediate 40 B ACK")
    write("#   traffic               one fixed 1 MiB flow per host, SwitchOffsetHalf")
    write("#   starts / seed         all 0 ns / 51001")
    write("#   simulation stop       3 s")
    write(f"#   total demand          {total_bytes:,} B")
    write(
        f"#   historical Scalar run {drops:,} drops / "
        f"{data_attempt_excess:,} inferred excess data attempts"
    )
    if controller == "reno" and queue_packets == 200:
        write("# In a NewReno run, flow 3909 finished 353,231 ns past this stop.")
        write("# The protocol CSV preserves the earlier recovery behavior.")
    write(f"seed = {SEED}")
    write(f"duration = {DURATION_S}")
    write('threading = "single"')
    write(f'log_path = "logs/evaluation/{pathlib.Path(name).stem}"')
    write("")
    write("[topology]")
    write('category = "FatTree"')
    write("")
    write("[topology.fat_tree]")
    write(f"k = {FT_K}")
    write(f"hosts_per_edge = {HOSTS_PER_EDGE}")
    write("")
    write("[switch]")
    write(f"port_rate = {PORT_RATE_BPS}")
    write(f"capacity = {queue_packets}")
    write("weights = [1]")
    write('discipline = "FIFO"')
    write('drop = "TailDrop"')
    write("")
    write("[link]")
    write(f"propagation_ns = {PROPAGATION_NS}")
    write("")
    write("[routing]")
    write('policy = "FatTreeEcmp"')
    write("")

    write("[[flow_set]]")
    write('flow_type = "TCP"')
    write(f"flow_count = {HOSTS}")
    write('pairing = "SwitchOffsetHalf"')
    write("")
    write("[flow_set.traffic]")
    write("initial_delay = 0.000000000")
    write(f"size = {FLOW_BYTES}")
    write('arr_dist = {type = "Uniform", low = 1.0, high = 1.0}')
    write(
        f'pkt_size_dist = {{type = "DiscreteUniform", low = {MSS_BYTES}, high = {MSS_BYTES}}}'
    )
    write("")
    write("[flow_set.traffic.tcp]")
    if controller == "cubic":
        write('cc_algorithm = "CUBIC"')
        write("")
        write("[flow_set.traffic.tcp.cubic]")
        write("beta = 0.7")
        write("c = 0.4")
        write("fast_convergence = true")
    else:
        write('cc_algorithm = "TCPReno"')
    return "\n".join(out) + "\n"


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--out-dir",
        type=pathlib.Path,
        default=HERE,
        help="directory for generated TOML files (default: beside this script)",
    )
    parser.add_argument(
        "--controller",
        choices=("reno", "cubic"),
        default="reno",
        help="controller row to generate (default: reno primary and backup)",
    )
    arguments = parser.parse_args(argv)
    arguments.out_dir.mkdir(parents=True, exist_ok=True)

    variants = (CUBIC_VARIANT,) if arguments.controller == "cubic" else VARIANTS
    for name, queue_packets, role, drops, data_attempt_excess in variants:
        output = arguments.out_dir / name
        output.write_text(
            render(
                name,
                queue_packets,
                role,
                drops,
                data_attempt_excess,
                arguments.controller,
            )
        )
        print(f"wrote {output} (one flow set, {HOSTS:,} flows, {HOSTS * FLOW_BYTES:,} B)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
