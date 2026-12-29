#!/usr/bin/env python3
"""Verify acceptance and fault-injection agreement between Days Lean
checkers and the TLA+/TLC specifications across all six single-log families:
TCP (Reno + CUBIC), DCQCN, AQM (step + SplitMix64 ramp), PFC, DRR, and
standalone WFQ (no PFC companion).

For every trace:
- unmodified trace: both Lean and TLC must ACCEPT;
- single-field mutations: both Lean and TLC must REJECT at the exact same first
  canonical row (same CSV source line and 4-tuple canonical EventKey);
- missing PFC control delivery: both must reject at end of trace.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

sys.path.insert(0, str(Path(__file__).resolve().parent))
import days_tlc_check  # noqa: E402


@dataclass
class MutationCase:
    family: str
    name: str
    source_csv: Path
    mutate: Callable[[list[str], list[list[str]]], None]
    expect_end_of_trace: bool = False


def load_csv(path: Path) -> tuple[list[str], list[list[str]]]:
    rows = list(csv.reader(path.read_text(encoding="utf-8").splitlines()))
    if not rows:
        raise ValueError(f"Empty CSV: {path}")
    return rows[0], rows[1:]


def write_csv(path: Path, header: list[str], data: list[list[str]]) -> None:
    lines = [",".join(header)] + [",".join(r) for r in data]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def parse_lean_line(output: str) -> int | None:
    m = re.search(r"\bline\s+(\d+)\b", output)
    if m:
        return int(m.group(1))
    m2 = re.search(r"at lines \d+ and (\d+)", output)
    if m2:
        return int(m2.group(1))
    return None


def run_lean_checker(
    family: str, checker_dir: Path, csv_path: Path
) -> tuple[str, int | None, str]:
    if family == "tcp":
        cmd = [str(checker_dir / "days_tcp_check"), str(csv_path)]
    elif family == "dcqcn":
        cmd = [str(checker_dir / "days_dcqcn_check"), str(csv_path)]
    elif family == "aqm":
        cmd = [str(checker_dir / "days_aqm_check"), str(csv_path)]
    elif family in ("pfc", "drr", "wfq"):
        cmd = [str(checker_dir / "days_mechanisms_check"), family, str(csv_path)]
    else:
        raise ValueError(f"Unknown family: {family}")

    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    if proc.returncode == 0:
        return "accept", None, combined
    return "reject", parse_lean_line(combined), combined


def find_row(
    header: list[str], data: list[list[str]], pred: Callable[[dict[str, str]], bool]
) -> int:
    for idx, row in enumerate(data):
        rec = dict(zip(header, row))
        if pred(rec):
            return idx
    raise ValueError("No matching CSV row found for mutation")


def find_second_occurrence(
    header: list[str], data: list[list[str]], key_fn: Callable[[dict[str, str]], Any]
) -> int:
    seen: set[Any] = set()
    for idx, row in enumerate(data):
        rec = dict(zip(header, row))
        k = key_fn(rec)
        if k is None:
            continue
        if k in seen:
            return idx
        seen.add(k)
    raise ValueError("No repeated key found for continuity mutation")


def find_last_occurrence(
    header: list[str], data: list[list[str]], pred: Callable[[dict[str, str]], bool]
) -> int:
    found = -1
    for idx, row in enumerate(data):
        if pred(dict(zip(header, row))):
            found = idx
    if found < 0:
        raise ValueError("No matching CSV row found")
    return found


def bump_rat_num(raw: str, delta: int = 1) -> str:
    n_str, d_str = raw.split("/")
    n = int(n_str) + delta
    d = int(d_str)
    # Keep reduced if possible so we test value mismatch rather than gcd failure
    import math

    while math.gcd(n, d) != 1:
        n += 1
    return f"{n}/{d}"


def build_default_suite(repo_root: Path, traces_dir: Path | None) -> tuple[
    list[tuple[str, str, Path]],
    list[MutationCase],
]:
    if traces_dir is not None:
        tcp_reno = traces_dir / "tcp_reno.csv"
        tcp_cubic = traces_dir / "tcp_cubic.csv"
        dcqcn_qp = traces_dir / "dcqcn_qp.csv"
        dcqcn_feedback = traces_dir / "dcqcn_feedback.csv"
        aqm_step = traces_dir / "aqm_step.csv"
        aqm_ramp = traces_dir / "aqm_ramp.csv"
        pfc_csv = traces_dir / "pfc.csv"
        drr_csv = traces_dir / "drr.csv"
        wfq_csv = traces_dir / "wfq.csv"
    else:
        fdir = repo_root / "lean/fixtures/days"
        tcp_reno = fdir / "tcp/reno-compiled-tcp-events.csv"
        tcp_cubic = fdir / "tcp/cubic-compiled-tcp-events.csv"
        protocols = fdir / "protocols"
        dcqcn_qp = protocols / "dcqcn_qp_timeout_accept.csv"
        dcqcn_feedback = protocols / "dcqcn_coincident_prefix_accept.csv"
        aqm_step = protocols / "aqm_roce_acks_compiled_executor_accept.csv"
        aqm_ramp = protocols / "aqm_ramp_executor_accept.csv"
        pfc_csv = protocols / "pfc_compiled_executor_accept.csv"
        drr_csv = protocols / "drr_compiled_executor_accept.csv"
        wfq_csv = protocols / "wfq_compiled_executor_accept.csv"

    accepts: list[tuple[str, str, Path]] = [
        ("tcp", "tcp_reno_fresh", tcp_reno),
        ("tcp", "tcp_cubic_fresh", tcp_cubic),
        ("dcqcn", "dcqcn_feedback_fresh", dcqcn_feedback),
        ("dcqcn", "dcqcn_qp_fresh", dcqcn_qp),
        ("aqm", "aqm_step_fresh", aqm_step),
        ("aqm", "aqm_ramp_fresh", aqm_ramp),
        ("pfc", "pfc_switch_fresh", pfc_csv),
        ("drr", "drr_sched_fresh", drr_csv),
        ("wfq", "wfq_sched_fresh", wfq_csv),
    ]

    mutations: list[MutationCase] = []

    # --- TCP mutations ---
    def mut_reno_cwnd(h: list[str], d: list[list[str]]) -> None:
        ci = h.index("after_cwnd_bytes")
        d[0][ci] = str(int(d[0][ci]) + 1)

    def mut_reno_recovery_high(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(
            h, d, lambda r: r["kind"] == "duplicate_ack" and r["before_dupacks"] == "2"
        )
        ci = h.index("recovery_high_input")
        d[ri][ci] = str(int(d[ri][ci]) + 512)

    def mut_reno_mss_zero(h: list[str], d: list[list[str]]) -> None:
        d[0][h.index("mss_bytes")] = "0"

    def mut_cubic_k_plus1(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: int(r["after_k_ns"]) > 0)
        ci = h.index("after_k_ns")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_cubic_cwnd_scaled_plus1(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: int(r["after_k_ns"]) > 0)
        ci = h.index("after_cwnd_scaled")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_cubic_w_max(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(
            h, d, lambda r: r["kind"] == "duplicate_ack" and r["before_dupacks"] == "2"
        )
        d[ri][h.index("after_w_max_scaled")] = "1"

    def mut_cubic_srtt_plus1(h: list[str], d: list[list[str]]) -> None:
        ci = h.index("after_srtt_ns")
        d[1][ci] = str(int(d[1][ci]) + 1)

    def mut_tcp_time_overflow(h: list[str], d: list[list[str]]) -> None:
        d[0][h.index("time_ns")] = str(1 << 64)

    mutations.extend(
        [
            MutationCase("tcp", "reno_cwnd_plus1", tcp_reno, mut_reno_cwnd),
            MutationCase("tcp", "reno_recovery_high_mismatch", tcp_reno, mut_reno_recovery_high),
            MutationCase("tcp", "reno_mss_zero", tcp_reno, mut_reno_mss_zero),
            MutationCase("tcp", "cubic_k_ns_plus1", tcp_cubic, mut_cubic_k_plus1),
            MutationCase("tcp", "cubic_cwnd_scaled_plus1", tcp_cubic, mut_cubic_cwnd_scaled_plus1),
            MutationCase("tcp", "cubic_w_max_bad", tcp_cubic, mut_cubic_w_max),
            MutationCase("tcp", "cubic_srtt_plus1", tcp_cubic, mut_cubic_srtt_plus1),
            MutationCase("tcp", "tcp_time_u64_overflow", tcp_reno, mut_tcp_time_overflow),
        ]
    )

    # --- DCQCN mutations ---
    def mut_dcqcn_alpha_q63_plus1(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: int(r["alpha_ticks"]) > 0 and int(r["after_alpha_q63"]) < 2**63)
        ci = h.index("after_alpha_q63")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_dcqcn_decrease_grid_minus1ns(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: r["kind"] == "feedback" and r["before_armed"] == "0")
        ci = h.index("after_next_decrease_ns")
        d[ri][ci] = str(int(d[ri][ci]) - 1)

    def mut_dcqcn_rate_plus1bps(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: int(r["decrease_cuts"]) > 0
                      and int(r["after_current_rate_bps"]) < int(r["maximum_rate_bps"]))
        ci = h.index("after_current_rate_bps")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_dcqcn_counts_plus1(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: int(r["alpha_ticks"]) > 0)
        ci = h.index("alpha_ticks")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_dcqcn_bound_plus1(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: r["kind"] == "advance" and r["event_phase"] == "2")
        ci = h.index("bound_ns")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_dcqcn_config_splice(h: list[str], d: list[list[str]]) -> None:
        ri = find_second_occurrence(h, d, lambda r: r["flow_id"])
        ci = h.index("alpha_interval_ns")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_dcqcn_state_splice(h: list[str], d: list[list[str]]) -> None:
        ri = find_second_occurrence(h, d, lambda r: r["flow_id"])
        ci = h.index("before_alpha_q63")
        d[ri][ci] = str(int(d[ri][ci]) - 1)

    def mut_dcqcn_u64_overflow(h: list[str], d: list[list[str]]) -> None:
        d[0][h.index("event_origin_node")] = str(1 << 64)

    mutations.extend(
        [
            MutationCase("dcqcn", "alpha_q63_plus1", dcqcn_qp, mut_dcqcn_alpha_q63_plus1),
            MutationCase(
                "dcqcn", "decrease_grid_minus1ns", dcqcn_qp, mut_dcqcn_decrease_grid_minus1ns
            ),
            MutationCase("dcqcn", "rate_plus1bps", dcqcn_qp, mut_dcqcn_rate_plus1bps),
            MutationCase("dcqcn", "counts_plus1", dcqcn_qp, mut_dcqcn_counts_plus1),
            MutationCase("dcqcn", "frame_bound_plus1", dcqcn_qp, mut_dcqcn_bound_plus1),
            MutationCase("dcqcn", "config_splice", dcqcn_feedback, mut_dcqcn_config_splice),
            MutationCase("dcqcn", "state_splice", dcqcn_qp, mut_dcqcn_state_splice),
            MutationCase("dcqcn", "feedback_origin_u64_overflow", dcqcn_feedback, mut_dcqcn_u64_overflow),
        ]
    )

    # --- AQM mutations ---
    def mut_aqm_below_step(h: list[str], d: list[list[str]]) -> None:
        # Move just below the step, keeping the logged mark and CE bit consistent.
        ri = find_row(h, d, lambda r: r["action"] == "mark"
                      and int(r["packet_size_bytes"]) < int(r["kmin_bytes"]))
        r = dict(zip(h, d[ri]))
        d[ri][h.index("queued_bytes_before")] = str(int(r["kmin_bytes"]) - int(r["packet_size_bytes"]) - 1)

    def mut_aqm_ecn_after_flip(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: r["action"] == "enqueue" and r["ecn_before"] == "0")
        d[ri][h.index("ecn_after")] = "1"

    def mut_aqm_ramp_draw_flip(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(
            h,
            d,
            lambda r: r["action"] == "mark"
            and int(r["packet_size_bytes"]) <= int(r["kmin_bytes"]) + 1
            and int(r["kmin_bytes"]) + 1
            < int(r["queued_bytes_before"]) + int(r["packet_size_bytes"])
            < int(r["kmax_bytes"]),
        )
        # The same SplitMix draw passes at the first byte inside the ramp.
        r = dict(zip(h, d[ri]))
        d[ri][h.index("queued_bytes_before")] = str(int(r["kmin_bytes"]) + 1 - int(r["packet_size_bytes"]))

    def mut_aqm_seed_splice(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(
            h,
            d,
            lambda r: int(r["queued_bytes_before"]) + int(r["packet_size_bytes"])
            < int(r["kmin_bytes"]),
        )
        # Mutate the second row if row 0 was found, so row 0 sets the run seed.
        target = max(ri, 1)
        ci = h.index("seed")
        d[target][ci] = str(int(d[target][ci]) + 1)

    def mut_aqm_config_splice(h: list[str], d: list[list[str]]) -> None:
        ri = find_second_occurrence(h, d, lambda r: (r["node_id"], r["queue_id"]))
        ci = h.index("kmin_bytes")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    mutations.extend(
        [
            MutationCase("aqm", "mark_below_step", aqm_step, mut_aqm_below_step),
            MutationCase("aqm", "step_ecn_after_flip", aqm_step, mut_aqm_ecn_after_flip),
            MutationCase("aqm", "ramp_splitmix_draw_flip", aqm_ramp, mut_aqm_ramp_draw_flip),
            MutationCase("aqm", "ramp_seed_splice", aqm_ramp, mut_aqm_seed_splice),
            MutationCase("aqm", "ramp_config_splice", aqm_ramp, mut_aqm_config_splice),
        ]
    )

    # --- PFC mutations ---
    def mut_pfc_amount_plus1(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: r["kind"] == "threshold")
        ci = h.index("amount_bytes")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_pfc_xon_eq_xoff(h: list[str], d: list[list[str]]) -> None:
        # Mutate the last threshold row so Lean's continuity pass does not mask
        # the xon < xoff check on an earlier row (see PfcLog.checkRows pass order).
        ri = find_last_occurrence(h, d, lambda r: r["kind"] == "threshold")
        d[ri][h.index("xon_bytes")] = d[ri][h.index("xoff_bytes")]

    def mut_pfc_config_splice(h: list[str], d: list[list[str]]) -> None:
        ri = find_second_occurrence(
            h,
            d,
            lambda r: (
                r["kind"],
                r["node_id"],
                r["queue_id"],
                r["controlled_link"],
                r["priority"],
            )
            if r["kind"] == "threshold"
            else None,
        )
        ci = h.index("xon_bytes")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_pfc_control_action_flip(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: r["kind"] == "control")
        ci = h.index("control_action")
        d[ri][ci] = "resume" if d[ri][ci] == "pause" else "pause"

    def mut_pfc_before_occ_splice(h: list[str], d: list[list[str]]) -> None:
        ri = find_second_occurrence(
            h,
            d,
            lambda r: (
                r["kind"],
                r["node_id"],
                r["queue_id"],
                r["controlled_link"],
                r["priority"],
            )
            if r["kind"] == "threshold"
            else None,
        )
        ci = h.index("before_occupancy_bytes")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_pfc_drop_last_control(h: list[str], d: list[list[str]]) -> None:
        ri = find_last_occurrence(h, d, lambda r: r["kind"] == "control")
        del d[ri]

    mutations.extend(
        [
            MutationCase("pfc", "amount_plus1", pfc_csv, mut_pfc_amount_plus1),
            MutationCase("pfc", "xon_eq_xoff_last", pfc_csv, mut_pfc_xon_eq_xoff),
            MutationCase("pfc", "config_splice", pfc_csv, mut_pfc_config_splice),
            MutationCase("pfc", "control_action_flip", pfc_csv, mut_pfc_control_action_flip),
            MutationCase("pfc", "before_occ_splice", pfc_csv, mut_pfc_before_occ_splice),
            MutationCase(
                "pfc",
                "missing_control_delivery_eot",
                pfc_csv,
                mut_pfc_drop_last_control,
                expect_end_of_trace=True,
            ),
        ]
    )

    # --- DRR mutations ---
    def mut_drr_selected_payload(h: list[str], d: list[list[str]]) -> None:
        ci = h.index("selected_payload")
        d[0][ci] = str(int(d[0][ci]) + 9999)

    def mut_drr_scan_steps(h: list[str], d: list[list[str]]) -> None:
        ci = h.index("scan_steps")
        d[0][ci] = str(int(d[0][ci]) + 1)

    def mut_drr_quanta_splice(h: list[str], d: list[list[str]]) -> None:
        ri = find_second_occurrence(h, d, lambda r: (r["node_id"], r["queue_id"]))
        ci = h.index("quanta_bytes")
        parts = d[ri][ci].split(";")
        parts[0] = str(int(parts[0]) + 1)
        d[ri][ci] = ";".join(parts)

    def mut_drr_before_deficit_splice(h: list[str], d: list[list[str]]) -> None:
        ri = find_second_occurrence(h, d, lambda r: (r["node_id"], r["queue_id"]))
        ci = h.index("before_deficits_bytes")
        parts = d[ri][ci].split(";")
        parts[0] = str(int(parts[0]) + 1)
        d[ri][ci] = ";".join(parts)

    def mut_drr_last_after_class(h: list[str], d: list[list[str]]) -> None:
        ri = len(d) - 1
        ci = h.index("after_current_class")
        cc = int(d[ri][h.index("class_count")])
        d[ri][ci] = str((int(d[ri][ci]) + 1) % cc)

    mutations.extend(
        [
            MutationCase("drr", "selected_payload_bad", drr_csv, mut_drr_selected_payload),
            MutationCase("drr", "scan_steps_plus1", drr_csv, mut_drr_scan_steps),
            MutationCase("drr", "quanta_splice", drr_csv, mut_drr_quanta_splice),
            MutationCase("drr", "before_deficit_splice", drr_csv, mut_drr_before_deficit_splice),
            MutationCase("drr", "last_after_class_bad", drr_csv, mut_drr_last_after_class),
        ]
    )

    # --- WFQ mutations ---
    def mut_wfq_finish_tag(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: r["kind"] == "enqueue")
        ci = h.index("finish_tag")
        d[ri][ci] = bump_rat_num(d[ri][ci], 1)

    def mut_wfq_unreduced_rat(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: r["before_virtual_time"] == "0/1")
        d[ri][h.index("before_virtual_time")] = "0/2"

    def mut_wfq_after_vt(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: r["kind"] == "complete")
        ci = h.index("after_virtual_time")
        d[ri][ci] = bump_rat_num(d[ri][ci], 1)

    def mut_wfq_complete_deadline(h: list[str], d: list[list[str]]) -> None:
        ri = find_row(h, d, lambda r: r["kind"] == "complete")
        ci = h.index("time_ns")
        d[ri][ci] = str(int(d[ri][ci]) + 1)

    def mut_wfq_weight_splice(h: list[str], d: list[list[str]]) -> None:
        ri = find_second_occurrence(h, d, lambda r: (r["node_id"], r["queue_id"]))
        ci = h.index("weights")
        parts = d[ri][ci].split(";")
        parts[0] = str(int(parts[0]) + 1)
        d[ri][ci] = ";".join(parts)

    mutations.extend(
        [
            MutationCase("wfq", "finish_tag_rat_plus1", wfq_csv, mut_wfq_finish_tag),
            MutationCase("wfq", "unreduced_rational", wfq_csv, mut_wfq_unreduced_rat),
            MutationCase("wfq", "after_virtual_time_plus1", wfq_csv, mut_wfq_after_vt),
            MutationCase("wfq", "complete_deadline_plus1ns", wfq_csv, mut_wfq_complete_deadline),
            MutationCase("wfq", "weight_splice", wfq_csv, mut_wfq_weight_splice),
        ]
    )

    return accepts, mutations


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify LeanGuard vs TLA+/TLC agreement on Days single-log traces."
    )
    parser.add_argument(
        "--families",
        nargs="+",
        default=["tcp", "dcqcn", "aqm", "pfc", "drr", "wfq"],
        choices=["tcp", "dcqcn", "aqm", "pfc", "drr", "wfq"],
        help="Protocol families to verify.",
    )
    parser.add_argument(
        "--checker-dir",
        type=Path,
        default=None,
        help="Directory containing compiled days_*_check binaries.",
    )
    parser.add_argument("--spec-dir", type=Path, default=None, help="Directory with tla/*.tla.")
    parser.add_argument("--days-root", type=Path, help="Days checkout with current fixtures and checkers.")
    parser.add_argument("--jvm-heap", default=None, help="Optional heap cap for each TLC invocation.")
    parser.add_argument("--tlc-jar", type=Path, default=None, help="Path to tla2tools.jar.")
    parser.add_argument("--java", type=Path, default=None, help="Path to java binary.")
    parser.add_argument(
        "--traces-dir",
        type=Path,
        default=None,
        help="Optional directory of fresh traces (defaults to lean/fixtures/days).",
    )
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON report path.")
    args = parser.parse_args(argv)

    repo_root = Path(__file__).resolve().parent.parent
    days_root = args.days_root or repo_root
    checker_dir = args.checker_dir or (days_root / "lean/.lake/build/bin")
    spec_dir = args.spec_dir or (repo_root / "tla")
    selected = set(args.families)

    accepts, mutations = build_default_suite(days_root, args.traces_dir)
    results: list[dict[str, Any]] = []

    def save_summary() -> dict[str, Any]:
        summary = {
            "total": len(results),
            "passed": sum(r["agreed"] for r in results),
            "failed": sum(not r["agreed"] for r in results),
            "results": results,
        }
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        return summary

    def record(
        family: str,
        case_name: str,
        kind: str,
        csv_path: Path,
        expect_status: str,
        expect_eot: bool = False,
    ) -> None:
        lean_status, lean_line, lean_out = run_lean_checker(family, checker_dir, csv_path)
        tlc_res = days_tlc_check.run_tlc_check(
            csv_path=csv_path,
            family=family,
            spec_dir=spec_dir,
            tlc_jar=args.tlc_jar,
            java_bin=args.java,
            jvm_heap=args.jvm_heap,
            measure=False,
        )
        tlc_status = tlc_res["status"]
        tlc_ff = tlc_res.get("first_failure") or {}
        tlc_line = tlc_ff.get("src_line")
        tlc_eot = bool(tlc_ff.get("end_of_trace", False))

        if expect_status == "accept":
            agreed = lean_status == "accept" and tlc_status == "accept"
        else:
            if expect_eot:
                agreed = (
                    lean_status == "reject"
                    and tlc_status == "reject"
                    and lean_line is None
                    and "missing PFC control delivery" in lean_out
                    and tlc_eot
                )
            else:
                agreed = (
                    lean_status == "reject"
                    and tlc_status == "reject"
                    and lean_line is not None
                    and lean_line == tlc_line
                )
                if agreed:
                    header, rows = load_csv(csv_path)
                    row = dict(zip(header, rows[lean_line - 2]))
                    agreed = all(
                        int(row[field]) == tlc_ff.get(field)
                        for field in ("time_ns", "event_phase", "event_origin_node", "event_origin_sequence")
                    )

        entry = {
            "family": family,
            "case": case_name,
            "kind": kind,
            "source_csv": str(csv_path),
            "agreed": agreed,
            "lean_status": lean_status,
            "lean_line": lean_line,
            "lean_output": lean_out if not agreed else "",
            "tlc_status": tlc_status,
            "tlc_line": tlc_line,
            "tlc_canonical_index": tlc_ff.get("canonical_index"),
            "tlc_event_key": (
                {
                    "time_ns": tlc_ff.get("time_ns"),
                    "event_phase": tlc_ff.get("event_phase"),
                    "event_origin_node": tlc_ff.get("event_origin_node"),
                    "event_origin_sequence": tlc_ff.get("event_origin_sequence"),
                }
                if tlc_ff and not tlc_eot
                else None
            ),
            "tlc_end_of_trace": tlc_eot,
            "trace_len": tlc_res.get("trace_len"),
        }
        results.append(entry)
        tag = "PASS" if agreed else "FAIL"
        loc = (
            "EOT"
            if tlc_eot
            else f"line={tlc_line}(idx={tlc_ff.get('canonical_index')})"
            if tlc_status == "reject"
            else "-"
        )
        print(
            f"[{tag}] {family:5s} {case_name:30s} lean={lean_status}(line={lean_line}) "
            f"tlc={tlc_status}({loc})"
        )
        if not agreed:
            save_summary()
            print(f"       LEAN: {lean_out}")
            print(f"       TLC : {json.dumps(tlc_res)}")
            raise SystemExit("Stopping at the first disagreement.")

    for family, name, path in accepts:
        if family not in selected:
            continue
        record(family, name, "accept", path, "accept")

    with tempfile.TemporaryDirectory(prefix="days_tlc_mut_") as td:
        td_path = Path(td)
        for m in mutations:
            if m.family not in selected:
                continue
            header, data = load_csv(m.source_csv)
            original = [row.copy() for row in data]
            m.mutate(header, data)
            if m.expect_end_of_trace:
                if len(data) != len(original) - 1:
                    raise ValueError(f"{m.name}: expected one missing row")
            elif sum(a != b for row, new in zip(original, data, strict=True)
                     for a, b in zip(row, new, strict=True)) != 1:
                raise ValueError(f"{m.name}: expected one changed field")
            mut_path = td_path / f"{m.family}_{m.name}.csv"
            write_csv(mut_path, header, data)
            record(
                m.family,
                m.name,
                "mutation",
                mut_path,
                "reject",
                expect_eot=m.expect_end_of_trace,
            )

    summary = save_summary()
    print(f"\nAgreement summary: {summary['passed']}/{summary['total']} passed, {summary['failed']} failed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
