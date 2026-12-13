#!/usr/bin/env python3
"""Export Days single-log CSV certificates to lossless NDJSON and TLC TraceData.tla.

Every integer field that can exceed TLC's 32-bit signed integer domain (or
participates in 64-bit, Q63, 95-bit CUBIC, SplitMix64, or rational arithmetic)
is decomposed losslessly into a canonical little-endian base-2^14 (16384) limb
sequence `BigNat` consumed by `tla/DaysArith.tla`. Nothing is silently rescaled.
"""

from __future__ import annotations

import argparse
import csv
import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

BIG_BASE = 1 << 14  # 16384
I32_MAX = (1 << 31) - 1

FAMILY_HEADERS: dict[str, list[str]] = {
    "tcp": [
        "time_ns",
        "event_phase",
        "event_origin_node",
        "event_origin_sequence",
        "kind",
        "node_id",
        "flow_id",
        "algorithm",
        "mss_bytes",
        "acked_bytes",
        "rtt_ns",
        "flight_bytes",
        "acknowledgment",
        "recovery_high_input",
        "before_phase",
        "before_cwnd_bytes",
        "before_ssthresh_bytes",
        "before_dupacks",
        "before_recovery_high",
        "before_ca_credit",
        "before_cwnd_scaled",
        "before_ssthresh_scaled",
        "before_w_max_scaled",
        "before_w_last_max_scaled",
        "before_epoch_ns",
        "before_srtt_ns",
        "before_k_ns",
        "after_phase",
        "after_cwnd_bytes",
        "after_ssthresh_bytes",
        "after_dupacks",
        "after_recovery_high",
        "after_ca_credit",
        "after_cwnd_scaled",
        "after_ssthresh_scaled",
        "after_w_max_scaled",
        "after_w_last_max_scaled",
        "after_epoch_ns",
        "after_srtt_ns",
        "after_k_ns",
    ],
    "dcqcn": [
        "time_ns",
        "event_phase",
        "event_origin_node",
        "event_origin_sequence",
        "node_id",
        "flow_id",
        "kind",
        "bound_ns",
        "frozen",
        "alpha_ticks",
        "increase_fires",
        "decrease_cuts",
        "initial_rate_bps",
        "minimum_rate_bps",
        "maximum_rate_bps",
        "additive_rate_bps",
        "hyper_rate_bps",
        "g_q63",
        "alpha_interval_ns",
        "decrease_interval_ns",
        "increase_interval_ns",
        "fast_recovery_steps",
        "clamp_target_rate",
        "before_alpha_q63",
        "before_current_rate_bps",
        "before_target_rate_bps",
        "before_next_alpha_ns",
        "before_next_decrease_ns",
        "before_next_increase_ns",
        "before_stage",
        "before_armed",
        "before_alpha_pending",
        "before_decrease_pending",
        "before_increase_armed",
        "after_alpha_q63",
        "after_current_rate_bps",
        "after_target_rate_bps",
        "after_next_alpha_ns",
        "after_next_decrease_ns",
        "after_next_increase_ns",
        "after_stage",
        "after_armed",
        "after_alpha_pending",
        "after_decrease_pending",
        "after_increase_armed",
    ],
    "aqm": [
        "time_ns",
        "event_phase",
        "event_origin_node",
        "event_origin_sequence",
        "node_id",
        "queue_id",
        "payload_id",
        "packet_kind",
        "queued_bytes_before",
        "packet_size_bytes",
        "ecn_before",
        "ecn_after",
        "seed",
        "capacity_bytes",
        "kmin_bytes",
        "kmax_bytes",
        "pmax_numerator",
        "pmax_denominator",
        "action",
    ],
    "pfc": [
        "time_ns",
        "event_phase",
        "event_origin_node",
        "event_origin_sequence",
        "node_id",
        "queue_id",
        "kind",
        "controlled_link",
        "controller",
        "priority",
        "xon_bytes",
        "xoff_bytes",
        "buffer_capacity_bytes",
        "amount_bytes",
        "occupancy_action",
        "before_occupancy_bytes",
        "before_asserted",
        "after_occupancy_bytes",
        "after_asserted",
        "control_action",
        "before_controllers",
        "after_controllers",
    ],
    "drr": [
        "time_ns",
        "event_phase",
        "event_origin_node",
        "event_origin_sequence",
        "node_id",
        "queue_id",
        "class_count",
        "quanta_bytes",
        "before_deficits_bytes",
        "before_current_class",
        "scan_steps",
        "eligible_packets",
        "selected_payload",
        "after_deficits_bytes",
        "after_current_class",
    ],
    "wfq": [
        "time_ns",
        "event_phase",
        "event_origin_node",
        "event_origin_sequence",
        "kind",
        "node_id",
        "queue_id",
        "rate_bps",
        "weights",
        "pfc_monitor",
        "payload",
        "flow_id",
        "size_bytes",
        "pfc_priority",
        "virtual_start",
        "finish_tag",
        "before_virtual_time",
        "before_last_updated_ns",
        "before_finish_tags",
        "before_active_packets",
        "queued_packets",
        "paused_priorities",
        "after_virtual_time",
        "after_last_updated_ns",
        "after_finish_tags",
        "after_active_packets",
    ],
}

FAMILY_SPEC_MODULE: dict[str, str] = {
    "tcp": "TcpTrace",
    "dcqcn": "DcqcnTrace",
    "aqm": "AqmTrace",
    "pfc": "PfcTrace",
    "drr": "DrrTrace",
    "wfq": "WfqTrace",
}


class ExportError(Exception):
    """Structured export error preserving the failing CSV line when available."""

    def __init__(self, message: str, src_line: int | None = None) -> None:
        super().__init__(message)
        self.src_line = src_line


def big_limbs(n: int) -> list[int]:
    """Canonical little-endian base-2^14 limbs (0 -> [])."""
    if n < 0:
        raise ValueError(f"BigNat cannot represent negative value {n}")
    out: list[int] = []
    while n > 0:
        out.append(n & (BIG_BASE - 1))
        n >>= 14
    return out


def tla_big(n: int) -> str:
    limbs = big_limbs(n)
    return "<<" + ", ".join(str(d) for d in limbs) + ">>"


def tla_str(s: str) -> str:
    escaped = (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    return f'"{escaped}"'


def tla_bool(v: bool) -> str:
    return "TRUE" if v else "FALSE"


def tla_rat(n: int, d: int) -> str:
    return f"[n |-> {tla_big(n)}, d |-> {tla_big(d)}]"


def parse_nat(raw: str, field: str, line_no: int) -> int:
    s = raw.strip()
    if not s or not s.isdigit():
        raise ExportError(f"line {line_no}: invalid natural number for {field}: '{raw}'", line_no)
    return int(s)


def parse_small_nat(raw: str, field: str, line_no: int) -> int:
    val = parse_nat(raw, field, line_no)
    if val > I32_MAX:
        raise ExportError(
            f"line {line_no}: field {field}={val} exceeds TLC 32-bit signed integer limit",
            line_no,
        )
    return val


def parse_bit(raw: str, field: str, line_no: int) -> bool:
    s = raw.strip()
    if s == "0":
        return False
    if s == "1":
        return True
    raise ExportError(f"line {line_no}: invalid bit for {field}: '{raw}'", line_no)


def parse_nat_list(raw: str, field: str, line_no: int) -> list[int]:
    s = raw.strip()
    if not s:
        return []
    return [parse_nat(part, field, line_no) for part in s.split(";")]


def parse_small_nat_list(raw: str, field: str, line_no: int) -> list[int]:
    s = raw.strip()
    if not s:
        return []
    return [parse_small_nat(part, field, line_no) for part in s.split(";")]


def parse_rat(raw: str, field: str, line_no: int) -> tuple[int, int]:
    s = raw.strip()
    parts = s.split("/")
    if len(parts) != 2:
        raise ExportError(f"line {line_no}: invalid rational for {field}: '{raw}'", line_no)
    return (parse_nat(parts[0], field, line_no), parse_nat(parts[1], field, line_no))


def parse_rat_list(raw: str, field: str, line_no: int) -> list[tuple[int, int]]:
    s = raw.strip()
    if not s:
        return []
    return [parse_rat(part, field, line_no) for part in s.split(";")]


def parse_drr_packets(raw: str, field: str, line_no: int) -> list[tuple[int, int, int]]:
    s = raw.strip()
    if not s:
        return []
    out: list[tuple[int, int, int]] = []
    for item in s.split(";"):
        parts = item.split(":")
        if len(parts) != 3:
            raise ExportError(
                f"line {line_no}: invalid scheduler packet in {field}: '{item}'", line_no
            )
        out.append(
            (
                parse_nat(parts[0], f"{field}.id", line_no),
                parse_nat(parts[1], f"{field}.flow", line_no),
                parse_nat(parts[2], f"{field}.size_bytes", line_no),
            )
        )
    return out


def parse_wfq_packets(
    raw: str, field: str, line_no: int
) -> list[tuple[int, int, int, int, tuple[int, int]]]:
    s = raw.strip()
    if not s:
        return []
    out: list[tuple[int, int, int, int, tuple[int, int]]] = []
    for item in s.split(";"):
        parts = item.split(":")
        if len(parts) != 5:
            raise ExportError(
                f"line {line_no}: invalid WFQ queued packet in {field}: '{item}'", line_no
            )
        out.append(
            (
                parse_nat(parts[0], f"{field}.payload", line_no),
                parse_nat(parts[1], f"{field}.flow", line_no),
                parse_nat(parts[2], f"{field}.size_bytes", line_no),
                parse_small_nat(parts[3], f"{field}.pfc_priority", line_no),
                parse_rat(parts[4], f"{field}.finish", line_no),
            )
        )
    return out


def detect_family(headers: list[str]) -> str:
    hset = set(headers)
    for family, expected in FAMILY_HEADERS.items():
        if set(expected).issubset(hset):
            return family
    raise ExportError(f"Could not detect Days family from CSV headers: {headers}")


def read_csv_rows(csv_path: Path, expected_headers: list[str]) -> list[tuple[int, dict[str, str]]]:
    text = csv_path.read_text(encoding="utf-8")
    lines = text.splitlines()
    if not lines:
        raise ExportError(f"line 1: empty CSV file: {csv_path}", 1)
    reader = csv.reader(lines)
    header = [h.strip() for h in next(reader)]
    missing = [col for col in expected_headers if col not in header]
    if missing:
        raise ExportError(f"line 1: CSV missing required columns: {', '.join(missing)}", 1)
    idx = {name: i for i, name in enumerate(header)}
    out: list[tuple[int, dict[str, str]]] = []
    for line_no, raw_fields in enumerate(reader, start=2):
        if not raw_fields or (len(raw_fields) == 1 and raw_fields[0].strip() == ""):
            continue
        if len(raw_fields) != len(header):
            raise ExportError(
                f"line {line_no}: expected {len(header)} CSV fields, got {len(raw_fields)}",
                line_no,
            )
        row = {col: raw_fields[idx[col]].strip() for col in expected_headers}
        out.append((line_no, row))
    return out


@dataclass
class EncodedRow:
    src_line: int
    sort_key: tuple[int, ...]
    ndjson: dict[str, Any]
    tla_record: str


def format_tla_record(fields: list[tuple[str, str]]) -> str:
    return "[" + ", ".join(f"{k} |-> {v}" for k, v in fields) + "]"


def encode_tcp_row(line_no: int, raw: dict[str, str]) -> EncodedRow:
    time_ns = parse_nat(raw["time_ns"], "time_ns", line_no)
    event_phase = parse_small_nat(raw["event_phase"], "event_phase", line_no)
    origin_node = parse_nat(raw["event_origin_node"], "event_origin_node", line_no)
    origin_seq = parse_nat(raw["event_origin_sequence"], "event_origin_sequence", line_no)
    flow_id = parse_nat(raw["flow_id"], "flow_id", line_no)

    big_req = [
        "time_ns",
        "event_origin_node",
        "event_origin_sequence",
        "node_id",
        "flow_id",
        "mss_bytes",
        "flight_bytes",
        "before_cwnd_bytes",
        "before_ssthresh_bytes",
        "before_dupacks",
        "before_recovery_high",
        "before_ca_credit",
        "before_cwnd_scaled",
        "before_ssthresh_scaled",
        "before_w_max_scaled",
        "before_w_last_max_scaled",
        "before_srtt_ns",
        "before_k_ns",
        "after_cwnd_bytes",
        "after_ssthresh_bytes",
        "after_dupacks",
        "after_recovery_high",
        "after_ca_credit",
        "after_cwnd_scaled",
        "after_ssthresh_scaled",
        "after_w_max_scaled",
        "after_w_last_max_scaled",
        "after_srtt_ns",
        "after_k_ns",
    ]
    big_opt = [
        "acked_bytes",
        "rtt_ns",
        "acknowledgment",
        "recovery_high_input",
        "before_epoch_ns",
        "after_epoch_ns",
    ]
    str_req = ["kind", "algorithm", "before_phase", "after_phase"]

    fields: list[tuple[str, str]] = [("event_phase", str(event_phase))]
    nd: dict[str, Any] = {
        "src_line": line_no,
        "time_ns": time_ns,
        "event_phase": event_phase,
        "event_origin_node": origin_node,
        "event_origin_sequence": origin_seq,
        "flow_id": flow_id,
        "kind": raw["kind"],
    }
    for col in big_req:
        val = parse_nat(raw[col], col, line_no)
        fields.append((col, tla_big(val)))
        nd[col] = val
    for col in big_opt:
        if raw[col] != "":
            val = parse_nat(raw[col], col, line_no)
            fields.append((col, tla_big(val)))
            nd[col] = val
    for col in str_req:
        fields.append((col, tla_str(raw[col])))
        nd[col] = raw[col]

    return EncodedRow(
        src_line=line_no,
        sort_key=(time_ns, event_phase, origin_node, origin_seq),
        ndjson=nd,
        tla_record=format_tla_record(fields),
    )


def encode_dcqcn_row(line_no: int, raw: dict[str, str]) -> EncodedRow:
    time_ns = parse_nat(raw["time_ns"], "time_ns", line_no)
    event_phase = parse_small_nat(raw["event_phase"], "event_phase", line_no)
    origin_node = parse_nat(raw["event_origin_node"], "event_origin_node", line_no)
    origin_seq = parse_nat(raw["event_origin_sequence"], "event_origin_sequence", line_no)
    flow_id = parse_nat(raw["flow_id"], "flow_id", line_no)

    big_req = [
        "time_ns",
        "event_origin_node",
        "event_origin_sequence",
        "node_id",
        "flow_id",
        "bound_ns",
        "alpha_ticks",
        "increase_fires",
        "decrease_cuts",
        "initial_rate_bps",
        "minimum_rate_bps",
        "maximum_rate_bps",
        "additive_rate_bps",
        "hyper_rate_bps",
        "g_q63",
        "alpha_interval_ns",
        "decrease_interval_ns",
        "increase_interval_ns",
        "fast_recovery_steps",
        "before_alpha_q63",
        "before_current_rate_bps",
        "before_target_rate_bps",
        "before_next_alpha_ns",
        "before_next_decrease_ns",
        "before_next_increase_ns",
        "before_stage",
        "after_alpha_q63",
        "after_current_rate_bps",
        "after_target_rate_bps",
        "after_next_alpha_ns",
        "after_next_decrease_ns",
        "after_next_increase_ns",
        "after_stage",
    ]
    bool_req = [
        "frozen",
        "clamp_target_rate",
        "before_armed",
        "before_alpha_pending",
        "before_decrease_pending",
        "before_increase_armed",
        "after_armed",
        "after_alpha_pending",
        "after_decrease_pending",
        "after_increase_armed",
    ]

    fields: list[tuple[str, str]] = [
        ("event_phase", str(event_phase)),
        ("kind", tla_str(raw["kind"])),
    ]
    nd: dict[str, Any] = {
        "src_line": line_no,
        "time_ns": time_ns,
        "event_phase": event_phase,
        "event_origin_node": origin_node,
        "event_origin_sequence": origin_seq,
        "flow_id": flow_id,
        "kind": raw["kind"],
    }
    for col in big_req:
        val = parse_nat(raw[col], col, line_no)
        fields.append((col, tla_big(val)))
        nd[col] = val
    for col in bool_req:
        val = parse_bit(raw[col], col, line_no)
        fields.append((col, tla_bool(val)))
        nd[col] = val

    return EncodedRow(
        src_line=line_no,
        sort_key=(time_ns, event_phase, origin_node, origin_seq, flow_id),
        ndjson=nd,
        tla_record=format_tla_record(fields),
    )


def encode_aqm_row(line_no: int, raw: dict[str, str]) -> EncodedRow:
    time_ns = parse_nat(raw["time_ns"], "time_ns", line_no)
    event_phase = parse_small_nat(raw["event_phase"], "event_phase", line_no)
    origin_node = parse_nat(raw["event_origin_node"], "event_origin_node", line_no)
    origin_seq = parse_nat(raw["event_origin_sequence"], "event_origin_sequence", line_no)

    big_req = [
        "time_ns",
        "event_origin_node",
        "event_origin_sequence",
        "node_id",
        "queue_id",
        "payload_id",
        "queued_bytes_before",
        "packet_size_bytes",
        "seed",
        "capacity_bytes",
        "kmin_bytes",
        "kmax_bytes",
        "pmax_numerator",
        "pmax_denominator",
    ]
    fields: list[tuple[str, str]] = [
        ("event_phase", str(event_phase)),
        ("packet_kind", tla_str(raw["packet_kind"])),
        ("action", tla_str(raw["action"])),
    ]
    nd: dict[str, Any] = {
        "src_line": line_no,
        "time_ns": time_ns,
        "event_phase": event_phase,
        "event_origin_node": origin_node,
        "event_origin_sequence": origin_seq,
        "packet_kind": raw["packet_kind"],
        "action": raw["action"],
    }
    for col in big_req:
        val = parse_nat(raw[col], col, line_no)
        fields.append((col, tla_big(val)))
        nd[col] = val
    for col in ("ecn_before", "ecn_after"):
        val = parse_bit(raw[col], col, line_no)
        fields.append((col, tla_bool(val)))
        nd[col] = val

    return EncodedRow(
        src_line=line_no,
        sort_key=(time_ns, event_phase, origin_node, origin_seq),
        ndjson=nd,
        tla_record=format_tla_record(fields),
    )


def encode_pfc_row(line_no: int, raw: dict[str, str]) -> EncodedRow:
    time_ns = parse_nat(raw["time_ns"], "time_ns", line_no)
    event_phase = parse_small_nat(raw["event_phase"], "event_phase", line_no)
    origin_node = parse_nat(raw["event_origin_node"], "event_origin_node", line_no)
    origin_seq = parse_nat(raw["event_origin_sequence"], "event_origin_sequence", line_no)
    priority = parse_small_nat(raw["priority"], "priority", line_no)

    big_req = [
        "time_ns",
        "event_origin_node",
        "event_origin_sequence",
        "node_id",
        "queue_id",
        "controlled_link",
    ]
    big_opt = [
        "controller",
        "xon_bytes",
        "xoff_bytes",
        "buffer_capacity_bytes",
        "amount_bytes",
        "before_occupancy_bytes",
        "after_occupancy_bytes",
    ]
    fields: list[tuple[str, str]] = [
        ("event_phase", str(event_phase)),
        ("kind", tla_str(raw["kind"])),
        ("priority", str(priority)),
    ]
    nd: dict[str, Any] = {
        "src_line": line_no,
        "time_ns": time_ns,
        "event_phase": event_phase,
        "event_origin_node": origin_node,
        "event_origin_sequence": origin_seq,
        "kind": raw["kind"],
        "priority": priority,
    }
    for col in big_req:
        val = parse_nat(raw[col], col, line_no)
        fields.append((col, tla_big(val)))
        nd[col] = val
    for col in big_opt:
        if raw[col] != "":
            val = parse_nat(raw[col], col, line_no)
            fields.append((col, tla_big(val)))
            nd[col] = val
    for col in ("before_asserted", "after_asserted"):
        if raw[col] != "":
            val = parse_bit(raw[col], col, line_no)
            fields.append((col, tla_bool(val)))
            nd[col] = val
    for col in ("occupancy_action", "control_action"):
        if raw[col] != "":
            fields.append((col, tla_str(raw[col])))
            nd[col] = raw[col]
    for col in ("before_controllers", "after_controllers"):
        vals = parse_nat_list(raw[col], col, line_no)
        fields.append((col, "<<" + ", ".join(tla_big(v) for v in vals) + ">>"))
        nd[col] = vals

    return EncodedRow(
        src_line=line_no,
        sort_key=(time_ns, event_phase, origin_node, origin_seq),
        ndjson=nd,
        tla_record=format_tla_record(fields),
    )


def encode_drr_row(line_no: int, raw: dict[str, str]) -> EncodedRow:
    time_ns = parse_nat(raw["time_ns"], "time_ns", line_no)
    event_phase = parse_small_nat(raw["event_phase"], "event_phase", line_no)
    origin_node = parse_nat(raw["event_origin_node"], "event_origin_node", line_no)
    origin_seq = parse_nat(raw["event_origin_sequence"], "event_origin_sequence", line_no)
    class_count = parse_small_nat(raw["class_count"], "class_count", line_no)
    before_cls = parse_small_nat(raw["before_current_class"], "before_current_class", line_no)
    after_cls = parse_small_nat(raw["after_current_class"], "after_current_class", line_no)

    big_req = [
        "time_ns",
        "event_origin_node",
        "event_origin_sequence",
        "node_id",
        "queue_id",
        "scan_steps",
        "selected_payload",
    ]
    fields: list[tuple[str, str]] = [
        ("event_phase", str(event_phase)),
        ("class_count", str(class_count)),
        ("before_current_class", str(before_cls)),
        ("after_current_class", str(after_cls)),
    ]
    nd: dict[str, Any] = {
        "src_line": line_no,
        "time_ns": time_ns,
        "event_phase": event_phase,
        "event_origin_node": origin_node,
        "event_origin_sequence": origin_seq,
        "class_count": class_count,
        "before_current_class": before_cls,
        "after_current_class": after_cls,
    }
    for col in big_req:
        val = parse_nat(raw[col], col, line_no)
        fields.append((col, tla_big(val)))
        nd[col] = val
    for col in ("quanta_bytes", "before_deficits_bytes", "after_deficits_bytes"):
        vals = parse_nat_list(raw[col], col, line_no)
        fields.append((col, "<<" + ", ".join(tla_big(v) for v in vals) + ">>"))
        nd[col] = vals
    pkts = parse_drr_packets(raw["eligible_packets"], "eligible_packets", line_no)
    tla_pkts = [
        f"[id |-> {tla_big(pid)}, flow |-> {tla_big(fl)}, size_bytes |-> {tla_big(sz)}]"
        for pid, fl, sz in pkts
    ]
    fields.append(("eligible_packets", "<<" + ", ".join(tla_pkts) + ">>"))
    nd["eligible_packets"] = [
        {"id": pid, "flow": fl, "size_bytes": sz} for pid, fl, sz in pkts
    ]

    return EncodedRow(
        src_line=line_no,
        sort_key=(time_ns, event_phase, origin_node, origin_seq),
        ndjson=nd,
        tla_record=format_tla_record(fields),
    )


def encode_wfq_row(line_no: int, raw: dict[str, str]) -> EncodedRow:
    kind = raw["kind"]
    key_cols = ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence"]
    key_vals = [raw[c] for c in key_cols]
    has_any_key = any(v != "" for v in key_vals)

    if kind == "initial":
        if has_any_key:
            raise ExportError(f"line {line_no}: an initial row has no event key", line_no)
        time_ns, event_phase, origin_node, origin_seq = 0, 0, 0, 0
        sort_key: tuple[int, ...] = (0, line_no)
    else:
        time_ns = parse_nat(raw["time_ns"], "time_ns", line_no)
        event_phase = parse_small_nat(raw["event_phase"], "event_phase", line_no)
        origin_node = parse_nat(raw["event_origin_node"], "event_origin_node", line_no)
        origin_seq = parse_nat(raw["event_origin_sequence"], "event_origin_sequence", line_no)
        sort_key = (1, time_ns, event_phase, origin_node, origin_seq)

    node_id = parse_nat(raw["node_id"], "node_id", line_no)
    queue_id = parse_nat(raw["queue_id"], "queue_id", line_no)
    rate_bps = parse_nat(raw["rate_bps"], "rate_bps", line_no)
    weights = parse_nat_list(raw["weights"], "weights", line_no)
    pfc_monitor = parse_bit(raw["pfc_monitor"], "pfc_monitor", line_no)
    before_vt = parse_rat(raw["before_virtual_time"], "before_virtual_time", line_no)
    before_lu = parse_nat(raw["before_last_updated_ns"], "before_last_updated_ns", line_no)
    before_ft = parse_rat_list(raw["before_finish_tags"], "before_finish_tags", line_no)
    before_ap = parse_nat_list(raw["before_active_packets"], "before_active_packets", line_no)
    queued = parse_wfq_packets(raw["queued_packets"], "queued_packets", line_no)
    paused = parse_small_nat_list(raw["paused_priorities"], "paused_priorities", line_no)
    after_vt = parse_rat(raw["after_virtual_time"], "after_virtual_time", line_no)
    after_lu = parse_nat(raw["after_last_updated_ns"], "after_last_updated_ns", line_no)
    after_ft = parse_rat_list(raw["after_finish_tags"], "after_finish_tags", line_no)
    after_ap = parse_nat_list(raw["after_active_packets"], "after_active_packets", line_no)

    fields: list[tuple[str, str]] = [
        ("time_ns", tla_big(time_ns)),
        ("event_phase", str(event_phase)),
        ("event_origin_node", tla_big(origin_node)),
        ("event_origin_sequence", tla_big(origin_seq)),
        ("kind", tla_str(kind)),
        ("node_id", tla_big(node_id)),
        ("queue_id", tla_big(queue_id)),
        ("rate_bps", tla_big(rate_bps)),
        ("weights", "<<" + ", ".join(tla_big(w) for w in weights) + ">>"),
        ("pfc_monitor", tla_bool(pfc_monitor)),
        ("before_virtual_time", tla_rat(*before_vt)),
        ("before_last_updated_ns", tla_big(before_lu)),
        ("before_finish_tags", "<<" + ", ".join(tla_rat(*r) for r in before_ft) + ">>"),
        ("before_active_packets", "<<" + ", ".join(tla_big(a) for a in before_ap) + ">>"),
        (
            "queued_packets",
            "<<"
            + ", ".join(
                f"[payload |-> {tla_big(p)}, flow |-> {tla_big(fl)}, "
                f"size_bytes |-> {tla_big(sz)}, pfc_priority |-> {pr}, "
                f"finish |-> {tla_rat(*fin)}]"
                for p, fl, sz, pr, fin in queued
            )
            + ">>",
        ),
        ("paused_priorities", "<<" + ", ".join(str(p) for p in paused) + ">>"),
        ("after_virtual_time", tla_rat(*after_vt)),
        ("after_last_updated_ns", tla_big(after_lu)),
        ("after_finish_tags", "<<" + ", ".join(tla_rat(*r) for r in after_ft) + ">>"),
        ("after_active_packets", "<<" + ", ".join(tla_big(a) for a in after_ap) + ">>"),
    ]
    nd: dict[str, Any] = {
        "src_line": line_no,
        "time_ns": time_ns if kind != "initial" else None,
        "event_phase": event_phase if kind != "initial" else None,
        "event_origin_node": origin_node if kind != "initial" else None,
        "event_origin_sequence": origin_seq if kind != "initial" else None,
        "kind": kind,
        "node_id": node_id,
        "queue_id": queue_id,
        "rate_bps": rate_bps,
        "pfc_monitor": pfc_monitor,
    }
    for col in ("payload", "flow_id", "size_bytes"):
        if raw[col] != "":
            val = parse_nat(raw[col], col, line_no)
            fields.append((col, tla_big(val)))
            nd[col] = val
    if raw["pfc_priority"] != "":
        val = parse_small_nat(raw["pfc_priority"], "pfc_priority", line_no)
        fields.append(("pfc_priority", str(val)))
        nd["pfc_priority"] = val
    for col in ("virtual_start", "finish_tag"):
        if raw[col] != "":
            n, d = parse_rat(raw[col], col, line_no)
            fields.append((col, tla_rat(n, d)))
            nd[col] = f"{n}/{d}"

    return EncodedRow(
        src_line=line_no,
        sort_key=sort_key,
        ndjson=nd,
        tla_record=format_tla_record(fields),
    )


ENCODERS = {
    "tcp": encode_tcp_row,
    "dcqcn": encode_dcqcn_row,
    "aqm": encode_aqm_row,
    "pfc": encode_pfc_row,
    "drr": encode_drr_row,
    "wfq": encode_wfq_row,
}

# Families whose Lean checkers canonicalize (sort) rows before replay.
# TCP and DCQCN require input rows to already be strictly ordered.
SORT_FAMILIES = {"aqm", "pfc", "drr", "wfq"}


def export_csv(
    csv_path: Path,
    tla_out: Path,
    ndjson_out: Path | None = None,
    family: str | None = None,
    module_name: str = "TraceData",
    pfc_csv: Path | None = None,
) -> tuple[str, int]:
    """Export a Days single-log CSV to TraceData.tla (and optional NDJSON).

    Returns (detected_family, row_count).
    """
    first_line = csv_path.read_text(encoding="utf-8").splitlines()
    if not first_line:
        raise ExportError(f"line 1: empty CSV file: {csv_path}", 1)
    header = [h.strip() for h in next(csv.reader([first_line[0]]))]
    fam = family or detect_family(header)
    if fam not in FAMILY_HEADERS:
        raise ExportError(f"unsupported family: {fam}")

    raw_rows = read_csv_rows(csv_path, FAMILY_HEADERS[fam])
    encoder = ENCODERS[fam]
    encoded = [encoder(line_no, row) for line_no, row in raw_rows]

    if fam in SORT_FAMILIES:
        encoded.sort(key=lambda r: r.sort_key)

    if ndjson_out is not None:
        ndjson_out.parent.mkdir(parents=True, exist_ok=True)
        with ndjson_out.open("w", encoding="utf-8") as nf:
            for idx, r in enumerate(encoded, start=1):
                obj = {"canonical_index": idx, **r.ndjson}
                nf.write(json.dumps(obj) + "\n")

    tla_out.parent.mkdir(parents=True, exist_ok=True)
    with tla_out.open("w", encoding="utf-8") as tf:
        tf.write(f"---------------------------- MODULE {module_name} ----------------------------\n")
        tf.write(f"\\* AUTOGENERATED from {csv_path} (family={fam})\n")
        tf.write("\\* Exact base-2^14 BigNat decomposition; no silent rescaling.\n\n")
        tf.write("Trace == <<\n")
        for idx, r in enumerate(encoded):
            sep = "," if idx + 1 < len(encoded) else ""
            tf.write(f"  {r.tla_record}{sep}\n")
        tf.write(">>\n")

        if fam == "wfq":
            if pfc_csv is not None:
                pfc_raw = read_csv_rows(pfc_csv, FAMILY_HEADERS["pfc"])
                pfc_enc = [encode_pfc_row(ln, rw) for ln, rw in pfc_raw]
                pfc_enc.sort(key=lambda r: r.sort_key)
                tf.write("\nHasPfcCompanion == TRUE\n")
                tf.write("PfcTrace == <<\n")
                for idx, r in enumerate(pfc_enc):
                    sep = "," if idx + 1 < len(pfc_enc) else ""
                    tf.write(f"  {r.tla_record}{sep}\n")
                tf.write(">>\n")
            else:
                tf.write("\nHasPfcCompanion == FALSE\n")
                tf.write("PfcTrace == <<>>\n")

        tf.write(
            "\n=============================================================================\n"
        )

    return fam, len(encoded)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Export a Days single-log CSV certificate to TLC TraceData.tla."
    )
    parser.add_argument("--input", required=True, type=Path, help="Input Days CSV path.")
    parser.add_argument(
        "--output", required=True, type=Path, help="Output TraceData.tla path."
    )
    parser.add_argument(
        "--ndjson", type=Path, default=None, help="Optional canonical lossless NDJSON output."
    )
    parser.add_argument(
        "--family",
        choices=sorted(FAMILY_HEADERS.keys()),
        default=None,
        help="Days trace family (auto-detected from CSV header if omitted).",
    )
    parser.add_argument(
        "--module", default="TraceData", help="Generated TLA+ module name (default: TraceData)."
    )
    parser.add_argument(
        "--pfc-csv",
        type=Path,
        default=None,
        help="Optional companion PFC CSV for WFQ queues with pfc_monitor=1.",
    )
    args = parser.parse_args(argv)
    try:
        fam, count = export_csv(
            args.input,
            args.output,
            ndjson_out=args.ndjson,
            family=args.family,
            module_name=args.module,
            pfc_csv=args.pfc_csv,
        )
    except ExportError as exc:
        print(f"EXPORT_ERROR: {exc}", file=sys.stderr)
        return 1
    print(json.dumps({"family": fam, "rows": count, "output": str(args.output)}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
