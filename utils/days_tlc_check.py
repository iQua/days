#!/usr/bin/env python3
"""Run a Days TLA+/TLC trace-replay specification on a single-log CSV.

Exports the CSV via `days_tlc_export.py` (exact base-2^14 BigNat decomposition),
stages a temporary or user-specified TLC workspace containing the protocol spec,
`DaysArith.tla`, and `TraceData.tla`, runs TLC, and outputs a JSON summary with
accept/reject status and exact 4-tuple canonical EventKey localization.

For WFQ, this runner covers standalone WFQ only (no PFC companion); joined WFQ
in `WfqTrace.tla` does not validate the PFC companion certificate.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

# Allow importing days_tlc_export when run from any working directory.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import days_tlc_export  # noqa: E402


def find_java_binary(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit
    for env_key in ("JAVA_BIN",):
        val = os.environ.get(env_key)
        if val and Path(val).is_file():
            return Path(val)
    java_home = os.environ.get("JAVA_HOME")
    if java_home:
        cand = Path(java_home) / "bin" / "java"
        if cand.is_file():
            return cand
    for cand_str in (
        "/opt/homebrew/opt/openjdk/bin/java",
        "/usr/local/opt/openjdk/bin/java",
        "/tmp/leanguard_refs/jre21/Contents/Home/bin/java",
    ):
        cand = Path(cand_str)
        if cand.is_file():
            return cand
    which_java = shutil.which("java")
    if which_java:
        return Path(which_java)
    raise FileNotFoundError("Could not locate a Java runtime (set --java or JAVA_HOME)")


def find_tlc_jar(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit
    env_jar = os.environ.get("TLC_JAR")
    if env_jar and Path(env_jar).is_file():
        return Path(env_jar)
    default_jar = Path("/tmp/leanguard_refs/tla2tools_v1.7.4.jar")
    if default_jar.is_file():
        return default_jar
    raise FileNotFoundError("Could not locate tla2tools.jar (pass --tlc-jar or set TLC_JAR)")


def parse_tlc_diameter(text: str) -> int | None:
    last: int | None = None
    for line in text.splitlines():
        s = line.strip()
        if "Diameter:" in s:
            m = re.search(r"Diameter:\s*(\d+)", s)
            if m:
                last = int(m.group(1))
        elif "The depth of the complete state graph search is" in s:
            m = re.search(r"The depth of the complete state graph search is\s*(\d+)", s)
            if m:
                last = int(m.group(1))
    return last


def parse_tlc_last_l(text: str) -> int | None:
    last: int | None = None
    for line in text.splitlines():
        s = line.strip()
        if s.startswith("/\\"):
            s = s[2:].strip()
        if s.startswith("l ="):
            rest = s[3:].strip().split()
            if rest and rest[0].isdigit():
                last = int(rest[0])
    return last


def tlc_output_indicates_reject(text: str) -> bool:
    if "Invariant" in text and "is violated" in text:
        return True
    if "The model has no initial states" in text:
        return True
    return False


def read_ndjson_row(ndjson_path: Path, canonical_index: int) -> dict[str, Any] | None:
    if canonical_index < 1 or not ndjson_path.is_file():
        return None
    with ndjson_path.open("r", encoding="utf-8") as f:
        for idx, line in enumerate(f, start=1):
            if idx == canonical_index:
                return json.loads(line)
    return None


def run_tlc_check(
    csv_path: Path,
    family: str | None = None,
    spec_dir: Path | None = None,
    tlc_jar: Path | None = None,
    java_bin: Path | None = None,
    workdir: Path | None = None,
    no_dfs: bool = False,
    jvm_heap: str | None = None,
    measure: bool = True,
) -> dict[str, Any]:
    start_total = time.monotonic() if measure else None
    repo_root = Path(__file__).resolve().parent.parent
    spec_dir = spec_dir or (repo_root / "tla")

    managed_tmp: tempfile.TemporaryDirectory[str] | None = None
    if workdir is None:
        managed_tmp = tempfile.TemporaryDirectory(prefix="days_tlc_")
        ws = Path(managed_tmp.name)
    else:
        ws = workdir
        ws.mkdir(parents=True, exist_ok=True)

    try:
        spec_ws = ws / "spec"
        meta_dir = ws / "meta"
        spec_ws.mkdir(parents=True, exist_ok=True)
        meta_dir.mkdir(parents=True, exist_ok=True)

        trace_tla = spec_ws / "TraceData.tla"
        trace_ndjson = ws / "trace.ndjson"

        try:
            detected_family, trace_len = days_tlc_export.export_csv(
                csv_path,
                trace_tla,
                ndjson_out=trace_ndjson,
                family=family,
                module_name="TraceData",
            )
        except days_tlc_export.ExportError as exc:
            total_ms = int((time.monotonic() - start_total) * 1000) if start_total is not None else None
            return {
                "family": family,
                "csv": str(csv_path),
                "status": "reject",
                "stage": "export",
                "stderr": str(exc),
                "first_failure": {
                    "src_line": exc.src_line,
                    "canonical_index": None,
                    "reason": str(exc),
                },
                "total_runtime_ms": total_ms,
            }

        module_name = days_tlc_export.FAMILY_SPEC_MODULE[detected_family]
        module_src = spec_dir / f"{module_name}.tla"
        cfg_src = spec_dir / f"{module_name}.cfg"
        arith_src = spec_dir / "DaysArith.tla"

        for src in (module_src, cfg_src, arith_src):
            if not src.is_file():
                raise FileNotFoundError(f"Missing TLA+ file: {src}")
            shutil.copy2(src, spec_ws / src.name)

        java = find_java_binary(java_bin)
        jar = find_tlc_jar(tlc_jar)

        argv: list[str] = [str(java)]
        if jvm_heap:
            argv.append(f"-Xmx{jvm_heap}")
        if not no_dfs:
            argv.append("-Dtlc2.tool.queue.IStateQueue=StateDeque")
        argv.extend(
            [
                "-cp",
                str(jar),
                "tlc2.TLC",
                "-nowarning",
                "-workers",
                "1",
                "-metadir",
                str(meta_dir),
                "-config",
                str(spec_ws / cfg_src.name),
                str(spec_ws / module_src.name),
            ]
        )

        start_cmd = time.monotonic() if measure else None
        proc = subprocess.run(argv, cwd=spec_ws, capture_output=True, text=True, check=False)
        cmd_ms = int((time.monotonic() - start_cmd) * 1000) if start_cmd is not None else None
        total_ms = int((time.monotonic() - start_total) * 1000) if start_total is not None else None

        combined = proc.stdout + "\n" + proc.stderr
        diameter = parse_tlc_diameter(combined)
        last_l = parse_tlc_last_l(combined)

        if proc.returncode == 0:
            if diameter is not None and diameter == trace_len + 1:
                status = "accept"
                matched_prefix = trace_len
            else:
                status = "reject"
                matched_prefix = max(0, (diameter or 1) - 1)
        elif tlc_output_indicates_reject(combined):
            status = "reject"
            if last_l is not None:
                matched_prefix = max(0, last_l - 1)
            elif diameter is not None:
                matched_prefix = max(0, diameter - 1)
            else:
                matched_prefix = 0
        else:
            status = "error"
            matched_prefix = max(0, (last_l or diameter or 1) - 1)

        first_failure: dict[str, Any] | None = None
        if status == "reject":
            if trace_len == 0:
                first_failure = {
                    "canonical_index": None,
                    "src_line": 1,
                    "end_of_trace": False,
                    "reason": "empty trace",
                }
            elif last_l is not None and last_l == trace_len + 1:
                first_failure = {
                    "canonical_index": None,
                    "src_line": None,
                    "end_of_trace": True,
                    "reason": "end-of-trace invariant violated",
                }
            else:
                fail_idx = last_l if last_l is not None else (matched_prefix + 1)
                row_info = read_ndjson_row(trace_ndjson, fail_idx)
                first_failure = {
                    "canonical_index": fail_idx,
                    "src_line": row_info.get("src_line") if row_info else None,
                    "time_ns": row_info.get("time_ns") if row_info else None,
                    "event_phase": row_info.get("event_phase") if row_info else None,
                    "event_origin_node": row_info.get("event_origin_node") if row_info else None,
                    "event_origin_sequence": (
                        row_info.get("event_origin_sequence") if row_info else None
                    ),
                    "flow_id": row_info.get("flow_id") if row_info else None,
                    "kind": row_info.get("kind") if row_info else None,
                    "end_of_trace": False,
                }

        return {
            "family": detected_family,
            "module": module_name,
            "csv": str(csv_path),
            "trace_len": trace_len,
            "status": status,
            "exit_code": proc.returncode,
            "diameter": diameter,
            "last_l": last_l,
            "matched_prefix": matched_prefix,
            "first_failure": first_failure,
            "runtime_ms": cmd_ms,
            "total_runtime_ms": total_ms,
            "stdout": proc.stdout if status == "error" else "",
            "stderr": proc.stderr if status == "error" else "",
        }
    finally:
        if managed_tmp is not None:
            managed_tmp.cleanup()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run a Days TLA+/TLC trace-replay spec against a single-log CSV."
    )
    parser.add_argument("--csv", required=True, type=Path, help="Input Days CSV path.")
    parser.add_argument(
        "--family",
        choices=sorted(days_tlc_export.FAMILY_HEADERS.keys()),
        default=None,
        help="Days trace family (auto-detected if omitted).",
    )
    parser.add_argument("--spec-dir", type=Path, default=None, help="Directory with tla/*.tla.")
    parser.add_argument("--tlc-jar", type=Path, default=None, help="Path to tla2tools.jar.")
    parser.add_argument("--java", type=Path, default=None, help="Path to java binary.")
    parser.add_argument("--workdir", type=Path, default=None, help="Keep TLC workspace here.")
    parser.add_argument("--no-dfs", action="store_true", help="Disable StateDeque DFS queue.")
    parser.add_argument("--no-timing", action="store_true", help="Replay without measuring runtimes.")
    parser.add_argument("--jvm-heap", default=None, help="Optional JVM heap size (e.g. 4g).")
    args = parser.parse_args(argv)

    result = run_tlc_check(
        csv_path=args.csv,
        family=args.family,
        spec_dir=args.spec_dir,
        tlc_jar=args.tlc_jar,
        java_bin=args.java,
        workdir=args.workdir,
        no_dfs=args.no_dfs,
        jvm_heap=args.jvm_heap,
        measure=not args.no_timing,
    )
    print(json.dumps(result, indent=2))
    if result["status"] == "accept":
        return 0
    if result["status"] == "reject":
        return 1
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
