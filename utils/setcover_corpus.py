#!/usr/bin/env python3
"""Offline deterministic greedy set cover over LeanGuard test-generation corpora.

Reads a ``leanguard-testgen`` corpus directory (``accepted/*/run_summary.json``
and/or ``metadata/*.json``) or a standalone JSON summary file, selects a minimal
deterministic subset of accepted cases preserving the observed semantic
coverpoint union, and can emit:

  - JSON / text / CSV / LaTeX macro summaries on stdout
  - Legacy paper-compatible ``testgen_setcover_summary.csv``
  - Legacy paper-compatible ``chosen_ids.json``
  - Legacy paper-compatible ``testgen_setcover_macros.tex``
  - A materialized minimal regression corpus directory (``--output-corpus``)

Tie-breaking is strictly deterministic: at each step the case maximizing newly
covered coverpoints wins, with ties broken by lexicographically smallest
``case_id``.
"""

from __future__ import annotations

import argparse
import csv
import io
import json
import re
import shutil
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

SUMMARY_CSV_COLUMNS = (
    "run_id",
    "protocol",
    "checker",
    "accepted",
    "selected",
    "reduction_x",
    "coverpoints_defined",
    "coverpoints_union",
)

RESERVED_METADATA_FILES = frozenset({"seeds_index.json", "global_coverage.json"})


@dataclass(frozen=True)
class AcceptedCase:
    case_id: str
    coverpoints: frozenset[str]
    case_dir: Path | None = None
    metadata_path: Path | None = None


@dataclass(frozen=True)
class SelectionStep:
    case_id: str
    gain: int
    cumulative_covered: int
    new_coverpoints: tuple[str, ...]


@dataclass(frozen=True)
class SetCoverResult:
    run_id: str
    protocol: str
    checker: str
    accepted: int
    selected: int
    reduction_x: int | float
    coverpoints_defined: int | None
    coverpoints_union: int
    covered_coverpoints: tuple[str, ...]
    steps: tuple[SelectionStep, ...]

    @property
    def chosen_case_ids(self) -> list[str]:
        return [step.case_id for step in self.steps]

    @property
    def reduction_x_str(self) -> str:
        if isinstance(self.reduction_x, int):
            return str(self.reduction_x)
        return f"{self.reduction_x:.2f}".rstrip("0").rstrip(".")

    @property
    def reduction_arrow(self) -> str:
        return f"{self.accepted} \u2192 {self.selected}"

    def to_csv_row(self) -> dict[str, str]:
        return {
            "run_id": self.run_id,
            "protocol": self.protocol,
            "checker": self.checker,
            "accepted": str(self.accepted),
            "selected": str(self.selected),
            "reduction_x": self.reduction_x_str,
            "coverpoints_defined": (
                "" if self.coverpoints_defined is None else str(self.coverpoints_defined)
            ),
            "coverpoints_union": str(self.coverpoints_union),
        }

    def to_chosen_json(self) -> dict[str, Any]:
        return {
            "run_id": self.run_id,
            "chosen_case_ids": self.chosen_case_ids,
        }

    def to_summary_dict(self) -> dict[str, Any]:
        return {
            "run_id": self.run_id,
            "protocol": self.protocol,
            "checker": self.checker,
            "accepted": self.accepted,
            "selected": self.selected,
            "reduction_x": self.reduction_x,
            "reduction": self.reduction_arrow,
            "coverpoints_defined": self.coverpoints_defined,
            "coverpoints_union": self.coverpoints_union,
            "covered_coverpoints": list(self.covered_coverpoints),
            "chosen_case_ids": self.chosen_case_ids,
            "steps": [
                {
                    "case_id": step.case_id,
                    "gain": step.gain,
                    "cumulative_covered": step.cumulative_covered,
                    "new_coverpoints": list(step.new_coverpoints),
                }
                for step in self.steps
            ],
        }


def _clean_points(raw: Any) -> frozenset[str]:
    if not isinstance(raw, list):
        return frozenset()
    out: set[str] = set()
    for item in raw:
        if isinstance(item, str):
            stripped = item.strip()
            if stripped:
                out.add(stripped)
    return frozenset(out)


def _extract_run_summary_coverpoints(
    summary: dict[str, Any],
    checker: str | None,
) -> tuple[bool, frozenset[str], set[str]]:
    """Extract coverpoints from a RunSummaryV1 JSON object.

    Returns ``(matched, coverpoints, observed_checkers)``. When ``checker`` is
    provided, ``matched`` is True only if the run actually invoked that checker
    and it accepted.
    """
    if summary.get("accept") is not True:
        return False, frozenset(), set()

    coverage = summary.get("coverage")
    per_checker = (
        coverage.get("per_checker")
        if isinstance(coverage, dict) and isinstance(coverage.get("per_checker"), dict)
        else {}
    )
    results = summary.get("checker_results")
    checker_results = results if isinstance(results, list) else []

    observed_checkers: set[str] = set()
    for key in per_checker:
        if isinstance(key, str) and key.strip():
            observed_checkers.add(key.strip())
    for entry in checker_results:
        if isinstance(entry, dict):
            name = entry.get("checker")
            if isinstance(name, str) and name.strip():
                observed_checkers.add(name.strip())

    if checker is not None:
        if checker in per_checker:
            return True, _clean_points(per_checker[checker]), observed_checkers
        for entry in checker_results:
            if (
                isinstance(entry, dict)
                and entry.get("checker") == checker
                and entry.get("status") == "accept"
            ):
                return True, _clean_points(entry.get("coverage")), observed_checkers
        return False, frozenset(), observed_checkers

    if isinstance(coverage, dict) and isinstance(coverage.get("union"), list):
        return True, _clean_points(coverage["union"]), observed_checkers

    union: set[str] = set()
    for entry in checker_results:
        if isinstance(entry, dict) and entry.get("status") == "accept":
            union.update(_clean_points(entry.get("coverage")))
    return True, frozenset(union), observed_checkers


def _load_metadata_map(metadata_dir: Path) -> dict[str, tuple[Path, dict[str, Any]]]:
    records: dict[str, tuple[Path, dict[str, Any]]] = {}
    if not metadata_dir.is_dir():
        return records
    for path in sorted(metadata_dir.glob("*.json")):
        if path.name in RESERVED_METADATA_FILES:
            continue
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            continue
        case_id = data.get("case_id")
        if isinstance(case_id, str) and case_id.strip():
            records[case_id.strip()] = (path, data)
    return records


def _infer_protocol(metadata_records: dict[str, tuple[Path, dict[str, Any]]]) -> str:
    protocols: set[str] = set()
    for _, meta in metadata_records.values():
        campaign = meta.get("campaign")
        if isinstance(campaign, dict):
            proto = campaign.get("protocol")
            if isinstance(proto, str) and proto.strip():
                protocols.add(proto.strip())
    if len(protocols) == 1:
        return next(iter(protocols))
    return ""


def _load_standalone_json(
    path: Path,
    checker: str | None,
) -> tuple[list[AcceptedCase], dict[str, Any]]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Expected a JSON object in {path}")
    raw_cases = data.get("cases")
    if not isinstance(raw_cases, dict):
        raise ValueError(f"Expected a 'cases' object mapping case_id -> coverpoints in {path}")
    if checker is not None and data.get("checker") and data.get("checker") != checker:
        raise ValueError(
            f"Requested checker {checker!r} does not match summary checker {data.get('checker')!r}"
        )

    cases: list[AcceptedCase] = []
    for case_id in sorted(raw_cases):
        if not isinstance(case_id, str) or not case_id.strip():
            raise ValueError(f"Invalid case_id {case_id!r} in {path}")
        entry = raw_cases[case_id]
        if isinstance(entry, list):
            cases.append(AcceptedCase(case_id=case_id, coverpoints=_clean_points(entry)))
        elif isinstance(entry, dict):
            if entry.get("accept", True) is not True:
                continue
            pts = entry.get("coverpoints", entry.get("observed", []))
            cases.append(AcceptedCase(case_id=case_id, coverpoints=_clean_points(pts)))
        else:
            raise ValueError(f"Invalid case entry for {case_id!r} in {path}")

    hints: dict[str, Any] = {
        "run_id": data.get("run_id") or path.stem,
        "protocol": data.get("protocol") or "",
        "checker": data.get("checker") or "",
        "coverpoints_defined": data.get("coverpoints_defined"),
    }
    if hints["coverpoints_defined"] is None and isinstance(data.get("catalog"), list):
        hints["coverpoints_defined"] = len(_clean_points(data["catalog"]))
    return cases, hints


def load_corpus_cases(
    input_path: Path,
    checker: str | None = None,
) -> tuple[list[AcceptedCase], dict[str, Any]]:
    """Load accepted cases and metadata hints from a corpus directory or JSON file."""
    if input_path.is_file():
        return _load_standalone_json(input_path, checker)
    if not input_path.is_dir():
        raise FileNotFoundError(f"Corpus path not found: {input_path}")

    accepted_dir = input_path / "accepted"
    metadata_dir = input_path / "metadata"
    metadata_map = _load_metadata_map(metadata_dir)

    summary_paths = (
        sorted(accepted_dir.glob("*/run_summary.json")) if accepted_dir.is_dir() else []
    )

    cases: list[AcceptedCase] = []
    observed_checkers: set[str] = set()

    if summary_paths:
        for summary_path in summary_paths:
            case_dir = summary_path.parent
            case_id = case_dir.name
            meta_entry = metadata_map.get(case_id)
            meta_path: Path | None = None
            if meta_entry is not None:
                meta_path, meta = meta_entry
                if meta.get("result", {}).get("accept", True) is not True:
                    continue
                cov_mode = meta.get("coverage", {}).get("mode")
                if isinstance(cov_mode, str) and cov_mode != "checker_coverpoints":
                    continue

            summary = json.loads(summary_path.read_text(encoding="utf-8"))
            if not isinstance(summary, dict):
                continue
            matched, pts, seen = _extract_run_summary_coverpoints(summary, checker)
            if not matched:
                continue
            observed_checkers.update(seen)
            if not pts and checker is None and meta_entry is not None:
                meta_cov = meta_entry[1].get("coverage", {})
                if meta_cov.get("mode") == "checker_coverpoints":
                    pts = _clean_points(meta_cov.get("observed"))
            cases.append(
                AcceptedCase(
                    case_id=case_id,
                    coverpoints=pts,
                    case_dir=case_dir,
                    metadata_path=meta_path,
                )
            )
    elif metadata_map:
        for case_id in sorted(metadata_map):
            meta_path, meta = metadata_map[case_id]
            if meta.get("result", {}).get("accept") is not True:
                continue
            cov = meta.get("coverage", {})
            if cov.get("mode") != "checker_coverpoints":
                continue

            paths_obj = meta.get("paths", {})
            run_summary_ref = (
                Path(paths_obj["run_summary"])
                if isinstance(paths_obj, dict) and isinstance(paths_obj.get("run_summary"), str)
                else None
            )
            case_dir_ref = (
                Path(paths_obj["case_dir"])
                if isinstance(paths_obj, dict) and isinstance(paths_obj.get("case_dir"), str)
                else None
            )
            if case_dir_ref is not None and not case_dir_ref.is_dir():
                case_dir_ref = None

            if checker is not None:
                if run_summary_ref is None or not run_summary_ref.is_file():
                    raise ValueError(
                        f"--checker {checker!r} requires accepted/*/run_summary.json "
                        f"(missing for case {case_id!r})"
                    )
                summary = json.loads(run_summary_ref.read_text(encoding="utf-8"))
                matched, pts, seen = _extract_run_summary_coverpoints(summary, checker)
                if not matched:
                    continue
                observed_checkers.update(seen)
            else:
                pts = _clean_points(cov.get("observed"))

            cases.append(
                AcceptedCase(
                    case_id=case_id,
                    coverpoints=pts,
                    case_dir=case_dir_ref,
                    metadata_path=meta_path,
                )
            )
    else:
        # Empty corpus directory (e.g., accepted/ exists with 0 cases) is valid.
        if not accepted_dir.is_dir() and not metadata_dir.is_dir():
            raise ValueError(
                f"Directory {input_path} does not look like a leanguard-testgen corpus "
                "(expected accepted/ or metadata/)"
            )

    inferred_checker = checker or (
        next(iter(observed_checkers)) if len(observed_checkers) == 1 else "union"
    )
    hints = {
        "run_id": input_path.name,
        "protocol": _infer_protocol(metadata_map),
        "checker": inferred_checker,
        "coverpoints_defined": None,
    }
    return cases, hints


def greedy_set_cover(cases: Sequence[AcceptedCase]) -> tuple[list[SelectionStep], set[str]]:
    """Deterministic unweighted greedy set cover.

    Selects the remaining case maximizing newly covered coverpoints; ties break
    by lexicographically smallest ``case_id``.
    """
    by_id: dict[str, AcceptedCase] = {}
    for case in cases:
        if case.case_id in by_id:
            raise ValueError(f"Duplicate case_id: {case.case_id}")
        by_id[case.case_id] = case

    universe: set[str] = set()
    for case in by_id.values():
        universe.update(case.coverpoints)

    covered: set[str] = set()
    remaining = sorted(by_id.values(), key=lambda c: c.case_id)
    steps: list[SelectionStep] = []

    while covered != universe:
        best_case: AcceptedCase | None = None
        best_new: set[str] = set()
        for case in remaining:
            new_pts = case.coverpoints - covered
            if len(new_pts) > len(best_new):
                best_case = case
                best_new = new_pts
        if best_case is None or not best_new:
            break
        covered |= best_new
        steps.append(
            SelectionStep(
                case_id=best_case.case_id,
                gain=len(best_new),
                cumulative_covered=len(covered),
                new_coverpoints=tuple(sorted(best_new)),
            )
        )
        remaining = [c for c in remaining if c.case_id != best_case.case_id]

    return steps, universe


def compute_reduction_x(accepted: int, selected: int) -> int | float:
    if selected <= 0:
        return 0
    if accepted % selected == 0:
        return accepted // selected
    return round(accepted / selected, 2)


def resolve_catalog_size(
    catalog_path: Path,
    protocol: str,
    checker: str,
) -> int:
    obj = json.loads(catalog_path.read_text(encoding="utf-8"))
    if isinstance(obj, list):
        return len(_clean_points(obj))
    if isinstance(obj, dict):
        for key in (protocol, checker):
            if key and key in obj and isinstance(obj[key], list):
                return len(_clean_points(obj[key]))
        available = ", ".join(sorted(obj))
        raise ValueError(
            f"Catalog {catalog_path} has no entry for protocol={protocol!r} or "
            f"checker={checker!r} (available: {available})"
        )
    raise ValueError(f"Invalid catalog JSON in {catalog_path}")


def macro_prefix_from_protocol(protocol: str) -> str:
    parts = [part for part in re.split(r"[^A-Za-z0-9]+", protocol) if part]
    letters_only = "".join(part.capitalize() for part in parts)
    letters_only = re.sub(r"[^A-Za-z]", "", letters_only)
    return letters_only or "Corpus"


def render_summary_csv(result: SetCoverResult, include_header: bool = True) -> str:
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=SUMMARY_CSV_COLUMNS, lineterminator="\n")
    if include_header:
        writer.writeheader()
    writer.writerow(result.to_csv_row())
    return buf.getvalue()


def render_macros_tex(result: SetCoverResult, macro_prefix: str) -> str:
    if not re.fullmatch(r"[A-Za-z]+", macro_prefix):
        raise ValueError(f"Invalid LaTeX macro prefix {macro_prefix!r} (expected ASCII letters)")
    lines = [
        f"\\newcommand{{\\{macro_prefix}SetCoverAccepted}}{{{result.accepted}}}",
        f"\\newcommand{{\\{macro_prefix}SetCoverSelected}}{{{result.selected}}}",
        f"\\newcommand{{\\{macro_prefix}SetCoverReduction}}{{{result.reduction_x_str}}}",
    ]
    return "\n".join(lines) + "\n"


def render_text_report(result: SetCoverResult) -> str:
    cov = (
        f"{result.coverpoints_union}/{result.coverpoints_defined}"
        if result.coverpoints_defined is not None
        else str(result.coverpoints_union)
    )
    header = (
        f"{result.run_id} ({result.protocol or 'all'} / {result.checker}): "
        f"{result.reduction_arrow} ({result.reduction_x_str}\u00d7), "
        f"coverpoints {cov}"
    )
    lines = [header]
    for step in result.steps:
        lines.append(
            f"  + {step.case_id}: +{step.gain} "
            f"(cumulative {step.cumulative_covered}/{result.coverpoints_union})"
        )
    return "\n".join(lines) + "\n"


def write_minimal_corpus(
    output_dir: Path,
    result: SetCoverResult,
    cases_by_id: dict[str, AcceptedCase],
) -> None:
    if output_dir.exists() and any(output_dir.iterdir()):
        raise ValueError(f"Output corpus directory must be empty: {output_dir}")

    accepted_out = output_dir / "accepted"
    metadata_out = output_dir / "metadata"
    accepted_out.mkdir(parents=True, exist_ok=True)
    metadata_out.mkdir(parents=True, exist_ok=True)

    for case_id in result.chosen_case_ids:
        case = cases_by_id[case_id]
        if case.case_dir is not None and case.case_dir.is_dir():
            shutil.copytree(case.case_dir, accepted_out / case_id)
        if case.metadata_path is not None and case.metadata_path.is_file():
            shutil.copy2(case.metadata_path, metadata_out / case.metadata_path.name)

    global_cov = {
        "version": 1,
        "observed": list(result.covered_coverpoints),
    }
    (metadata_out / "global_coverage.json").write_text(
        json.dumps(global_cov, indent=2) + "\n",
        encoding="utf-8",
    )
    (metadata_out / "setcover_summary.json").write_text(
        json.dumps(result.to_summary_dict(), indent=2) + "\n",
        encoding="utf-8",
    )


def run_setcover(
    input_path: Path,
    *,
    run_id: str | None = None,
    protocol: str | None = None,
    checker: str | None = None,
    catalog_path: Path | None = None,
    coverpoints_defined: int | None = None,
) -> tuple[SetCoverResult, dict[str, AcceptedCase]]:
    cases, hints = load_corpus_cases(input_path, checker=checker)
    steps, universe = greedy_set_cover(cases)

    final_run_id = run_id if run_id is not None else str(hints.get("run_id") or input_path.stem)
    final_protocol = protocol if protocol is not None else str(hints.get("protocol") or "")
    final_checker = checker if checker is not None else str(hints.get("checker") or "union")

    defined = coverpoints_defined
    if defined is not None and defined < 0:
        raise ValueError(f"--coverpoints-defined must be non-negative, got {defined}")
    if defined is None and catalog_path is not None:
        defined = resolve_catalog_size(catalog_path, final_protocol, final_checker)
    if defined is None:
        hint_defined = hints.get("coverpoints_defined")
        if isinstance(hint_defined, int) and hint_defined >= 0:
            defined = hint_defined

    accepted_count = len(cases)
    selected_count = len(steps)
    result = SetCoverResult(
        run_id=final_run_id,
        protocol=final_protocol,
        checker=final_checker,
        accepted=accepted_count,
        selected=selected_count,
        reduction_x=compute_reduction_x(accepted_count, selected_count),
        coverpoints_defined=defined,
        coverpoints_union=len(universe),
        covered_coverpoints=tuple(sorted(universe)),
        steps=tuple(steps),
    )
    return result, {case.case_id: case for case in cases}


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Offline deterministic greedy set cover over LeanGuard test-generation summaries.",
    )
    parser.add_argument(
        "corpus",
        type=Path,
        help="Path to a leanguard-testgen corpus directory or standalone cases JSON summary.",
    )
    parser.add_argument(
        "--run-id",
        default=None,
        help="Identifier for this campaign run (defaults to corpus basename).",
    )
    parser.add_argument(
        "--protocol",
        default=None,
        help="Protocol label (inferred from campaign metadata when omitted).",
    )
    parser.add_argument(
        "--checker",
        default=None,
        help="Restrict coverpoints to a single checker ID (e.g., days_dcqcn_check:trace).",
    )
    parser.add_argument(
        "--catalog",
        type=Path,
        default=None,
        help="Optional coverpoint catalog JSON (dict[protocol->list] or list) for coverpoints_defined.",
    )
    parser.add_argument(
        "--coverpoints-defined",
        type=int,
        default=None,
        help="Explicit coverpoint denominator (overrides --catalog).",
    )
    parser.add_argument(
        "--format",
        choices=("json", "text", "csv", "tex"),
        default="json",
        help="Stdout output format (default: json).",
    )
    parser.add_argument(
        "--macro-prefix",
        default=None,
        help="LaTeX macro prefix for --macros-tex / --format tex (e.g. Dcqcn).",
    )
    parser.add_argument(
        "--summary-csv",
        type=Path,
        default=None,
        help="Write the paper-format set-cover summary CSV to this path.",
    )
    parser.add_argument(
        "--append-csv",
        action="store_true",
        help="Append row to --summary-csv if it already exists with the expected header.",
    )
    parser.add_argument(
        "--chosen-json",
        type=Path,
        default=None,
        help="Write chosen case IDs JSON (run_id + chosen_case_ids) to this path.",
    )
    parser.add_argument(
        "--macros-tex",
        type=Path,
        default=None,
        help="Write LaTeX macros (\\<Prefix>SetCover{Accepted,Selected,Reduction}) to this path.",
    )
    parser.add_argument(
        "--output-corpus",
        type=Path,
        default=None,
        help="Materialize the selected minimal regression corpus into an empty directory.",
    )
    return parser


def _write_summary_csv(path: Path, result: SetCoverResult, append: bool) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if append and path.is_file() and path.stat().st_size > 0:
        header = path.read_text(encoding="utf-8").splitlines()[0].strip()
        expected = ",".join(SUMMARY_CSV_COLUMNS)
        if header != expected:
            raise ValueError(
                f"Cannot append to {path}: header {header!r} != expected {expected!r}"
            )
        with path.open("a", encoding="utf-8", newline="") as handle:
            handle.write(render_summary_csv(result, include_header=False))
    else:
        path.write_text(render_summary_csv(result, include_header=True), encoding="utf-8")


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)

    try:
        result, cases_by_id = run_setcover(
            args.corpus,
            run_id=args.run_id,
            protocol=args.protocol,
            checker=args.checker,
            catalog_path=args.catalog,
            coverpoints_defined=args.coverpoints_defined,
        )
        prefix = args.macro_prefix or macro_prefix_from_protocol(result.protocol)

        if args.summary_csv is not None:
            _write_summary_csv(args.summary_csv, result, append=args.append_csv)
        if args.chosen_json is not None:
            args.chosen_json.parent.mkdir(parents=True, exist_ok=True)
            args.chosen_json.write_text(
                json.dumps(result.to_chosen_json(), indent=2) + "\n",
                encoding="utf-8",
            )
        if args.macros_tex is not None:
            args.macros_tex.parent.mkdir(parents=True, exist_ok=True)
            args.macros_tex.write_text(render_macros_tex(result, prefix), encoding="utf-8")
        if args.output_corpus is not None:
            write_minimal_corpus(args.output_corpus, result, cases_by_id)

        if args.format == "json":
            sys.stdout.write(json.dumps(result.to_summary_dict(), indent=2) + "\n")
        elif args.format == "text":
            sys.stdout.write(render_text_report(result))
        elif args.format == "csv":
            sys.stdout.write(render_summary_csv(result, include_header=True))
        elif args.format == "tex":
            sys.stdout.write(render_macros_tex(result, prefix))
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        sys.stderr.write(f"error: {exc}\n")
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
