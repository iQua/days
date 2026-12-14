#!/usr/bin/env python3
"""Unit and CLI tests for utils/setcover_corpus.py."""

from __future__ import annotations

import contextlib
import io
import itertools
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

UTILS_DIR = Path(__file__).resolve().parent
if str(UTILS_DIR) not in sys.path:
    sys.path.insert(0, str(UTILS_DIR))

import setcover_corpus as sc  # noqa: E402

SCRIPT = UTILS_DIR / "setcover_corpus.py"


def _write_case(
    corpus_root: Path,
    case_id: str,
    *,
    accept: bool = True,
    protocol: str = "dcqcn",
    per_checker: dict[str, list[str]] | None = None,
    coverage_mode: str = "checker_coverpoints",
    write_run_summary: bool = True,
    write_metadata: bool = True,
) -> None:
    per_checker = per_checker or {}
    union = sorted({pt for pts in per_checker.values() for pt in pts})
    qualified = sorted({f"{chk}::{pt}" for chk, pts in per_checker.items() for pt in pts})
    bucket = "accepted" if accept else "rejected"
    case_dir = corpus_root / bucket / case_id
    case_dir.mkdir(parents=True, exist_ok=True)
    (case_dir / "config.toml").write_text(
        f'duration = 0.001\nlog_path = "{case_dir / "logs"}"\n', encoding="utf-8"
    )

    summary_path = case_dir / "run_summary.json"
    if write_run_summary:
        checker_results = [
            {
                "checker": chk,
                "argv": [chk, str(case_dir / "logs" / f"{chk}.csv")],
                "status": "accept" if accept else "reject",
                "exit_code": 0 if accept else 1,
                "stdout": "ACCEPT\n" if accept else "",
                "stderr": "" if accept else "REJECT\n",
                "runtime_ms": 1.0,
                "coverage_path": str(case_dir / "logs" / "coverage" / f"{chk}_coverage.json"),
                "coverage": sorted(set(pts)),
            }
            for chk, pts in sorted(per_checker.items())
        ]
        summary = {
            "version": 1,
            "mode": "simulate-and-check",
            "config_path": str(case_dir / "config.toml"),
            "log_path": str(case_dir / "logs"),
            "determinism": "ok",
            "days": "ok",
            "days_error": None,
            "trace_discovery": {"mode": "manifest", "traces": ["dcqcn_events.csv"]},
            "checker_results": checker_results,
            "coverage": {
                "union": union,
                "per_checker": {
                    chk: sorted(set(pts))
                    for chk, pts in sorted(per_checker.items())
                    if pts
                },
            },
            "accept": accept,
        }
        summary_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    if write_metadata:
        metadata_dir = corpus_root / "metadata"
        metadata_dir.mkdir(parents=True, exist_ok=True)
        meta = {
            "version": 1,
            "case_id": case_id,
            "created_at_unix_s": 1700000000,
            "parent": {"kind": "seed", "id": "seed_a", "path": "seeds/seed_a.toml"},
            "paths": {
                "case_dir": str(case_dir),
                "config": str(case_dir / "config.toml"),
                "log_dir": str(case_dir / "logs"),
                "run_summary": str(summary_path),
            },
            "mutations": [],
            "result": {
                "accept": accept,
                "days_status": "ok",
                "days_error": None,
                "trace_discovery_mode": "manifest",
                "traces": ["dcqcn_events.csv"],
            },
            "coverage": {
                "mode": coverage_mode,
                "observed": qualified if coverage_mode == "checker_coverpoints" else union,
                "novelty": "new" if accept else "unknown",
            },
            "campaign": {
                "protocol": protocol,
                "goal_coverpoints": [],
                "max_calibration_iters": 0,
                "seed_filter": [],
                "rng_seed": 1,
                "use_trace_signature": coverage_mode == "trace_signature",
            },
        }
        (metadata_dir / f"{case_id}.json").write_text(
            json.dumps(meta, indent=2), encoding="utf-8"
        )


class SetCoverCorpusTests(unittest.TestCase):
    def test_handmade_greedy_cover_is_minimal_and_permutation_invariant(self) -> None:
        cases = [
            sc.AcceptedCase("case_01", frozenset({"a", "b", "c"})),
            sc.AcceptedCase("case_02", frozenset({"a", "b"})),
            sc.AcceptedCase("case_03", frozenset({"d", "e"})),
            sc.AcceptedCase("case_04", frozenset({"c", "d"})),
            sc.AcceptedCase("case_05", frozenset({"d", "e"})),
        ]

        expected_ids = ["case_01", "case_03"]
        expected_gains = [3, 2]

        for perm in itertools.permutations(cases):
            steps, universe = sc.greedy_set_cover(perm)
            self.assertEqual(universe, {"a", "b", "c", "d", "e"})
            self.assertEqual([s.case_id for s in steps], expected_ids)
            self.assertEqual([s.gain for s in steps], expected_gains)
            covered = set().union(*(s.new_coverpoints for s in steps))
            self.assertEqual(covered, universe)

    def test_reproduces_legacy_97_to_1_paper_format(self) -> None:
        catalog_cps = [
            "alpha_above_0p1",
            "alpha_below_0p1",
            "alpha_updated_nontrivial",
            "cnp_apply",
            "cnp_ignored_due_to_interval",
            "rate_clamped_max",
            "rate_clamped_min",
            "timer_with_cnp_seen",
            "timer_without_cnp_seen",
        ]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            corpus = root / "dcqcn_growth"
            for idx in range(96):
                _write_case(
                    corpus,
                    f"1769921980000000000_{idx:02d}",
                    accept=True,
                    protocol="dcqcn",
                    per_checker={
                        "dcqcn_check": catalog_cps[: (idx % 8) + 1],
                        "aqm_check": ["ecn_threshold_pass", "ecn_threshold_mark"],
                    },
                )
            winner = "1769921981547928000_82"
            _write_case(
                corpus,
                winner,
                accept=True,
                protocol="dcqcn",
                per_checker={
                    "dcqcn_check": catalog_cps,
                    "aqm_check": ["ecn_threshold_pass"],
                },
            )
            for idx in range(3):
                _write_case(
                    corpus,
                    f"1769921990000000000_rej_{idx}",
                    accept=False,
                    protocol="dcqcn",
                    per_checker={"dcqcn_check": catalog_cps},
                )
            # Reserved metadata files must be ignored cleanly.
            (corpus / "metadata" / "seeds_index.json").write_text(
                json.dumps({"version": 1, "seeds": []}), encoding="utf-8"
            )
            (corpus / "metadata" / "global_coverage.json").write_text(
                json.dumps({"version": 1, "observed": catalog_cps}), encoding="utf-8"
            )

            catalog_path = root / "coverpoint_catalogs.json"
            catalog_path.write_text(json.dumps({"dcqcn": catalog_cps}), encoding="utf-8")

            summary_csv = root / "testgen_setcover_summary.csv"
            chosen_json = root / "chosen_ids.json"
            macros_tex = root / "testgen_setcover_macros.tex"
            min_corpus = root / "minimal_corpus"

            proc = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    str(corpus),
                    "--run-id",
                    "dcqcn_growth",
                    "--protocol",
                    "dcqcn",
                    "--checker",
                    "dcqcn_check",
                    "--catalog",
                    str(catalog_path),
                    "--summary-csv",
                    str(summary_csv),
                    "--chosen-json",
                    str(chosen_json),
                    "--macros-tex",
                    str(macros_tex),
                    "--output-corpus",
                    str(min_corpus),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            out = json.loads(proc.stdout)
            self.assertEqual(out["accepted"], 97)
            self.assertEqual(out["selected"], 1)
            self.assertEqual(out["reduction_x"], 97)
            self.assertEqual(out["reduction"], "97 \u2192 1")
            self.assertEqual(out["coverpoints_defined"], 9)
            self.assertEqual(out["coverpoints_union"], 9)
            self.assertEqual(out["chosen_case_ids"], [winner])

            self.assertEqual(
                summary_csv.read_text(encoding="utf-8"),
                "run_id,protocol,checker,accepted,selected,reduction_x,"
                "coverpoints_defined,coverpoints_union\n"
                "dcqcn_growth,dcqcn,dcqcn_check,97,1,97,9,9\n",
            )
            self.assertEqual(
                json.loads(chosen_json.read_text(encoding="utf-8")),
                {"run_id": "dcqcn_growth", "chosen_case_ids": [winner]},
            )
            self.assertEqual(
                macros_tex.read_text(encoding="utf-8"),
                "\\newcommand{\\DcqcnSetCoverAccepted}{97}\n"
                "\\newcommand{\\DcqcnSetCoverSelected}{1}\n"
                "\\newcommand{\\DcqcnSetCoverReduction}{97}\n",
            )

            # Materialized minimal corpus contains only the chosen case and full coverpoint union.
            materialized_cases = sorted(p.name for p in (min_corpus / "accepted").iterdir())
            self.assertEqual(materialized_cases, [winner])
            self.assertTrue((min_corpus / "accepted" / winner / "config.toml").is_file())
            self.assertTrue((min_corpus / "metadata" / f"{winner}.json").is_file())
            global_cov = json.loads(
                (min_corpus / "metadata" / "global_coverage.json").read_text(encoding="utf-8")
            )
            self.assertEqual(
                global_cov,
                {"version": 1, "observed": [f"dcqcn_check::{pt}" for pt in sorted(catalog_cps)]},
            )
            rebased_meta = json.loads(
                (min_corpus / "metadata" / f"{winner}.json").read_text(encoding="utf-8")
            )
            dest_case = (min_corpus / "accepted" / winner).resolve()
            self.assertEqual(rebased_meta["paths"]["case_dir"], str(dest_case))
            self.assertEqual(rebased_meta["paths"]["config"], str(dest_case / "config.toml"))
            self.assertEqual(rebased_meta["paths"]["log_dir"], str(dest_case / "logs"))
            self.assertEqual(
                rebased_meta["paths"]["run_summary"], str(dest_case / "run_summary.json")
            )

    def test_checker_filtering_days_colon_ids_and_trace_signature_exclusion(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            corpus = Path(td) / "days_mixed"
            _write_case(
                corpus,
                "case_a",
                protocol="dcqcn",
                per_checker={
                    "days_dcqcn_check:trace": ["first_feedback_arm", "decrease_cut"],
                    "days_aqm_check": ["below_kmin", "inside_ramp_mark"],
                },
            )
            _write_case(
                corpus,
                "case_b",
                protocol="dcqcn",
                per_checker={
                    "days_dcqcn_check:trace": ["rate_clamped_min"],
                    "days_aqm_check": ["below_kmin"],
                },
            )
            _write_case(
                corpus,
                "case_c_pfc_only",
                protocol="pfc",
                per_checker={"days_mechanisms_check:pfc": ["pause_assert", "resume_assert"]},
            )
            _write_case(
                corpus,
                "case_d_sig",
                protocol="dcqcn",
                per_checker={"days_dcqcn_check:trace": ["trace_kind_hash:dcqcn_events.csv:deadbeef"]},
                coverage_mode="trace_signature",
            )

            dcqcn_res, _ = sc.run_setcover(corpus, checker="days_dcqcn_check:trace")
            self.assertEqual(dcqcn_res.accepted, 2)
            self.assertEqual(dcqcn_res.selected, 2)
            self.assertEqual(dcqcn_res.chosen_case_ids, ["case_a", "case_b"])
            self.assertEqual(
                dcqcn_res.covered_coverpoints,
                (
                    "days_dcqcn_check:trace::decrease_cut",
                    "days_dcqcn_check:trace::first_feedback_arm",
                    "days_dcqcn_check:trace::rate_clamped_min",
                ),
            )

            pfc_res, _ = sc.run_setcover(corpus, checker="days_mechanisms_check:pfc")
            self.assertEqual(pfc_res.accepted, 1)
            self.assertEqual(pfc_res.selected, 1)
            self.assertEqual(pfc_res.chosen_case_ids, ["case_c_pfc_only"])

    def test_metadata_only_and_standalone_json_and_empty_corpus(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)

            # Metadata-only corpus (no accepted/*/run_summary.json).
            meta_corpus = root / "meta_only"
            _write_case(
                meta_corpus,
                "m1",
                protocol="sp",
                per_checker={"days_sp_check": ["enqueue", "depart"]},
                write_run_summary=False,
            )
            _write_case(
                meta_corpus,
                "m2",
                protocol="sp",
                per_checker={"days_sp_check": ["enqueue", "pfc_control"]},
                write_run_summary=False,
            )
            _write_case(
                meta_corpus,
                "m3_rej",
                accept=False,
                protocol="sp",
                per_checker={"days_sp_check": ["never_counted"]},
                write_run_summary=False,
            )
            res, _ = sc.run_setcover(meta_corpus)
            self.assertEqual(res.protocol, "sp")
            self.assertEqual(res.accepted, 2)
            self.assertEqual(res.selected, 2)
            self.assertEqual(res.chosen_case_ids, ["m1", "m2"])
            with self.assertRaises(ValueError):
                sc.run_setcover(meta_corpus, checker="days_sp_check")

            # Standalone JSON summary.
            summary_json = root / "handmade.json"
            summary_json.write_text(
                json.dumps(
                    {
                        "run_id": "mini",
                        "protocol": "wrr",
                        "checker": "days_mechanisms_check:wrr",
                        "catalog": ["cp1", "cp2", "cp3", "cp4"],
                        "cases": {
                            "z": ["cp1", "cp2"],
                            "a": ["cp1", "cp2"],
                            "m": ["cp2", "cp3"],
                            "skip": {"accept": False, "coverpoints": ["cp4"]},
                        },
                    }
                ),
                encoding="utf-8",
            )
            res_json, _ = sc.run_setcover(summary_json)
            self.assertEqual(res_json.accepted, 3)
            self.assertEqual(res_json.selected, 2)
            self.assertEqual(res_json.reduction_x, 1.5)
            self.assertEqual(res_json.coverpoints_defined, 4)
            self.assertEqual(res_json.coverpoints_union, 3)
            self.assertEqual(res_json.chosen_case_ids, ["a", "m"])
            self.assertIn("3 \u2192 2 (1.5\u00d7)", sc.render_text_report(res_json))

            # Empty corpus directory.
            empty_corpus = root / "empty"
            (empty_corpus / "accepted").mkdir(parents=True)
            res_empty, _ = sc.run_setcover(empty_corpus)
            self.assertEqual(res_empty.accepted, 0)
            self.assertEqual(res_empty.selected, 0)
            self.assertEqual(res_empty.reduction_x, 0)
            self.assertEqual(res_empty.chosen_case_ids, [])

    def test_append_csv_and_nonempty_output_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            f1 = root / "c1.json"
            f2 = root / "c2.json"
            f1.write_text(
                json.dumps({"run_id": "r1", "protocol": "drr", "checker": "days_mechanisms_check:drr", "cases": {"a": ["x", "y"], "b": ["x"]}}),
                encoding="utf-8",
            )
            f2.write_text(
                json.dumps({"run_id": "r2", "protocol": "wrr", "checker": "days_mechanisms_check:wrr", "cases": {"a": ["p"]}}),
                encoding="utf-8",
            )
            csv_out = root / "combined.csv"
            with (
                contextlib.redirect_stdout(io.StringIO()) as out1,
                contextlib.redirect_stderr(io.StringIO()),
            ):
                rc1 = sc.main([str(f1), "--summary-csv", str(csv_out), "--format", "csv"])
            self.assertEqual(rc1, 0)
            self.assertIn("r1,drr,days_mechanisms_check:drr,2,1,2,,2", out1.getvalue())

            with (
                contextlib.redirect_stdout(io.StringIO()) as out2,
                contextlib.redirect_stderr(io.StringIO()),
            ):
                rc2 = sc.main(
                    [str(f2), "--summary-csv", str(csv_out), "--append-csv", "--format", "text"]
                )
            self.assertEqual(rc2, 0)
            self.assertIn("1 \u2192 1 (1\u00d7)", out2.getvalue())

            lines = csv_out.read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(lines), 3)
            self.assertTrue(lines[1].startswith("r1,drr,days_mechanisms_check:drr,2,1,2,,2"))
            self.assertTrue(lines[2].startswith("r2,wrr,days_mechanisms_check:wrr,1,1,1,,1"))

            nonempty = root / "nonempty"
            nonempty.mkdir()
            (nonempty / "stale.txt").write_text("stale", encoding="utf-8")
            with (
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()) as err,
            ):
                rc_err = sc.main([str(f1), "--output-corpus", str(nonempty)])
            self.assertEqual(rc_err, 2)
            self.assertIn("must be empty", err.getvalue())

    def test_cross_checker_identity_preserves_shared_names_and_rebases_paths(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            full_corpus = root / "full"
            small_corpus = root / "small"

            _write_case(
                full_corpus,
                "case_0",
                protocol="drr",
                per_checker={
                    "days_mechanisms_check:drr": ["class_count_ge_2", "multi_class_eligible", "scan_steps_zero"],
                },
            )
            _write_case(
                full_corpus,
                "case_1",
                protocol="wrr",
                per_checker={
                    "days_mechanisms_check:wrr": ["class_count_ge_2", "stay_on_cursor"],
                },
            )
            # Only case_2 covers WRR's multi_class_eligible (same bare name as DRR).
            _write_case(
                full_corpus,
                "case_2",
                protocol="wrr",
                per_checker={
                    "days_mechanisms_check:wrr": ["class_count_ge_2", "multi_class_eligible", "stay_on_cursor"],
                },
            )

            res, cases_by_id = sc.run_setcover(full_corpus)
            self.assertEqual(res.accepted, 3)
            self.assertEqual(res.coverpoints_union, 6)
            self.assertEqual(res.chosen_case_ids, ["case_0", "case_2"])
            self.assertIn("days_mechanisms_check:drr::multi_class_eligible", res.covered_coverpoints)
            self.assertIn("days_mechanisms_check:wrr::multi_class_eligible", res.covered_coverpoints)
            self.assertIn("days_mechanisms_check:drr::class_count_ge_2", res.covered_coverpoints)
            self.assertIn("days_mechanisms_check:wrr::class_count_ge_2", res.covered_coverpoints)

            sc.write_minimal_corpus(small_corpus, res, cases_by_id)
            for cid in res.chosen_case_ids:
                dest_case = (small_corpus / "accepted" / cid).resolve()
                meta = json.loads(
                    (small_corpus / "metadata" / f"{cid}.json").read_text(encoding="utf-8")
                )
                self.assertEqual(meta["paths"]["case_dir"], str(dest_case))
                self.assertEqual(meta["paths"]["config"], str(dest_case / "config.toml"))
                self.assertEqual(meta["paths"]["log_dir"], str(dest_case / "logs"))
                self.assertEqual(meta["paths"]["run_summary"], str(dest_case / "run_summary.json"))

                summary = json.loads((dest_case / "run_summary.json").read_text(encoding="utf-8"))
                self.assertEqual(summary["config_path"], str(dest_case / "config.toml"))
                self.assertEqual(summary["log_path"], str(dest_case / "logs"))
                self.assertTrue(
                    summary["checker_results"][0]["coverage_path"].startswith(str(dest_case / "logs"))
                )
                self.assertTrue(
                    summary["checker_results"][0]["argv"][1].startswith(str(dest_case / "logs"))
                )
                cfg_text = (dest_case / "config.toml").read_text(encoding="utf-8")
                self.assertIn(str(dest_case / "logs"), cfg_text)


if __name__ == "__main__":
    unittest.main()
