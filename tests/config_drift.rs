//! Checks that committed generated configs under `configs/` match their in-repo
//! generators byte for byte without writing into the source tree.
//!
//! Run with:
//! `cargo test --test config_drift -- --show-output`

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct GeneratorRun {
    script: &'static str,
    args: &'static [&'static str],
    committed_dir: &'static str,
    expected_outputs: &'static [&'static str],
    regenerate_hint: &'static str,
}

struct SkippedGenerator {
    generator: &'static str,
    reason: &'static str,
    files: &'static [&'static str],
}

const GENERATOR_RUNS: &[GeneratorRun] = &[
    GeneratorRun {
        script: "configs/benchmarks/evaluation/gen_gedes_native.py",
        args: &[],
        committed_dir: "configs/benchmarks/evaluation",
        expected_outputs: &["gedes_native_k32.toml"],
        regenerate_hint: "python3 configs/benchmarks/evaluation/gen_gedes_native.py",
    },
    GeneratorRun {
        script: "configs/benchmarks/evaluation/gen_rack_local.py",
        args: &[],
        committed_dir: "configs/benchmarks/evaluation",
        expected_outputs: &["rack_local_st.toml", "rack_local_mt.toml"],
        regenerate_hint: "python3 configs/benchmarks/evaluation/gen_rack_local.py",
    },
    GeneratorRun {
        script: "configs/benchmarks/evaluation/gen_tcp_wide.py",
        args: &[],
        committed_dir: "configs/benchmarks/evaluation",
        expected_outputs: &["tcp_reno_wide_k32_q200.toml", "tcp_reno_wide_k32_q256.toml"],
        regenerate_hint: "python3 configs/benchmarks/evaluation/gen_tcp_wide.py",
    },
    GeneratorRun {
        script: "configs/benchmarks/evaluation/gen_tcp_wide.py",
        args: &["--controller", "cubic"],
        committed_dir: "configs/benchmarks/evaluation",
        expected_outputs: &["tcp_cubic_wide_k32_q200.toml"],
        regenerate_hint: "python3 configs/benchmarks/evaluation/gen_tcp_wide.py --controller cubic",
    },
];

const SKIPPED_GENERATORS: &[SkippedGenerator] = &[
    SkippedGenerator {
        generator: "days-gpu/evidence/P15/device-impl/tooling/gen_hostpfc_bidir.py",
        reason: "generator script lives in separate days-gpu repository",
        files: &[
            "configs/host_pfc/host_pfc_bidir_drr.toml",
            "configs/host_pfc/host_pfc_bidir_wrr.toml",
        ],
    },
    SkippedGenerator {
        generator: "days-gpu/evidence/P15/hostpfc-impl/tooling/gen_hostpfc_incast_lossless.py",
        reason: "generator script lives in separate days-gpu repository",
        files: &["configs/host_pfc/host_pfc_incast_lossless.toml"],
    },
    SkippedGenerator {
        generator: "days-gpu/evidence/P15/hostpfc-impl/tooling/gen_hostpfc_multi_qp_tcp.py",
        reason: "generator script lives in separate days-gpu repository",
        files: &["configs/host_pfc/host_pfc_multi_qp_tcp.toml"],
    },
    SkippedGenerator {
        generator: "days-gpu/evidence/P16/dcqcn-impl/tooling/gen_hpcc_incast64.py",
        reason: "generator script lives in separate days-gpu repository",
        files: &["configs/roce/hpcc_incast64_dragonfly.toml"],
    },
    SkippedGenerator {
        generator: "days-gpu/evidence/P15/collectives-impl/tooling/gen_roce_collective_fixtures.py",
        reason: "generator script lives in separate days-gpu repository",
        files: &[
            "configs/roce/roce_allgather_lossless.toml",
            "configs/roce/roce_compute_dag.toml",
            "configs/roce/roce_ring_allreduce_lossless.toml",
            "configs/roce/roce_ring_lossy.toml",
            "configs/roce/roce_tcp_mixed_collectives.toml",
        ],
    },
    SkippedGenerator {
        generator: "days-gpu/evidence/P18/ackfix/tooling/gen_roce_collective_fixtures.py",
        reason: "generator script lives in separate days-gpu repository",
        files: &["configs/roce/roce_ring_release_paused.toml"],
    },
    SkippedGenerator {
        generator: "days-gpu/evidence/P17/nocc/tooling/gen_nocc_fixtures.py",
        reason: "generator script lives in separate days-gpu repository",
        files: &[
            "configs/roce_fixed_rate/roce_fixed_rate_gbn_lossy.toml",
            "configs/roce_fixed_rate/roce_fixed_rate_marked.toml",
            "configs/roce_fixed_rate/roce_fixed_rate_mixed.toml",
            "configs/roce_fixed_rate/roce_fixed_rate_pinned_marked.toml",
            "configs/roce_fixed_rate/roce_fixed_rate_pinned_unmarked.toml",
            "configs/roce_fixed_rate/roce_fixed_rate_ring_lossless.toml",
            "configs/roce_fixed_rate/roce_fixed_rate_unmarked.toml",
        ],
    },
    SkippedGenerator {
        generator: "days-gpu/tools/viz-ov/generate.py",
        reason: "generator script lives in separate days-gpu repository; abilene.toml also requires external Abilene.graphml",
        files: &["configs/viz/abilene.toml", "configs/viz/globe.toml"],
    },
    SkippedGenerator {
        generator: "GeDES published sweep (script.py --ft_k=32 --rng_seed=41)",
        reason: "external GeDES simulator output (frozen input to gen_gedes_native.py)",
        files: &["configs/benchmarks/evaluation/gedes_k32_seed41_flows.csv"],
    },
    SkippedGenerator {
        generator: "tests/tcp_wide_fixtures.rs::tcp_reno_q200_protocol_golden_vectors_match",
        reason: "frozen historical full-observation simulation golden CSV (ignored Rust test, not a generator script)",
        files: &["configs/benchmarks/evaluation/tcp_reno_wide_k32_q200_protocol_golden.csv"],
    },
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn normalize_rel(path: &Path) -> String {
    path.components()
        .map(|component| component.as_os_str().to_string_lossy())
        .collect::<Vec<_>>()
        .join("/")
}

fn collect_files(root: &Path) -> BTreeSet<PathBuf> {
    fn walk(base: &Path, current: &Path, out: &mut BTreeSet<PathBuf>) {
        let entries = fs::read_dir(current)
            .unwrap_or_else(|error| panic!("failed to read {}: {error}", current.display()));
        for entry in entries {
            let entry = entry
                .unwrap_or_else(|error| panic!("failed to inspect {}: {error}", current.display()));
            let path = entry.path();
            if path.is_dir() {
                walk(base, &path, out);
            } else if path.is_file() {
                let rel = path
                    .strip_prefix(base)
                    .expect("walked path must stay inside base")
                    .to_path_buf();
                out.insert(rel);
            }
        }
    }

    let mut files = BTreeSet::new();
    walk(root, root, &mut files);
    files
}

fn first_diff_summary(committed: &[u8], generated: &[u8]) -> String {
    let offset = committed
        .iter()
        .zip(generated.iter())
        .position(|(lhs, rhs)| lhs != rhs)
        .unwrap_or_else(|| committed.len().min(generated.len()));
    let line_number = committed[..offset].iter().filter(|&&b| b == b'\n').count() + 1;

    let line_detail = match (
        std::str::from_utf8(committed),
        std::str::from_utf8(generated),
    ) {
        (Ok(committed_text), Ok(generated_text)) => {
            let committed_line = committed_text
                .lines()
                .nth(line_number - 1)
                .unwrap_or("<EOF>");
            let generated_line = generated_text
                .lines()
                .nth(line_number - 1)
                .unwrap_or("<EOF>");
            format!(
                "\n  committed line {line_number}: {committed_line}\n  generated line {line_number}: {generated_line}"
            )
        }
        _ => String::new(),
    };

    format!(
        "committed {} B vs generated {} B; first difference at byte {offset} (line {line_number}){line_detail}",
        committed.len(),
        generated.len(),
    )
}

fn has_generated_header(path: &Path) -> bool {
    let Ok(text) = fs::read_to_string(path) else {
        return false;
    };
    let mut header_parts = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(comment) = trimmed.strip_prefix('#') {
            header_parts.push(comment.trim());
        } else if !trimmed.is_empty() {
            break;
        }
    }
    let header = header_parts.join(" ").to_ascii_lowercase();
    [
        "generated by",
        "generated file",
        "regenerate with",
        "do not edit",
    ]
    .iter()
    .any(|marker| header.contains(marker))
}

#[test]
fn generated_configs_match_their_generators() {
    let root = repo_root();
    let configs_dir = root.join("configs");
    let config_files = collect_files(&configs_dir);

    let mut failures = Vec::new();

    // 1. Every Python generator script under configs/ must be covered by GENERATOR_RUNS.
    let registered_scripts: BTreeSet<&str> = GENERATOR_RUNS.iter().map(|run| run.script).collect();
    for rel in &config_files {
        if rel.extension().and_then(|ext| ext.to_str()) == Some("py") {
            let repo_rel = format!("configs/{}", normalize_rel(rel));
            if !registered_scripts.contains(repo_rel.as_str()) {
                failures.push(format!(
                    "{repo_rel}: unregistered config generator script; add it to tests/config_drift.rs"
                ));
            }
        }
    }

    // 2. Run every in-repo generator into an isolated temp directory and compare every produced
    // file byte for byte with its committed copy.
    let temp_root = tempfile::tempdir().expect("temporary directory for config drift check");
    let mut checked_files = BTreeSet::new();

    for (index, run) in GENERATOR_RUNS.iter().enumerate() {
        let out_dir = temp_root.path().join(format!("run-{index}"));
        fs::create_dir_all(&out_dir).expect("create per-generator temp output directory");

        let output = Command::new("python3")
            .arg("-B")
            .arg(root.join(run.script))
            .args(run.args)
            .arg("--out-dir")
            .arg(&out_dir)
            .current_dir(&root)
            .output()
            .unwrap_or_else(|error| {
                panic!("python3 must be available to run {}: {error}", run.script)
            });

        if !output.status.success() {
            failures.push(format!(
                "{} failed ({}):\nstdout:\n{}\nstderr:\n{}",
                run.regenerate_hint,
                output.status,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
            ));
            continue;
        }

        let produced = collect_files(&out_dir);
        let expected: BTreeSet<PathBuf> = run.expected_outputs.iter().map(PathBuf::from).collect();

        for missing in expected.difference(&produced) {
            let committed_rel = format!("{}/{}", run.committed_dir, normalize_rel(missing));
            failures.push(format!(
                "{committed_rel}: expected generator output was not produced. Regenerate with: {}",
                run.regenerate_hint
            ));
        }

        for extra in produced.difference(&expected) {
            let committed_rel = format!("{}/{}", run.committed_dir, normalize_rel(extra));
            failures.push(format!(
                "{committed_rel}: generator produced unexpected file not listed in tests/config_drift.rs. Regenerate with: {}",
                run.regenerate_hint
            ));
        }

        let mut run_checked = 0usize;
        for rel in &produced {
            let committed_rel = format!("{}/{}", run.committed_dir, normalize_rel(rel));
            let generated_bytes = fs::read(out_dir.join(rel)).unwrap_or_else(|error| {
                panic!("failed to read generated {}: {error}", rel.display())
            });
            let committed_path = root.join(&committed_rel);
            match fs::read(&committed_path) {
                Ok(committed_bytes) => {
                    if committed_bytes != generated_bytes {
                        failures.push(format!(
                            "{committed_rel}: committed config drifted from generator: {}\n  Regenerate with: {}",
                            first_diff_summary(&committed_bytes, &generated_bytes),
                            run.regenerate_hint,
                        ));
                    }
                }
                Err(error) => {
                    failures.push(format!(
                        "{committed_rel}: failed to read committed file ({error}). Regenerate with: {}",
                        run.regenerate_hint,
                    ));
                }
            }
            assert!(
                checked_files.insert(committed_rel.clone()),
                "duplicate checked config entry: {committed_rel}"
            );
            run_checked += 1;
        }

        println!("checked: {} -> {run_checked} file(s)", run.regenerate_hint);
    }

    // 3. Account for generators whose scripts or inputs live outside this repository.
    let mut skipped_files = BTreeSet::new();
    for entry in SKIPPED_GENERATORS {
        println!(
            "skipped: external input: {} — {} ({} file(s))",
            entry.generator,
            entry.reason,
            entry.files.len()
        );
        for &file in entry.files {
            if !root.join(file).is_file() {
                failures.push(format!(
                    "{file}: listed as skipped in tests/config_drift.rs but does not exist"
                ));
            }
            assert!(
                !checked_files.contains(file),
                "{file} is both checked and skipped in tests/config_drift.rs"
            );
            assert!(
                skipped_files.insert(file.to_owned()),
                "duplicate skipped config entry: {file}"
            );
        }
    }

    // 4. Every generator-headed TOML or CSV under configs/ must be either checked or explicitly
    // skipped above.
    for rel in &config_files {
        let ext = rel.extension().and_then(|ext| ext.to_str());
        if !matches!(ext, Some("toml" | "csv")) {
            continue;
        }
        let repo_rel = format!("configs/{}", normalize_rel(rel));
        if has_generated_header(&root.join(&repo_rel))
            && !checked_files.contains(&repo_rel)
            && !skipped_files.contains(&repo_rel)
        {
            failures.push(format!(
                "{repo_rel}: generator-headed config is not covered by tests/config_drift.rs"
            ));
        }
    }

    assert!(
        failures.is_empty(),
        "config drift check failed:\n{}",
        failures.join("\n\n")
    );
}
