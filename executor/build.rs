use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};

#[path = "src/kernel_modules.rs"]
#[allow(dead_code)]
mod kernel_modules;

fn main() {
    println!("cargo:rerun-if-env-changed=NVCC");
    println!("cargo:rerun-if-changed=src/kernel_modules.rs");
    println!("cargo:rerun-if-changed=src/cuda_kernels.cu");
    println!("cargo:rerun-if-changed=src/cuda_round_body.inc");
    println!("cargo:rerun-if-changed=src/cuda_round_lps_per_warp.inc");
    println!("cargo:rerun-if-changed=src/cuda_exchange_merge_body.inc");
    println!("cargo:rerun-if-changed=src/kernels");

    if env::var_os("CARGO_FEATURE_METAL").is_some() {
        assemble_metal(&["SACK"], "metal_sack.metal");
        assemble_metal(&["SACK", "BBR"], "metal_bbr.metal");
        assemble_metal(&["NSCC", "ADAPTIVE"], "metal_adaptive.metal");
        assemble_metal(&["SACK", "ADAPTIVE"], "metal_adaptive_sack.metal");
        assemble_metal(&["PLB"], "metal_plb.metal");
        assemble_metal(&["PLB", "FALCON"], "metal_falcon.metal");
        let nscc = assemble_metal(&["NSCC"], "metal_nscc.metal");
        let source = assemble_metal(&[], "metal_kernels.metal");
        if env::var_os("CARGO_FEATURE_VIZ").is_some() {
            assemble_observed_metal(source, "observed_metal_kernels.metal");
            assemble_observed_metal(nscc, "observed_metal_nscc.metal");
        }
    }

    if env::var_os("CARGO_FEATURE_CUDA").is_none() {
        return;
    }

    let out_dir = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo provides OUT_DIR"));
    // Each CUDA module includes the shared kernels and one round kernel. `kernel_modules.rs` lists
    // the modules, and `cuda.rs` embeds the files in that order.
    let modules = kernel_modules::KERNEL_MODULES
        .map(|(flags, name)| (flags, out_dir.join(format!("{name}.fatbin"))));
    let embedded = modules
        .iter()
        .map(|(_, output)| format!("include_bytes!({output:?}),\n"))
        .collect::<String>();
    fs::write(out_dir.join("fatbins.rs"), format!("[{embedded}]"))
        .expect("the list of the CUDA modules must be written");
    if env::var_os("CARGO_FEATURE_CUDA_PLANNER_TEST").is_some()
        && env::var_os("CARGO_FEATURE_CUDA_TEST_HOOKS").is_none()
    {
        // The planner equality surface constructs host plans only. Keep it runnable on hosts
        // without nvcc while ensuring full CUDA test-hook and all-feature builds compile kernels.
        for (_, output) in &modules {
            fs::write(output, []).expect("host-only CUDA planner placeholder must be written");
        }
        return;
    }

    let nvcc = env::var_os("NVCC").unwrap_or_else(|| OsString::from("nvcc"));
    let version = Command::new(&nvcc)
        .arg("--version")
        .output()
        .unwrap_or_else(|error| {
            panic!(
                "the `cuda` feature requires nvcc, but `{}` could not be executed: {error}. \
             Install the CUDA toolkit and put nvcc on PATH (or set NVCC), or build without \
             `--features cuda`",
                nvcc.to_string_lossy()
            )
        });
    require_success(&nvcc, "version check", version);

    let manifest_dir = PathBuf::from(
        env::var_os("CARGO_MANIFEST_DIR").expect("Cargo provides CARGO_MANIFEST_DIR"),
    );
    let source = manifest_dir.join("src/cuda_kernels.cu");
    // Only test builds audit the exchange merge.
    let hook_defines: &[&str] = if env::var_os("CARGO_FEATURE_CUDA_TEST_HOOKS").is_some() {
        &["-DDAYS_MERGE_AUDIT=1"]
    } else {
        &[]
    };
    // The compiles are independent: run them concurrently and wait for all of them.
    let mut numbers = 0..;
    let compiling = modules.map(|(flags, output)| {
        let module = numbers.next().expect("module numbers do not end");
        let child = Command::new(&nvcc)
            .arg("-std=c++17")
            .arg("-O3")
            .arg("-fatbin")
            .arg("-lineinfo")
            .arg("--diag-suppress=177")
            .arg(format!("-DDAYS_ROUND_MODULE={module}"))
            .args(kernel_modules::module_macros(flags).map(|name| format!("-D{name}=1")))
            .args(hook_defines)
            .arg("--generate-code=arch=compute_121,code=sm_121")
            .arg("--generate-code=arch=compute_90,code=sm_90")
            .arg("--generate-code=arch=compute_89,code=sm_89")
            .arg("--generate-code=arch=compute_86,code=sm_86")
            .arg("-o")
            .arg(&output)
            .arg(&source)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap_or_else(|error| {
                panic!(
                    "the `cuda` feature found nvcc at `{}`, but failed to execute it: {error}",
                    nvcc.to_string_lossy()
                )
            });
        (module, child)
    });
    for (module, child) in compiling {
        let compiled = child.wait_with_output().unwrap_or_else(|error| {
            panic!("nvcc for round module {module} could not be awaited: {error}",)
        });
        require_success(
            &nvcc,
            &format!("sm_121 + sm_90 + sm_89 + sm_86 fatbin compilation of round module {module}"),
            compiled,
        );
    }
}

fn require_success(nvcc: &OsString, operation: &str, output: Output) {
    if output.status.success() {
        return;
    }
    panic!(
        "the `cuda` feature requires a CUDA 13 nvcc capable of compiling sm_121, sm_90, sm_89 and \
         sm_86; `{}` failed during {operation} with status {}.\nstdout:\n{}\nstderr:\n{}",
        nvcc.to_string_lossy(),
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Writes the Metal source with the text of `src/kernels` in place of its includes, because Metal
/// compiles a string and finds no files. Both kernels include each of these texts. `with` names the
/// mechanisms of the library among those whose guarded text the other libraries leave out.
fn assemble_metal(with: &[&str], output: &str) -> String {
    println!("cargo:rerun-if-changed=src/metal_kernels.metal");
    let source = PathBuf::from(
        env::var_os("CARGO_MANIFEST_DIR").expect("Cargo provides CARGO_MANIFEST_DIR"),
    )
    .join("src");
    let read = |name: &str| {
        let text = fs::read_to_string(source.join(name))
            .unwrap_or_else(|error| panic!("failed to read src/{name}: {error}"));
        // Keep the source of earlier libraries byte-identical, including the original
        // guarded arithmetic of the newer mechanisms. Only the new call sites have to drop out.
        if matches!(
            name,
            "kernels/plb.inc"
                | "kernels/nscc.inc"
                | "kernels/falcon.inc"
                | "kernels/bbr.inc"
                | "kernels/adaptive.inc"
        ) {
            return text;
        }
        let mut text = ["FALCON", "BBR", "ADAPTIVE"]
            .into_iter()
            .filter(|name| !with.contains(name))
            .fold(text, |text, name| without(name, &text));
        if !with.contains(&"ADAPTIVE") {
            // The values of these macros if a switch process has one port, as in the CUDA source.
            for (name, value) in [
                ("QUEUE_ROW(node)", "node"),
                (
                    "PFC_PORT_ROW(node)",
                    "pfc_queue_row(node, params, scheduler_state)",
                ),
                ("HIGH_ROWS", "params[P_NODE_COUNT]"),
                ("SPRAY_ECHO", "(PK_SPRAY_VALID | PK_SPRAY_MASK)"),
                ("PROCESS_BASE", "node_base"),
            ] {
                text = text.replace(name, value);
            }
        }
        let mut depth = 0;
        let source = text
            .split_inclusive('\n')
            .filter(|line| {
                let directive = line.trim();
                if depth == 0 {
                    let guard = directive
                        .strip_prefix("#if DAYS_")
                        .or_else(|| directive.strip_prefix("#ifndef DAYS_"));
                    let omit = |name| guard == Some(name) && !with.contains(&name);
                    if !["PLB", "NSCC", "SACK"].into_iter().any(omit) {
                        return true;
                    }
                    depth = 1;
                } else if directive.starts_with("#if") {
                    depth += 1;
                } else if directive.starts_with("#endif") {
                    depth -= 1;
                }
                false
            })
            .collect();
        assert_eq!(depth, 0, "unclosed mechanism guard in {name}");
        source
    };
    let mut assembled = String::new();
    for line in read("metal_kernels.metal").split_inclusive('\n') {
        let included = line
            .strip_prefix("#include \"")
            .and_then(|rest| rest.strip_suffix("\"\n"));
        match included {
            Some(name) => assembled.push_str(&read(name)),
            None => assembled.push_str(line),
        }
    }
    let out_dir = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo provides OUT_DIR"));
    fs::write(out_dir.join(output), &assembled).expect("Metal shader source must be written");
    assembled
}

/// The text as the preprocessor leaves it if `DAYS_` with this name is zero.
fn without(name: &str, text: &str) -> String {
    let guards = [format!("#if DAYS_{name}"), format!("#ifndef DAYS_{name}")];
    let other = format!(" || DAYS_{name}");
    // The open conditionals. Those of the mechanism say whether their present branch stays.
    let mut open: Vec<Option<bool>> = Vec::new();
    let mut rest = String::new();
    for line in text.split_inclusive('\n') {
        let directive = line.trim();
        if guards.iter().any(|guard| guard == directive) {
            open.push(Some(false));
            continue;
        }
        if directive.starts_with("#if") {
            open.push(None);
        } else if directive == "#else" {
            if let Some(Some(stays)) = open.last_mut() {
                *stays = true;
                continue;
            }
        } else if directive.starts_with("#endif") {
            if let Some(Some(_)) = open.pop() {
                continue;
            }
        }
        if !open.contains(&Some(false)) {
            rest.push_str(&line.replace(&other, ""));
        }
    }
    assert!(open.is_empty(), "unclosed conditional");
    rest
}

fn assemble_observed_metal(mut source: String, output: &str) {
    println!("cargo:rerun-if-changed=src/metal/viz.metal");
    println!("cargo:rerun-if-changed=src/metal/reduce.metal");
    let manifest_dir = PathBuf::from(
        env::var_os("CARGO_MANIFEST_DIR").expect("Cargo provides CARGO_MANIFEST_DIR"),
    );
    let read = |rel: &str| {
        fs::read_to_string(manifest_dir.join(rel))
            .unwrap_or_else(|e| panic!("failed to read {rel}: {e}"))
    };
    let viz = read("src/metal/viz.metal");
    let reduce = read("src/metal/reduce.metal");
    for (site, addition) in [
        (
            "[[gnu::noinline]]\ninline bool source_queue_insert(",
            viz.as_str(),
        ),
        (
            "bool control = DAYS_MECHANISMS && roce_control_kind(record[PK_KIND]);",
            "viz_enqueue(viz_owner(error, node, params), record[PK_SIZE]);",
        ),
        (
            "stream_state[batch] = written + 1;",
            "viz_owner(error, node, params).messages += 1;",
        ),
        (
            "remote_meta[base + 3] = index + 1;",
            "viz_owner(error, node, params).messages += 1;",
        ),
        (
            "frame[PK_META_2] = pause;",
            "viz_command(error, node, params, scheduler_state, ingress, pause);",
        ),
        (
            "copy_thread_to_device(selected, in_service, node);\n                if (!sender_next(",
            "viz_enqueue(viz_owner(error, node, params), selected[PK_SIZE]);",
        ),
        (
            "if (DAYS_MECHANISMS && resume_ingress != NONE && !emit_pfc_frame(",
            "viz_service(viz_owner(error, node, params), event[E_TIME], departure_time, selected[PK_SIZE]);",
        ),
        (
            "selected[PK_KIND] |= PK_ECN_FLAG;",
            "viz_owner(error, node, params).marks += 1;",
        ),
        (
            "event[PK_KIND] |= PK_ECN_FLAG;",
            "viz_owner(error, node, params).marks += 1;",
        ),
        (
            "queue_meta[queue_base + 4] = queued_bytes + event[PK_SIZE];",
            "viz_enqueue(viz_owner(error, node, params), event[PK_SIZE]);",
        ),
        (
            "uint pick = uint(load_fel_root(stream_state, params, node, time)",
            "viz_reset(lp_state, node, params, control);",
        ),
        ("kernel void days_round_finalize(", reduce.as_str()),
    ] {
        let index = unique_site(&source, site);
        source.insert_str(index, &format!("{addition}\n    "));
    }
    let start = unique_site(&source, "kernel void days_round_finalize(");
    let args = "const device ulong *lp_state [[buffer(18)]],\n    const device ulong *stream_state [[buffer(25)]],\n    uint lane [[thread_index_in_threadgroup]]";
    let index = start + unique_site(&source[start..], args);
    source.replace_range(
        index..index + "const ".len(),
        "const device ulong *scheduler [[buffer(27)]],\n    ",
    );
    // Every lane must reach the reduction barrier in `viz_finalize` before lane zero clears
    // `C_CONTINUATION`, even on the fast path.
    let early = "if (fast && lane != 0) {\n        return;\n    }\n    ";
    let early_index = start + unique_site(&source[start..], early);
    source.replace_range(early_index..early_index + early.len(), "");
    let fast_publish = "if (fast) {\n        control[C_CONTINUATION] = 0;\n        control[C_ROUNDS] += 1;\n        return;\n    }";
    let fast_index = start + unique_site(&source[start..], fast_publish);
    source.replace_range(
        fast_index..fast_index + fast_publish.len(),
        "threadgroup ulong2 partial[32];\n    viz_finalize(lp_state, params, control, scheduler, lane, partial);\n    if (fast) {\n        if (lane == 0) {\n            control[C_CONTINUATION] = 0;\n            control[C_ROUNDS] += 1;\n        }\n        return;\n    }",
    );
    if env::var_os("CARGO_FEATURE_METAL_TEST_HOOKS").is_some() {
        source.insert_str(
            0,
            "#define DAYS_DOMINANT_ARENA_HIGH_WATER 1\n#define DAYS_MERGE_AUDIT 1\n",
        );
    }
    let out_dir = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo provides OUT_DIR"));
    fs::write(out_dir.join(output), source).expect("observed Metal shader source must be written");
}

fn unique_site(source: &str, site: &str) -> usize {
    let mut matches = source.match_indices(site);
    match (matches.next(), matches.next()) {
        (Some((index, _)), None) => index,
        _ => panic!("observed Metal site missing or ambiguous: {site}"),
    }
}
