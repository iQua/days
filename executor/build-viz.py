"""Build, verify and atomically install a split Days application. See VIZ.md."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from viz_guard import guard


def build(profile, root, metal, observed=False, flags=()):
    # Both the final target and intermediate build tree must be private. Cargo
    # locks alone do not cover the interval between the two invocations.
    env = dict(os.environ, CARGO_TARGET_DIR=str(root), CARGO_BUILD_BUILD_DIR=str(root),
               RUSTC_WRAPPER=str(root.parent / "check-cfg"),
               DAYS_VIZ_PHASE="observed" if observed else "ordinary",
               DAYS_VIZ_BRIDGE_SRC=str(Path(__file__).resolve().with_name("viz_metal.rs")),
               DAYS_VIZ_METAL=str(int(metal)))
    cmd = ["cargo", "rustc" if observed else "build", *profile,
           "--message-format=json-render-diagnostics"]
    if metal:
        cmd += ["--features", "metal"]
    if observed:
        cmd += ["--features", "days-executor/viz", "--", *flags]
    output = subprocess.check_output(cmd, env=env)
    libs = {}
    executables = []
    for item in map(json.loads, output.splitlines()):
        if item["reason"] != "compiler-artifact":
            continue
        if item["executable"]:
            executables.append(Path(item["executable"]).resolve())
        name = item["target"]["name"]
        if item["target"]["kind"] == ["lib"] and name in ("days", "days_executor"):
            if (name in libs or ("metal" in item["features"]) != metal
                    or ("viz" in item["features"]) != (name == "days_executor" and observed)):
                raise ValueError(f"unexpected feature graph for {name}")
            libs[name], = (Path(p).resolve() for p in item["filenames"] if p.endswith(".rlib"))
    exe, = executables
    if set(libs) != {"days", "days_executor"} or not all(
        p.is_relative_to(root) for p in [exe, *libs.values()]
    ):
        raise ValueError("Cargo did not produce both libraries and the binary in private storage")
    return exe, libs


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def verify_selection(binary, metal):
    # The consumer must exercise its real entry branch and attest to the
    # selected crate's type identity after checking the result and feed.
    for mode, graph in [("Off", "ordinary"), ("Detail", "observed")]:
        output = subprocess.check_output(
            [binary, "configs/leanguard/tcp_reno.toml", mode],
            env=dict(os.environ, DAYS_VIZ_BUILD_CHECK="1", DAYS_VIZ_WORKERS="1"),
            # A cold native Metal compilation can exceed half an hour.
            input=mode + "\n", text=True, timeout=7200 if metal else 90,
        )
        if output.splitlines() != ["viz-graph=" + graph]:
            raise ValueError(f"{mode} did not select the {graph} graph")
        print(f"PASS {mode} selected {graph}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--bin")
    target.add_argument("--example")
    parser.add_argument("--metal", action="store_true", help="build and verify direct Metal on macOS")
    parser.add_argument("--evidence", type=Path, help="new directory for verified build inputs")
    args = parser.parse_args()
    if args.metal and sys.platform != "darwin":
        parser.error("--metal requires macOS")
    for key, value in os.environ.items():
        if value and (key == "RUSTFLAGS" or (key.startswith("CARGO_") and key.endswith("RUSTFLAGS"))
                      or key in ("RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER")):
            raise ValueError(f"unset {key} to build with the ordinary release configuration")

    consumer = ["--bin", args.bin] if args.bin else ["--example", args.example]
    profile = ["--release", "--locked", "-p", "days-sh", *consumer]
    destination = Path(os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
    with tempfile.TemporaryDirectory(prefix="days-viz-") as tmp:
        root = Path(tmp).resolve()
        # A direct interpreter preserves Cargo's dynamic-library search path
        # for the toolchain on macOS. /usr/bin/env would clear that path.
        wrapper = root / "check-cfg"
        check = Path(__file__).with_name("viz_rustc.py").read_text()
        wrapper.write_text(f"#!{sys.executable}\n{check}")
        wrapper.chmod(0o500)
        target_dir = root / "target"
        binary, ordinary = build(profile, target_dir, args.metal)
        out = root / "Out"
        shutil.copyfile(binary, out)
        out.chmod(0o555)
        out_hash = digest(out)
        bridge = root / "libviz_metal.rlib" if args.metal else None
        if bridge:
            bridge_hash = digest(bridge)
        frozen = root / "frozen"
        frozen.mkdir()
        if bridge and args.evidence:
            # Save the shader assembled by build.rs before the second build adds its own.
            shader, = target_dir.rglob("metal_kernels.metal")
            shutil.copy2(shader, frozen)
        flags = ["--cfg", "days_viz_split", "--check-cfg=cfg(days_viz_split)",
                 "-L", f"dependency={frozen}"]
        copies = {}
        for name, alias in [("days", "ordinary_days"), ("days_executor", "ordinary_executor")]:
            source = ordinary[name]
            path = frozen / f"lib{name}-{digest(source)}.rlib"
            shutil.copyfile(source, path)
            path.chmod(0o444)
            copies[name] = path
            flags += ["--extern", f"{alias}={path}"]
            print(f"ordinary {name} {path}", flush=True)

        linked, _ = build(profile, target_dir, args.metal, True, flags)
        for name, path in copies.items():
            if path.name != f"lib{name}-{digest(path)}.rlib" or digest(ordinary[name]) != digest(path):
                raise ValueError(f"{name} changed during link")
        if digest(out) != out_hash:
            raise ValueError("ordinary executable changed during link")
        linked_hash = digest(linked)
        if bridge and digest(bridge) != bridge_hash:
            raise ValueError("ordinary Metal entry changed during link")
        guard(out, linked, ordinary["days_executor"], copies["days_executor"], metal_bridge=bridge)
        verify_selection(linked, args.metal)
        if args.evidence:
            shutil.copytree(frozen, args.evidence)
            if bridge:
                shutil.copy2(bridge, args.evidence)
            shutil.copy2(out, args.evidence / "Out")
            shutil.copy2(ordinary["days_executor"], args.evidence / "Out.rlib")
        # Only publish after all checks. Never overwrite a hard-linked Cargo artifact.
        final = destination / linked.relative_to(target_dir)
        final.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=final.parent) as staging:
            staged = Path(staging) / final.name
            shutil.copy2(linked, staged)
            if digest(staged) != linked_hash:
                raise ValueError("split executable changed after linking")
            os.replace(staged, final)
        print(f"verified {final} {linked_hash}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"split verification failed: {error}")
