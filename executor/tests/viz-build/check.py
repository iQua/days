"""CI reproduction. From the Days root, python3 -B executor/tests/viz-build/check.py."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
EXAMPLE = "split_check"


def run(*cmd, **kwargs):
    return subprocess.run(cmd, check=True, **kwargs)


def copy_sources(root):
    for path in subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0"):
        if path and (ROOT / path).is_file():
            (root / path).parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT / path, root / path)
    (root / "examples").mkdir(exist_ok=True)
    shutil.copyfile(Path(__file__).with_name("consumer.rs"), root / f"examples/{EXAMPLE}.rs")


def libraries(file):
    result = {}
    for line in file.read_text().splitlines():
        item = json.loads(line)
        if item["reason"] != "compiler-artifact" or item["target"]["kind"] != ["lib"]:
            continue
        name = item["target"]["name"]
        if name in ("days", "days_executor"):
            result[name], = (Path(p) for p in item["filenames"] if p.endswith(".rlib"))
    assert len(result) == 2
    return result


def seed_stale_split(root, env, libs):
    # Recreate the old helper's second call. Use the competing ordinary
    # archives with this checkout's observed graph in the public target.
    flags = ["--cfg", "days_viz_split", "--check-cfg=cfg(days_viz_split)"]
    for name, alias in [("days", "ordinary_days"), ("days_executor", "ordinary_executor")]:
        lib = libs[name]
        flags.extend(["--extern", f"{alias}={lib}", "-L", f"dependency={lib.parent}"])
    run("cargo", "rustc", "--release", "--locked", "-p", "days", "--example", EXAMPLE,
        "--features", "days-executor/viz", "--", *flags, cwd=root, env=env)


def main():
    with tempfile.TemporaryDirectory(prefix="viz-ci-") as d:
        tmp = Path(d).resolve()
        root, other, target = tmp / "app", tmp / "competitor", tmp / "shared"
        copy_sources(root)
        shutil.copytree(root, other)
        # Simulate a second checkout changing a hot routine. Same package IDs,
        # same feature list, same target directory and a real competing Cargo build.
        cpu = other / "executor/src/cpu.rs"
        old = cpu.read_text()
        anchor = "        let round_started = measure_lp_wall.then(Instant::now);"
        assert anchor in old
        cpu.write_text(old.replace(anchor, "        std::hint::black_box(round);\n" + anchor, 1))
        wrapper = tmp / "cargo"
        real = shutil.which("cargo")
        wrapper.write_text(f"""#!/bin/sh
set -eu
if [ "$1" = build ] && [ -e "{tmp}/swap" ]; then
    "{real}" "$@" >"{tmp}/ordinary.json"
    cat "{tmp}/ordinary.json"
    cp "$CARGO_TARGET_DIR/release/examples/{EXAMPLE}" "{tmp}/Out"
    cd "{other}"
    touch executor/src/lib.rs src/lib.rs
    unset CARGO_BUILD_BUILD_DIR RUSTC_WRAPPER DAYS_VIZ_PHASE
    CARGO_TARGET_DIR="{target}" "{real}" "$@" >"{tmp}/competing.json"
    cp "{target}/release/examples/{EXAMPLE}" "{tmp}/wrong"
    exit 0
fi
exec "{real}" "$@"
""")
        wrapper.chmod(0o755)
        env = dict(os.environ, CARGO_TARGET_DIR=str(target),
                   PATH=str(tmp) + os.pathsep + os.environ["PATH"])
        helper = [sys.executable, "-B", "executor/build-viz.py"]
        cmd = [*helper, "--example", EXAMPLE]
        binary = target / "release/examples" / EXAMPLE
        verified = tmp / "verified"
        (tmp / "swap").touch()
        run(*cmd, "--evidence", verified, cwd=root, env=env)
        (tmp / "swap").unlink()

        original = libraries(tmp / "ordinary.json")
        stale = libraries(tmp / "competing.json")
        assert all(not p.is_relative_to(target) for p in original.values())
        assert all(p.is_relative_to(target) for p in stale.values())
        copies = list(verified.glob("lib*.rlib"))
        assert len(copies) == 2
        for path in copies:
            assert not path.stat().st_mode & 0o222
            assert path.stem.endswith(hashlib.sha256(path.read_bytes()).hexdigest())
        out = tmp / "Out"
        expected = out.read_bytes()
        assert (verified / "Out").read_bytes() == expected != (tmp / "wrong").read_bytes()
        print("PASS private swap, Out sha256", hashlib.sha256(expected).hexdigest(), flush=True)
        first = binary.read_bytes()
        archive = verified / "Out.rlib"
        run(sys.executable, "-B", "executor/tests/test_viz_guard.py", out, binary, archive, cwd=root)

        # A real stale split must fail against Out. Keep its entire cache
        # except the two ordinary build directories, then retry the helper.
        seed_stale_split(root, env, stale)
        assert first != binary.read_bytes()
        check = [sys.executable, "-B", "executor/viz_guard.py", out, binary, archive, archive]
        skew = subprocess.run(check, cwd=root, stdout=subprocess.PIPE, text=True)
        print(skew.stdout, flush=True)
        assert skew.returncode and "FAIL" in skew.stdout, "hot-code skew escaped verification"
        for lib in stale.values():
            if lib.parent.name == "out":
                shutil.rmtree(lib.parent.parent)
            else:
                lib.unlink()
        run(*cmd, cwd=root, env=env)
        assert first == binary.read_bytes(), "partial cache changed the verified split executable"
        print("PASS partial-cache recovery", flush=True)

        for flags in ({"RUSTFLAGS": '--cfg feature="viz"'},
                      {"CARGO_ENCODED_RUSTFLAGS": '--cfg\x1ffeature="viz"'},
                      {"CARGO_BUILD_RUSTFLAGS": '--cfg=days_viz_split'}):
            failure = subprocess.run(cmd, cwd=root, env={**env, **flags}, capture_output=True, text=True)
            assert failure.returncode and "RUSTFLAGS" in failure.stderr, failure.stderr[-500:]
        config = root / ".cargo/config.toml"
        saved = config.read_text()
        config.write_text(saved + """
[build]
rustflags = ['--cfg', 'feature="viz"']
""")
        failure = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True)
        assert failure.returncode and "conflicting effective cfg" in failure.stderr, failure.stderr[-500:]
        config.write_text(saved)
        failure = subprocess.run([*helper, "--bin", "days"], cwd=root, env=env)
        assert failure.returncode, "unadapted CLI accepted"
        print("PASS swap, partial cache, effective cfg and unadapted consumer")


if __name__ == "__main__":
    main()
