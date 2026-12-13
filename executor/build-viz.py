"""Link a Days CPU consumer with the original and observed executors.

Run from the workspace root. See VIZ.md for the entry-point contract.
"""
import argparse
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--bin")
    target.add_argument("--example")
    args = parser.parse_args()
    consumer = ["--bin", args.bin] if args.bin else ["--example", args.example]
    profile = ["--release", "--locked", "-p", "days", *consumer]

    # Resolve the ordinary graph independently. Cargo unifies features within
    # a single graph, even if the dependency has two names.
    build = subprocess.check_output(
        ["cargo", "build", *profile, "--message-format=json-render-diagnostics"]
    )
    ordinary = {}
    for line in build.splitlines():
        item = json.loads(line)
        if item["reason"] != "compiler-artifact" or item["target"]["kind"] != ["lib"]:
            continue
        name = item["target"]["name"]
        if name not in ("days", "days_executor"):
            continue
        if "viz" in item["features"] or name in ordinary:
            raise SystemExit(f"expected a single ordinary {name} library")
        (library,) = (Path(p) for p in item["filenames"] if p.endswith(".rlib"))
        ordinary[name] = library
        print(f"ordinary {name} {library}", flush=True)

    # Only the final consumer sees the aliases. Cargo supplies its remaining
    # dependencies and linker flags, including the observed versions of both.
    flags = ["--cfg", "days_viz_split", "--check-cfg=cfg(days_viz_split)"]
    for name, alias in [("days", "ordinary_days"), ("days_executor", "ordinary_executor")]:
        path = ordinary[name]
        flags.extend(["--extern", f"{alias}={path}", "-L", f"dependency={path.parent}"])
    subprocess.run(
        ["cargo", "rustc", *profile, "--features", "days-executor/viz", "--", *flags],
        check=True,
    )


if __name__ == "__main__":
    main()
