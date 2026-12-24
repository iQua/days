#!/usr/bin/env python3
"""Run every planted error of the mutate-*.sh scripts, each in a process of its own.

mutate-all.py RESULTS [--slots N] [--through CMD] [--only PATTERN]

N run at the same time. CMD NAME COMMAND... starts each one, for example to wait until the machine has
room. With PATTERN, only those run in whose SCRIPT.LABEL this regular expression occurs.

RESULTS/COMMIT gets two files for each: SCRIPT.LABEL.log, and SCRIPT.LABEL.txt, which starts with
  expected       the named proof fails, with the named message
  survived       the named proof still passes
  other message  another proof fails, or with another message
  script error   none of the three was found out
Call it again to go on after a stop. It keeps the first three results and repeats script errors.
"""

import argparse
from collections import Counter
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True  # The checkout must stay as it is.
from plant import planted_errors

LIMIT = 120 * 60  # Seconds for one planted error, once it runs.


def result(log, label, code):
    """The first two lines of the result file."""
    message = re.search(r"^error: \S+\.lean:\d+:\d+: .*", log, re.M)
    if code == 0 and f"PASS {label} failed in " in log and message:
        return "expected", message[0]
    if f"Mutation survived: {label}\n" in log:
        return "survived", ""
    # Lean gives a position as well if it cannot read an import.
    message = re.search(r"^Expected .*error: \S+\.lean:\d+:\d+: .*", log, re.M)
    if message and "failed to open file" not in log:
        return "other message", message[0]
    return "script error", log.rstrip().split("\n")[-1]


def state():
    """The commit, and whatever differs from it: each planted error copies the checkout."""
    git = lambda *args: subprocess.run(["git", *args], check=True, stdout=subprocess.PIPE, text=True).stdout
    return git("rev-parse", "HEAD").strip(), git("status", "--porcelain")


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument("results", type=Path)
    options.add_argument("--slots", type=int, default=1)
    options.add_argument("--through")
    options.add_argument("--only", default="")
    options = options.parse_args()
    results = options.results.resolve()
    os.chdir(Path(__file__).resolve().parent.parent)
    commit, changes = state()
    if changes:
        sys.exit(f"The checkout differs from its commit:\n{changes}")
    results /= commit
    results.mkdir(parents=True, exist_ok=True)
    extracted = results / "extracted"
    cases = {f"{script.stem}.{label}": (script, label) for script, label, *_ in planted_errors()}
    cases = {name: case for name, case in cases.items() if re.search(options.only, name)}

    def verdict(name):
        file = results / f"{name}.txt"
        return file.read_text().split("\n")[0] if file.exists() else ""

    waiting = [name for name in cases if verdict(name) in ("", "script error")]
    print(f"{len(cases)} planted errors, {len(waiting)} to run, results in {results}", flush=True)
    running, started = {}, {}
    signal.signal(signal.SIGTERM, lambda *_: sys.exit("stopped"))
    try:
        while waiting or running:
            for name, (process, copy) in list(running.items()):
                ended = process.poll() is not None
                log = (results / f"{name}.log").read_text(errors="replace")
                if name not in started and "snapshot base" in log:
                    started[name] = time.monotonic()
                seconds = time.monotonic() - started.get(name, time.monotonic())
                late = seconds > LIMIT
                if late:
                    end(process)
                elif not ended:
                    continue
                del running[name]
                shutil.rmtree(copy, ignore_errors=True)
                kind, message = result(log, cases[name][1], process.returncode)
                if late:
                    kind, message = "script error", f"no end within {LIMIT // 60} minutes"
                text = f"{kind}\n{message}\n{seconds / 60:.1f} minutes\n"
                (results / f"{name}.new").write_text(text)
                (results / f"{name}.new").rename(results / f"{name}.txt")
                print(f"{time.strftime('%T')} {name}: {kind}, {seconds / 60:.1f} minutes", flush=True)
                if not list(extracted.glob("*.tar")):
                    sys.exit(f"The first one ended without the extraction: {message}")
            # The first one runs alone, and keeps the extraction of the unchanged tree for the others.
            slots = options.slots if list(extracted.glob("*.tar")) else 1
            while waiting and len(running) < slots:
                if state() != (commit, ""):
                    sys.exit("The checkout has changed")
                name = waiting.pop(0)
                script, label = cases[name]
                copy = tempfile.mkdtemp(prefix="planted.")
                command = [f"./{script}"]
                if options.through:
                    command = [options.through, f"mutant {name}", *command]
                with open(results / f"{name}.log", "w") as log:
                    process = subprocess.Popen(
                        command, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
                        env=os.environ | {"MUTANTS": label, "EXTRACTED": str(extracted), "TMPDIR": copy})
                running[name] = process, copy
            time.sleep(1)
    finally:
        for process, copy in running.values():
            end(process)
            shutil.rmtree(copy, ignore_errors=True)
        kinds = Counter(verdict(name) or "not run" for name in cases)
        others = [f"{kind}: {name}: {(results / f'{name}.txt').read_text().split(chr(10))[1]}\n"
                  for name in cases if (kind := verdict(name)) not in ("", "expected")]
        summary = ", ".join(f"{count} {kind}" for kind, count in sorted(kinds.items())) + "\n" + "".join(others)
        (results / "summary.txt").write_text(summary)
        print(summary, end="")
    return set(kinds) != {"expected"}


def end(process):
    """End the process group. Its command may need a moment to end what it has started."""
    if process.poll() is None:
        os.killpg(process.pid, signal.SIGTERM)
        process.wait()


if __name__ == "__main__":
    sys.exit(main())
