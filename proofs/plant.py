"""Plant an error: replace a text that occurs exactly once in its file.

plant.py LABEL FILE OLD NEW   writes the change.
plant.py                      changes nothing, and checks the texts of all mutate-*.sh.
"""

import os
from pathlib import Path
import subprocess
import sys


def planted(label, path, old, new):
    file = Path(path)
    text = file.read_text() if file.is_file() and not file.is_symlink() else ""
    if text.count(old) == 1 and old != new:
        return text.replace(old, new)
    print(f"FAIL {label}: its text must occur exactly once in {path} and change, "
          f"but occurs {text.count(old)} times: {old}", file=sys.stderr)


def planted_errors():
    """Script, label, file, old and new text of each planted error."""
    for script in sorted(Path("proofs").glob("mutate-*.sh")):
        # With LOOK, a script only prints the four arguments of each error, each ended by a zero byte.
        run = subprocess.run([script], env=os.environ | {"LOOK": "1"}, stdout=subprocess.PIPE, text=True)
        fields = run.stdout.split("\0")[:-1]
        if run.returncode or not fields or len(fields) % 4:
            sys.exit(f"FAIL {script}: it does not list its planted errors")
        for site in zip(*[iter(fields)] * 4):
            yield script, *site


def main():
    if len(sys.argv) > 1:
        changed = planted(*sys.argv[1:])
        if changed is None:
            return 1
        Path(sys.argv[2]).write_text(changed)
        return 0
    good = [planted(f"{script.name} {label}", *site) is not None for script, label, *site in planted_errors()]
    print(f"{sum(good)} of {len(good)} planted errors have a text that occurs exactly once")
    return not all(good)


if __name__ == "__main__":
    sys.exit(main())
