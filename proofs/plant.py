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


def check():
    good = total = 0
    for script in sorted(Path("proofs").glob("mutate-*.sh")):
        # With LOOK, a script only prints the four arguments of each error, each ended by a zero byte.
        run = subprocess.run([script], env=os.environ | {"LOOK": "1"}, stdout=subprocess.PIPE, text=True)
        fields = run.stdout.split("\0")[:-1]
        if run.returncode or not fields or len(fields) % 4:
            sys.exit(f"FAIL {script}: it does not list its planted errors")
        for label, *site in zip(*[iter(fields)] * 4):
            total += 1
            good += planted(f"{script.name} {label}", *site) is not None
    print(f"{good} of {total} planted errors have a text that occurs exactly once")
    return good == total


if len(sys.argv) == 1:
    sys.exit(not check())
changed = planted(*sys.argv[1:])
if changed is None:
    sys.exit(1)
Path(sys.argv[2]).write_text(changed)
