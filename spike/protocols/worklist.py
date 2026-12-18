"""Select whole Charon declarations when a closure cannot be named as a root."""

import json
from pathlib import Path
import sys


manifest, source = map(Path, sys.argv[1:])
selected = set()
for line in manifest.read_text().splitlines():
    fields = line.split("#", 1)[0].split()
    if fields:
        selected.update((fields[0], int(i)) for i in fields[1:])

data = json.loads(source.read_text())
if data["has_errors"]:
    sys.exit("Cannot select from an incomplete Charon translation")

# Keep all declarations, references and identifiers. Only the subsequence
# requested for translation changes. Never split a recursive group.
order = data["translated"]["ordered_decls"]
work = []
for item in order:
    (kind, group), = item.items()
    if (kind, group.get("NonRec")) in selected:
        work.append(item)
if not work or len(work) != len(selected):
    sys.exit(f"Charon declaration order no longer matches {manifest}")
data["translated"]["ordered_decls"] = work
source.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")))
