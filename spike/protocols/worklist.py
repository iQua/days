"""Select whole Charon declarations when a closure cannot be named as a root."""

import json
from pathlib import Path
import sys


manifest, source = map(Path, sys.argv[1:])
selected = set()
prune = False
for line in manifest.read_text().splitlines():
    fields = line.split("#", 1)[0].split()
    if not fields:
        continue
    if fields == ["PruneUnselectedFunctions"]:
        prune = True
        continue
    if len(fields) < 2:
        sys.exit(f"Invalid selection in {manifest}")
    for i in fields[1:]:
        entry = (fields[0], int(i))
        if entry in selected:
            sys.exit(f"Duplicate entry in {manifest}")
        selected.add(entry)

data = json.loads(source.read_text())
if data["has_errors"]:
    sys.exit("Cannot select from an incomplete Charon translation")

# Never split a recursive group or alter a selected declaration.
order = data["translated"]["ordered_decls"]
work = []
covered = set()
for item in order:
    (kind, group), = item.items()
    ids = group.get("Rec", [group.get("NonRec")])
    entries = {(kind, i) for i in ids}
    if entries & selected:
        if not entries <= selected or entries & covered:
            sys.exit(f"Incomplete or repeated group in {manifest}: {item}")
        work.append(item)
        covered.update(entries)
if not work or covered != selected:
    sys.exit(f"Charon declaration order no longer matches {manifest}")
data["translated"]["ordered_decls"] = work
# Aeneas preprocesses even functions outside its translation order.
# Drop unsupported, unselected functions with Charon's own unused-item
# marker. Keep declarations for externals and every selected body intact.
if prune:
    functions = data["translated"]["fun_decls"]
    for index, entry in enumerate(functions):
        decl = entry.get("Ok")
        if ("Fun", index) in selected or not decl or decl["body"] == "Opaque":
            continue
        functions[index] = {"Err": {"name": decl["item_meta"]["name"], "reason": "NotUsed"}}

source.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")))
