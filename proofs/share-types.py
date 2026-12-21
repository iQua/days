"""Link repeated enums to their defining executor extraction."""

import re
import sys
from hashlib import sha256
from pathlib import Path


def read_enum(text, module, name, repr, *, external):
    rust = f"days_executor::{module}::{name}"
    ty = f"days_executor.{module}.{name}" if external else f"{module}.{name}"
    marker = f"/-- [{rust}]\n"
    if text.count(marker) != 1:
        sys.exit(f"Expected one declaration of {rust}")
    # A blank line alone need not end an inductive declaration.
    block, boundary, _ = text.split(marker)[1].partition("\n\n/-- [days_executor::")
    if not boundary:
        sys.exit(f"Missing declaration boundary after {rust}")
    # External spans end at the header. Both extractions must start at the
    # same declaration, with the same representation and implicit ordinals.
    pattern = f"    Name pattern: [{rust}]\n" if external else ""
    attr = f', rust_type "{rust}"' if external else ""
    header = f"@[discriminant {repr}{attr}]\ninductive {ty} where\n"
    match = re.fullmatch(
        rf"    Source: 'executor/src/{module}\.rs', lines (\d+:\d+)-\d+:\d+\n"
        + re.escape(pattern + "    Visibility: public -/\n" + header)
        + rf"((?:\| \w+ : {re.escape(ty)}\n)+)",
        block + "\n",
    )
    if not match:
        sys.exit(f"Unsupported declaration of {rust}")
    variants = [line.split()[1] for line in match[2].splitlines()]
    return (match[1], variants), header + match[2].removesuffix("\n")


time, seeded, endpoints = map(Path, sys.argv[1:])
owners = {"Time": time.read_bytes().decode(), "Seeded": seeded.read_bytes().decode()}
image_enums = (
    ("Time", "image", "CollectiveAlgorithm", "u8"),
    ("Time", "image", "CollectivePhase", "u8"),
    ("Time", "image", "CollectiveChunkPolicy", "u8"),
    ("Time", "image", "CollectiveChannelPolicy", "u8"),
)


def shared_predecessors(text):
    # This tagged enum also carries an executor-local FlowId. Require the
    # complete generated declarations, including source spans and payloads,
    # to be identical in both same-crate extractions.
    body = """@[discriminant u8]
inductive image.StagePredecessors where
| None : image.StagePredecessors
| One : event.FlowId → image.StagePredecessors
| Join : Std.U32 → Std.U32 → image.StagePredecessors"""
    for name, definition in (
        ("event::FlowId", "@[reducible]\ndef event.FlowId := Std.U64"),
        ("image::StagePredecessors", body),
    ):
        marker = f"/-- [days_executor::{name}]\n"
        source = owners["Time"]
        if source.count(marker) != 1 or text.count(marker) != 1:
            sys.exit(f"Expected one declaration of {name}")
        block, end, _ = source.split(marker)[1].partition("\n\n/-- [days_executor::")
        if not end or not block.endswith("\n" + definition) or marker + block + end not in text:
            sys.exit(f"Conflicting declarations of {name}")
    return text.replace(body, """abbrev image.StagePredecessors := RustTime.image.StagePredecessors
namespace image.StagePredecessors
export RustTime.image.StagePredecessors (None One Join)
end image.StagePredecessors""")


def link(path, enums, *, external):
    raw = path.read_bytes()
    text = raw.decode()
    anchor = "public import Aeneas\n"
    if text.count(anchor) != 1:
        sys.exit(f"Expected the Aeneas import in {path}")
    imports = f"-- SHA-256 before sharing types {sha256(raw).hexdigest()}\npublic import Proof.Time.RawTypes\n"
    if external:
        imports += "public import Proof.Seeded.Types\n"
    text = text.replace(anchor, anchor + imports)
    for owner, module, name, repr in enums:
        original, _ = read_enum(owners[owner], module, name, repr, external=False)
        imported, body = read_enum(text, module, name, repr, external=external)
        if original != imported or text.count(body) != 1:
            sys.exit(f"Conflicting declarations of days_executor::{module}::{name}")
        # Export the constructors under the alias too, so generated matches resolve.
        space = ("days_executor." if external else "") + f"{module}.{name}"
        alias = (f"abbrev {space} := Rust{owner}.{module}.{name}\n"
                 f"namespace {space}\nexport Rust{owner}.{module}.{name} ({' '.join(original[1])})\n"
                 f"end {space}")
        text = text.replace(body, alias)
    if not external and "structure image.StageDependencies where" in text:
        text = shared_predecessors(text)
    path.write_bytes(text.encode())


endpoint_enums = (
    *image_enums,
    ("Time", "image", "RoceCongestionControl", "u8"),
    ("Time", "image", "GeneratorStatus", "u8"),
    ("Time", "event", "EventKind", "u16"),
    ("Seeded", "seeded_matrix", "RoutingSkew", "isize"),
)
link(endpoints, endpoint_enums, external=True)
# The same executor stage identity can also be reached by independent validator
# roots. Only inspect this run's fresh sibling extractions, as given to Aeneas.
for path in sorted(time.parent.parent.glob("*/Types.lean")):
    if path in (time, endpoints, seeded):
        continue
    if "structure image.CollectiveStageIdentity where" in path.read_text():
        link(path, image_enums, external=False)
