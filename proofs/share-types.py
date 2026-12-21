"""Link the compiler's fieldless executor enums to the executor's own definitions."""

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
raw = endpoints.read_bytes()
compiler = raw.decode()
anchor = "public import Aeneas\n"
if compiler.count(anchor) != 1:
    sys.exit("Expected the Aeneas import in Endpoints")
link = (f"-- SHA-256 before sharing types {sha256(raw).hexdigest()}\n"
        "public import Proof.Time.RawTypes\npublic import Proof.Seeded.Types\n")
compiler = compiler.replace(anchor, anchor + link)
for owner, module, name, repr in (
    ("Time", "image", "CollectiveAlgorithm", "u8"),
    ("Time", "image", "CollectivePhase", "u8"),
    ("Time", "image", "CollectiveChunkPolicy", "u8"),
    ("Time", "image", "CollectiveChannelPolicy", "u8"),
    ("Time", "image", "RoceCongestionControl", "u8"),
    ("Time", "image", "GeneratorStatus", "u8"),
    ("Time", "event", "EventKind", "u16"),
    ("Seeded", "seeded_matrix", "RoutingSkew", "isize"),
):
    original, _ = read_enum(owners[owner], module, name, repr, external=False)
    imported, body = read_enum(compiler, module, name, repr, external=True)
    if original != imported or compiler.count(body) != 1:
        sys.exit(f"Conflicting declarations of days_executor::{module}::{name}")
    # Export the constructors under the alias too, so the compiler's matches resolve.
    space = f"days_executor.{module}.{name}"
    alias = (f"abbrev {space} := Rust{owner}.{module}.{name}\n"
             f"namespace {space}\nexport Rust{owner}.{module}.{name} ({' '.join(original[1])})\n"
             f"end {space}")
    compiler = compiler.replace(body, alias)
endpoints.write_bytes(compiler.encode())
