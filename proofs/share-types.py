"""Link the compiler's fieldless collective enums to the executor's definitions."""

import re
import sys
from hashlib import sha256
from pathlib import Path


def read_enum(text, name, *, external):
    rust = f"days_executor::image::{name}"
    ty = f"days_executor.image.{name}" if external else f"image.{name}"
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
    header = f"@[discriminant u8{attr}]\ninductive {ty} where\n"
    match = re.fullmatch(
        r"    Source: 'executor/src/image\.rs', lines (\d+:\d+)-\d+:\d+\n"
        + re.escape(pattern + "    Visibility: public -/\n" + header)
        + rf"((?:\| \w+ : {re.escape(ty)}\n)+)",
        block + "\n",
    )
    if not match:
        sys.exit(f"Unsupported declaration of {rust}")
    variants = [line.split()[1] for line in match[2].splitlines()]
    return (match[1], variants), header + match[2].removesuffix("\n")


time, endpoints = map(Path, sys.argv[1:])
owner = time.read_bytes().decode()
raw = endpoints.read_bytes()
compiler = raw.decode()
anchor = "public import Aeneas\n"
if compiler.count(anchor) != 1:
    sys.exit("Expected the Aeneas import in Endpoints")
link = f"-- SHA-256 before sharing types {sha256(raw).hexdigest()}\npublic import Proof.Time.RawTypes\n"
compiler = compiler.replace(anchor, anchor + link)
for name in (
    "CollectiveAlgorithm",
    "CollectivePhase",
    "CollectiveChunkPolicy",
    "CollectiveChannelPolicy",
):
    original, _ = read_enum(owner, name, external=False)
    imported, body = read_enum(compiler, name, external=True)
    if original != imported or compiler.count(body) != 1:
        sys.exit(f"Conflicting declarations of days_executor::image::{name}")
    alias = f"abbrev days_executor.image.{name} := RustTime.image.{name}"
    compiler = compiler.replace(body, alias)
endpoints.write_bytes(compiler.encode())
