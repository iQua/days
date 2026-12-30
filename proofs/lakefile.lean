import Lake
open Lake DSL

package protocols

require leanGuard from "../lean"
require aeneas from git
  "https://github.com/AeneasVerif/aeneas" @ "ab0f2177190919e93e9ad19ede397c239ab229eb" / "backends/lean"

target ensureExtracted pkg : Unit := do
  for path in #[
    "Broadcast/Funs", "Broadcast/Types",
    "Endpoints/Funs", "Endpoints/RawTypes",
    "Hierarchy/Funs", "Hierarchy/Types",
    "Nvls/Funs", "Nvls/Types",
    "Rail/Funs", "Rail/Types",
    "Recursive/Funs", "Recursive/Types",
    "Seeded/Funs", "Seeded/Types",
    "Shortest/Funs", "Shortest/Types",
    "Swift/Funs", "Swift/Types",
    "Time/Funs", "Time/RawTypes",
    "Trees/Funs", "Trees/Types"] do
    unless (← (pkg.dir / "Proof" / s!"{path}.lean").pathExists) do
      error "Proof extraction missing; run ./proofs/extract.sh first"
  return Job.pure ()

@[default_target]
lean_lib Proof where
  needs := #[ensureExtracted]
  globs := #[.submodules `Proof]
