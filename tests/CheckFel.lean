import Lean
import Proof.Fel.Witness

open Lean FelProof.Witness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a Scalar FEL capture")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _primitives := h ▸ live_primitives
    have _cut := h ▸ live_cut
    have _timer := h ▸ live_carrier
    IO.println s!"PASS 1 Scalar FEL cut with {actual.pending.length} events and 1 armed timer lookup"
  else
    throw (IO.userError s!"Scalar FEL capture mismatch {repr actual}")
