import Lean
import Proof.PacketStore.Witness

open Lean StoreProof.Witness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a residency witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof := h ▸ live_drop
    IO.println s!"PASS 1 residency drop at {actual.before.length} resident packets"
  else
    throw (IO.userError s!"residency witness mismatch: {repr actual}")
