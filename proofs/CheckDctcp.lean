import Lean
import Proof.Tcp.DctcpWitness

open Lean DctcpWitness TcpProof

deriving instance FromJson for Capture

/-- Execute the extracted controller on the recorded arguments. -/
def replay (r : List Nat) : Except String Control := do
  match (step r).match with
  | .ok x => pure (controlOf x)
  | _ => throw s!"extracted DCTCP controller failed at {r}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a DCTCP transition witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    let rows := actual.marked ++ actual.unmarked
    for r in rows do
      let answer ← IO.ofExcept (replay r)
      unless answer == .dctcp (after r) do
        throw (IO.userError s!"extracted DCTCP controller differs at {r}")
      unless answer == expected r do
        throw (IO.userError s!"DCTCP specification differs at {r}")
    -- Clearing only the first ECE must produce the other run's first result.
    let first := actual.marked[0]!
    let changed ← IO.ofExcept (replay (first.set 5 0))
    unless changed != .dctcp (after first) && changed == .dctcp (after actual.unmarked[0]!) do
      throw (IO.userError "DCTCP replay insensitive to a changed ECE")
    IO.println s!"PASS {rows.length} DCTCP transitions"
  else
    throw (IO.userError s!"DCTCP witness mismatch: {repr actual}")
