import LeanGuard.Shared.Witness

open LeanGuard.Shared.Witness

/-- Smoke-test the common files independently of any family checker. -/
def main (args : List String) : IO UInt32 := do
  let [dir] := args | do
    IO.eprintln "usage: days_witness_schema <directory>"
    return 2
  let read := fun file => IO.FS.readFile (System.FilePath.mk dir / file)
  let run ← read "run.csv"
  let events ← read "events.csv"
  let packets ← read "packets.csv"
  let result : Except String (Nat × Nat) := do
    let info ← parseRun run
    checkInventory info (← parseEvents events)
    let descriptors ← parsePackets packets
    return (info.dispatches, descriptors.length)
  match result with
  | .error msg => IO.eprintln msg; return 1
  | .ok (n, p) => IO.println s!"dispatches={n} packet_rows={p}"; return 0
