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
  let parsed := do
    let info ← parseRun run
    let evs ← parseEvents events
    let descriptors ← parsePackets packets
    return (info, evs, descriptors)
  match parsed with
  | .error msg => IO.eprintln msg; return 2
  | .ok (info, evs, descriptors) =>
    match checkInventory info evs with
    | .error msg => IO.eprintln s!"REJECT: {msg}"; return 1
    | .ok () => IO.println s!"dispatches={info.dispatches} packet_rows={descriptors.length}"; return 0
