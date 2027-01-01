import Proof.Adaptive.Witness

/-! Runs the specification on traces from adaptive_witness.rs. -/

open AdaptiveProof.Witness

def wanted : List String :=
  ["rail", "within-pod", "cross-pod", "aggregation", "direct", "first", "second", "memory",
   "tie", "busy", "last-bit", "main-waiting", "header-waiting", "short-busy", "drop", "trim",
   "same-ns", "reply", "checkpoint"]

abbrev Counts := Std.TreeMap String Nat

def bump (counts : Counts) (key : String) : Counts :=
  counts.insert key (counts.getD key 0 + 1)

/-- Run each modification from the unmodified state just before its line.
For occupied queues use the actual nonzero observations. -/
def wrong (tag : String) (fields : List Nat) (n : Nat) : List (String × List Nat) := Id.run do
  let inc := fun i => fields.set i (fields[i]! + 1)
  let missing := fun i => fields.set i (fields[i]! + 2^64)
  if tag == "q" then
    let mut bad := []
    if fields[3]! > 0 then bad := ("main bytes", inc 3) :: bad
    if fields[5]! > 0 then bad := ("high bytes", inc 5) :: bad
    if fields[7]! > 0 then bad := ("busy bytes", inc 7) :: ("busy packet", inc 6) :: bad
    return bad
  if n ≥ 100 && n % 29 != 0 && !(tag == "s" && fields[5]! > 0) then return []
  match tag with
  | "s" => return [("physical switch", inc 2), ("arrivals", inc 3), ("drops", inc 4),
                   ("decision count", inc 5), ("remembered port", inc 6)]
  | "a" => return [("hop", inc 9), ("old rank", inc 10), ("new rank", inc 11),
                   ("output", inc 12), ("switch", inc 3), ("zero bytes", fields.set 13 0)]
  | "t" => return [("unavailable packet", missing 3), ("start time", fields.set 0 fields[4]!)]
  | "c" => return [("end time", inc 0), ("other packet", missing 3)]
  | _ => return []

def fieldsOf (line : String) (words : List String) : IO (List Nat) := do
  let some ns := words.mapM String.toNat? | throw (IO.userError line)
  return ns

def finish (title : String) (state : Option Run) : IO Unit := do
  if let some x := state then
    unless x.rows == 3 * x.switches do throw (IO.userError s!"{title} incomplete boundaries")

def main (args : List String) : IO Unit := do
  let (part, files) := match args with | "some" :: rest => (true, rest) | _ => (false, args)
  let mut runs := 0
  let mut n := 0
  let mut counts : Counts := ∅
  let mut refused : Counts := ∅
  for path in files do
    let file ← IO.FS.Handle.mk path .read
    let mut state : Option Run := none
    let mut title := ""
    repeat
      let line ← file.getLine
      if line.isEmpty then break
      match line.trimAscii.toString.splitOn " " with
      | "n" :: name :: fields =>
        finish title state
        title := name
        runs := runs + 1
        match start (← fieldsOf line fields) with
        | .error e => throw (IO.userError s!"{name} {e} {line}")
        | .ok x => state := some x
      | tag :: words =>
        let some x := state | throw (IO.userError "no network")
        let fields ← fieldsOf line words
        match x.step tag fields with
        | .error e => throw (IO.userError s!"{title} {e} at {line}")
        | .ok (y, notes) =>
          n := n + 1
          for name in notes do counts := bump counts name
          for (name, bad) in wrong tag fields n do
            match x.step tag bad with
            | .error _ => refused := bump refused name
            | .ok _ => throw (IO.userError s!"{title} accepted wrong {name} {bad} from {line}")
          state := some y
      | _ => throw (IO.userError line)
    finish title state
  IO.println s!"{runs} runs, {n} lines"
  for (name, count) in counts.toList do IO.println s!"  {name} {count}"
  for (name, count) in refused.toList do IO.println s!"  refused {count} of {count} {name}"
  unless part do
    for name in wanted do
      unless counts.contains name do throw (IO.userError s!"missing {name}")
    unless refused.size == 19 do throw (IO.userError s!"only {refused.size} kinds of wrong lines")
    IO.println "PASS Adaptive witness on both fabrics, queue loads, decisions, paths and checkpoints"
    IO.println "PASS Adaptive wrong lines, 19 of 19 kinds refused"
