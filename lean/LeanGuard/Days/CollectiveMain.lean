import LeanGuard.Days.CollectiveEventLog
import LeanGuard.Days.CollectiveWitness

open LeanGuard.Days.CollectiveEventLog

def usage : String :=
  "usage: days_collective_check <events.csv>\n" ++
  "       days_collective_check witnesses <directory>"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["witnesses", dir] => LeanGuard.Days.CollectiveWitness.checkDirectory dir
  | [path] =>
      let content ← IO.FS.readFile path
      match parseCsv content with
      | .error error =>
          IO.eprintln error
          pure 2
      | .ok rows =>
          match checkRows rows with
          | .ok _ =>
              IO.println "ACCEPT"
              pure 0
          | .error error =>
              IO.eprintln s!"REJECT: {error}"
              pure 1
  | _ =>
      IO.eprintln usage
      pure 2
