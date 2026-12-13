import LeanGuard.Shared.Cli
import LeanGuard.Shared.Coverage
import LeanGuard.Days.AqmEventLog

open LeanGuard.Shared
open LeanGuard.Days.AqmEventLog

def usage : String :=
  "usage: days_aqm_check [--coverage-out <path>] <path/to/aqm_events.csv>"

def main (args : List String) : IO UInt32 := do
  match parseCoverageOut args with
  | .error _ =>
      IO.eprintln usage
      pure 2
  | .ok parsed =>
      match parsed.inputs with
      | [path] =>
          let content ← IO.FS.readFile path
          match parseCsv content with
          | .error error =>
              let report : CoverageReport :=
                { checker := "days_aqm_check"
                  accept := false
                  cover := []
                  rows := 0
                  processedRows := 0
                  error := some error }
              match parsed.coverageOut with
              | none =>
                  IO.eprintln error
                  pure 2
              | some output =>
                  match (← writeCoverageFile output report) with
                  | .ok _ =>
                      IO.eprintln error
                      pure 2
                  | .error writeError =>
                      IO.eprintln writeError
                      pure 2
          | .ok rows =>
              match parsed.coverageOut with
              | none =>
                  match checkRows rows with
                  | .ok _ =>
                      IO.println "ACCEPT"
                      pure 0
                  | .error error =>
                      IO.eprintln s!"REJECT: {error}"
                      pure 1
              | some output =>
                  let rowCount := rows.length
                  match checkRowsWithCoverage rows with
                  | .ok coverage =>
                      let report : CoverageReport :=
                        { checker := "days_aqm_check"
                          accept := true
                          cover := covList coverage
                          rows := rowCount
                          processedRows := coverage.processedRows }
                      match (← writeCoverageFile output report) with
                      | .ok _ =>
                          IO.println "ACCEPT"
                          pure 0
                      | .error writeError =>
                          IO.eprintln writeError
                          pure 2
                  | .error (error, coverage) =>
                      let report : CoverageReport :=
                        { checker := "days_aqm_check"
                          accept := false
                          cover := covList coverage
                          rows := rowCount
                          processedRows := coverage.processedRows
                          error := some error }
                      match (← writeCoverageFile output report) with
                      | .ok _ =>
                          IO.eprintln s!"REJECT: {error}"
                          pure 1
                      | .error writeError =>
                          IO.eprintln writeError
                          pure 2
      | _ =>
          IO.eprintln usage
          pure 2
