import LeanGuard.Shared.Cli
import LeanGuard.Shared.Coverage
import LeanGuard.Days.DcqcnEventLog

open LeanGuard.Shared
open LeanGuard.Days.DcqcnEventLog

def usage : String :=
  "usage: days_dcqcn_check [--coverage-out <path>] <dcqcn.csv>\n" ++
  "       days_dcqcn_check [--coverage-out <path>] trace <dcqcn.csv> <cnp_arrivals.csv>\n" ++
  "  trace mode also joins the run's CNP arrivals (dcqcn_cnp_arrivals_csv) to the unreliable\n" ++
  "  flows' feedback rows: each CNP before its flow's freeze is exactly one feedback row."

def report (result : Except String Unit) : IO UInt32 :=
  match result with
  | .ok _ => do
      IO.println "ACCEPT"
      pure 0
  | .error error => do
      IO.eprintln s!"REJECT: {error}"
      pure 1

def reportParseError (coverageOut : Option String) (error : String) : IO UInt32 := do
  match coverageOut with
  | none =>
      IO.eprintln error
      pure 2
  | some output =>
      let report : CoverageReport :=
        { checker := "days_dcqcn_check"
          accept := false
          cover := []
          rows := 0
          processedRows := 0
          error := some error }
      match (← writeCoverageFile output report) with
      | .ok _ =>
          IO.eprintln error
          pure 2
      | .error writeError =>
          IO.eprintln writeError
          pure 2

def reportOutcome (output : String) (rowCount : Nat) (outcome : CheckOutcome) : IO UInt32 := do
  match outcome with
  | .ok coverage =>
      let report : CoverageReport :=
        { checker := "days_dcqcn_check"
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
        { checker := "days_dcqcn_check"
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
          | .error error => reportParseError parsed.coverageOut error
          | .ok rows =>
              match parsed.coverageOut with
              | none => report (checkRows rows)
              | some output => reportOutcome output rows.length (checkRowsWithCoverage rows)
      | ["trace", dcqcnPath, cnpPath] =>
          let dcqcn ← IO.FS.readFile dcqcnPath
          let cnps ← IO.FS.readFile cnpPath
          let parsedCsv := do
            let rows ← parseCsv dcqcn
            let arrivals ← inRole "cnp" (parseCnpCsv cnps)
            pure (rows, arrivals)
          match parsedCsv with
          | .error error => reportParseError parsed.coverageOut error
          | .ok (rows, arrivals) =>
              match parsed.coverageOut with
              | none => report (checkTrace rows arrivals)
              | some output =>
                  reportOutcome output rows.length (checkTraceWithCoverage rows arrivals)
      | _ =>
          IO.eprintln usage
          pure 2
