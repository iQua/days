import LeanGuard.Shared.Cli
import LeanGuard.Shared.Coverage
import LeanGuard.Days.LinkReplay
import LeanGuard.Days.FifoEventLog
import LeanGuard.Days.TailDropEventLog
import LeanGuard.Days.EcmpEventLog
import LeanGuard.Days.SprayEventLog
import LeanGuard.Days.PlbEventLog

open LeanGuard.Shared
open LeanGuard.Days.MechanismEventLog

def usage : String :=
  "usage: days_mechanisms_check [--coverage-out <path>] <pfc|drr|wrr|wfq> <events.csv> | " ++
  "days_mechanisms_check fifo <events.csv> | " ++
  "days_mechanisms_check [--coverage-out <path>] wfq <events.csv> <pfc_events.csv> | " ++
  "days_mechanisms_check fifo <events.csv> <pfc_events.csv> | " ++
  "days_mechanisms_check taildrop <events.csv> [--pfc <pfc.csv>] --fifo <fifo.csv> | " ++
  "days_mechanisms_check ecmp <events.csv> <manifest.csv> | " ++
  "days_mechanisms_check plb <events.csv> | " ++
  "days_mechanisms_check spray <events.csv> | " ++
  "days_mechanisms_check replay <routing.csv> <fresh-dir> [<continuation-dir> ...]"

private def parseTailDropFlags :
    List String → Option String → Option String → Except String (Option String × Option String)
  | [], pfc, fifo => pure (pfc, fifo)
  | "--pfc" :: path :: rest, none, fifo => parseTailDropFlags rest (some path) fifo
  | "--fifo" :: path :: rest, pfc, none => parseTailDropFlags rest pfc (some path)
  | _, _, _ => throw usage

private def runOutcome (result : Except String Unit) : IO UInt32 :=
  match result with
  | .ok _ => do
      IO.println "ACCEPT"
      pure 0
  | .error error => do
      IO.eprintln s!"REJECT: {error}"
      pure 1

private def runChecked {α : Type} (parsed : Except String α) (check : α → Except String Unit) :
    IO UInt32 :=
  match parsed with
  | .error error => do
      IO.eprintln error
      pure 2
  | .ok value => runOutcome (check value)

private def writeOptionalCoverage (coverageOut : Option String) (report : CoverageReport)
    (onSuccess : IO UInt32) : IO UInt32 :=
  match coverageOut with
  | none => onSuccess
  | some output => do
      match ← writeCoverageFile output report with
      | .ok _ => onSuccess
      | .error writeError =>
          IO.eprintln writeError
          pure 2

private def runCheckedWithCoverage {α : Type} (checker : String) (coverageOut : Option String)
    (parsed : Except String α) (rowCount : α → Nat) (check : α → CheckOutcome) : IO UInt32 :=
  match parsed with
  | .error error =>
      let report : CoverageReport :=
        { checker, accept := false, cover := [], rows := 0, processedRows := 0, error := some error }
      writeOptionalCoverage coverageOut report do
        IO.eprintln error
        pure 2
  | .ok value =>
      let rows := rowCount value
      match check value with
      | .ok coverage =>
          let report : CoverageReport :=
            { checker, accept := true, cover := covList coverage, rows,
              processedRows := coverage.processedRows }
          writeOptionalCoverage coverageOut report do
            IO.println "ACCEPT"
            pure 0
      | .error (error, coverage) =>
          let report : CoverageReport :=
            { checker, accept := false, cover := covList coverage, rows,
              processedRows := coverage.processedRows, error := some error }
          writeOptionalCoverage coverageOut report do
            IO.eprintln s!"REJECT: {error}"
            pure 1

def main (args : List String) : IO UInt32 := do
  match args with
  | "replay" :: manifest :: first :: rest =>
      let result ← LeanGuard.Days.LinkReplay.checkWindows (← IO.FS.readFile manifest) (first :: rest)
      match result with
      | .error msg => runOutcome (.error msg)
      | .ok count =>
          IO.println s!"ACCEPT dispatches={count}"
          pure 0
  | "taildrop" :: path :: rest =>
      match parseTailDropFlags rest none none with
      | .error msg =>
          IO.eprintln msg
          pure 2
      | .ok (pfcPath, fifoPath) =>
          let content ← IO.FS.readFile path
          let pfcContent ← pfcPath.mapM IO.FS.readFile
          let fifoContent ← fifoPath.mapM IO.FS.readFile
          let parsed := do
            let records ← TailDropLog.parseCsv content
            let pfc ← pfcContent.mapM (PfcLog.parseCsv · (allowEmpty := true))
            let fifo ← fifoContent.mapM (FifoLog.parseCsv · (allowEmpty := true))
            pure (records, pfc, fifo)
          runChecked parsed fun (records, pfc, fifo) => TailDropLog.checkRows records pfc fifo
  | _ =>
      match parseCoverageOut args with
      | .error _ =>
          IO.eprintln usage
          pure 2
      | .ok parsed =>
          match parsed.inputs with
          | [mechanism, path] =>
              unless ["pfc", "drr", "wrr", "wfq", "fifo", "spray", "plb"].contains mechanism do
                IO.eprintln s!"invalid mechanism: {mechanism}"
                return 2
              if parsed.coverageOut.isSome &&
                  (mechanism = "fifo" || mechanism = "spray" || mechanism = "plb") then
                IO.eprintln usage
                return 2
              let content ← IO.FS.readFile path
              match mechanism with
              | "plb" => runChecked (PlbLog.parseCsv content) PlbLog.checkRows
              | "spray" => runChecked (SprayLog.parseCsv content) SprayLog.checkRows
              | "pfc" =>
                  runCheckedWithCoverage "days_mechanisms_check:pfc" parsed.coverageOut
                    (PfcLog.parseCsv content) List.length PfcLog.checkCompleteWithCoverage
              | "drr" =>
                  runCheckedWithCoverage "days_mechanisms_check:drr" parsed.coverageOut
                    (DrrLog.parseCsv content) List.length DrrLog.checkRowsWithCoverage
              | "wrr" =>
                  runCheckedWithCoverage "days_mechanisms_check:wrr" parsed.coverageOut
                    (WrrLog.parseCsv content) List.length WrrLog.checkRowsWithCoverage
              | "wfq" =>
                  runCheckedWithCoverage "days_mechanisms_check:wfq" parsed.coverageOut
                    (WfqLog.parseCsv content) List.length (WfqLog.checkRowsWithCoverage · none)
              | _ => runChecked (FifoLog.parseCsv content) (FifoLog.checkRows · none)
          | ["ecmp", eventsPath, manifestPath] =>
              if parsed.coverageOut.isSome then
                IO.eprintln usage
                return 2
              let eventsContent ← IO.FS.readFile eventsPath
              let manifestContent ← IO.FS.readFile manifestPath
              let parsedFiles := do
                let manifest ← EcmpLog.parseManifestCsv manifestContent
                let records ← EcmpLog.parseEventsCsv eventsContent
                pure (manifest, records)
              runChecked parsedFiles fun (manifest, records) => EcmpLog.checkRows manifest records
          | [mechanism, path, pfcPath] =>
              unless mechanism = "wfq" || mechanism = "fifo" do
                IO.eprintln usage
                return 2
              if parsed.coverageOut.isSome && mechanism != "wfq" then
                IO.eprintln usage
                return 2
              let content ← IO.FS.readFile path
              let pfcContent ← IO.FS.readFile pfcPath
              let pfc := PfcLog.parseCsv pfcContent (allowEmpty := true)
              if mechanism = "wfq" then
                runCheckedWithCoverage "days_mechanisms_check:wfq" parsed.coverageOut
                  (do pure (← WfqLog.parseCsv content, ← pfc))
                  (fun (rows, _) => rows.length)
                  (fun (rows, pfc) => WfqLog.checkRowsWithCoverage rows (some pfc))
              else
                runChecked (do pure (← FifoLog.parseCsv content, ← pfc))
                  fun (rows, pfc) => FifoLog.checkRows rows (some pfc)
          | _ =>
              IO.eprintln usage
              pure 2
