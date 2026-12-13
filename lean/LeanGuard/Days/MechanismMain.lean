import LeanGuard.Days.LinkReplay
import LeanGuard.Days.FifoEventLog
import LeanGuard.Days.TailDropEventLog
import LeanGuard.Days.EcmpEventLog

open LeanGuard.Days.MechanismEventLog

def usage : String :=
  "usage: days_mechanisms_check <rate|pfc|drr|wrr|wfq|fifo> <events.csv> | " ++
  "days_mechanisms_check <wfq|fifo> <events.csv> <pfc_events.csv> | " ++
  "days_mechanisms_check taildrop <events.csv> [--pfc <pfc.csv>] --fifo <fifo.csv> | " ++
  "days_mechanisms_check ecmp <events.csv> <manifest.csv> | " ++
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
  | [mechanism, path] =>
      unless ["rate", "pfc", "drr", "wrr", "wfq", "fifo"].contains mechanism do
        IO.eprintln s!"invalid mechanism: {mechanism}"
        return 2
      let content ← IO.FS.readFile path
      match mechanism with
      | "rate" => runChecked (RateLog.parseCsv content) RateLog.checkRows
      | "pfc" => runChecked (PfcLog.parseCsv content) PfcLog.checkComplete
      | "drr" => runChecked (DrrLog.parseCsv content) DrrLog.checkRows
      | "wrr" => runChecked (WrrLog.parseCsv content) WrrLog.checkRows
      | "wfq" => runChecked (WfqLog.parseCsv content) (WfqLog.checkRows · none)
      | _ => runChecked (FifoLog.parseCsv content) (FifoLog.checkRows · none)
  | ["ecmp", eventsPath, manifestPath] =>
      let eventsContent ← IO.FS.readFile eventsPath
      let manifestContent ← IO.FS.readFile manifestPath
      let parsed := do
        let manifest ← EcmpLog.parseManifestCsv manifestContent
        let records ← EcmpLog.parseEventsCsv eventsContent
        pure (manifest, records)
      runChecked parsed fun (manifest, records) => EcmpLog.checkRows manifest records
  | [mechanism, path, pfcPath] =>
      unless mechanism = "wfq" || mechanism = "fifo" do
        IO.eprintln usage
        return 2
      let content ← IO.FS.readFile path
      let pfcContent ← IO.FS.readFile pfcPath
      let pfc := PfcLog.parseCsv pfcContent (allowEmpty := true)
      if mechanism = "wfq" then
        runChecked (do pure (← WfqLog.parseCsv content, ← pfc))
          fun (rows, pfc) => WfqLog.checkRows rows (some pfc)
      else
        runChecked (do pure (← FifoLog.parseCsv content, ← pfc))
          fun (rows, pfc) => FifoLog.checkRows rows (some pfc)
  | _ =>
      IO.eprintln usage
      pure 2
