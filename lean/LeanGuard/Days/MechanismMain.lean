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
          let result := do
            let records ← TailDropLog.parseCsv content
            let pfc ← pfcContent.mapM (PfcLog.parseCsv · (allowEmpty := true))
            let fifo ← fifoContent.mapM (FifoLog.parseCsv · (allowEmpty := true))
            TailDropLog.checkRows records pfc fifo
          runOutcome result
  | [mechanism, path] =>
      let content ← IO.FS.readFile path
      let result :=
        match mechanism with
        | "rate" => RateLog.parseCsv content >>= RateLog.checkRows
        | "pfc" => PfcLog.parseCsv content >>= PfcLog.checkComplete
        | "drr" => DrrLog.parseCsv content >>= DrrLog.checkRows
        | "wrr" => WrrLog.parseCsv content >>= WrrLog.checkRows
        | "wfq" => WfqLog.parseCsv content >>= (WfqLog.checkRows · none)
        | "fifo" => FifoLog.parseCsv content >>= (FifoLog.checkRows · none)
        | other => .error s!"invalid mechanism: {other}"
      runOutcome result
  | ["ecmp", eventsPath, manifestPath] =>
      let eventsContent ← IO.FS.readFile eventsPath
      let manifestContent ← IO.FS.readFile manifestPath
      let result := do
        let manifest ← EcmpLog.parseManifestCsv manifestContent
        let records ← EcmpLog.parseEventsCsv eventsContent
        EcmpLog.checkRows manifest records
      runOutcome result
  | [mechanism, path, pfcPath] =>
      unless mechanism = "wfq" || mechanism = "fifo" do
        IO.eprintln usage
        return 2
      let content ← IO.FS.readFile path
      let pfcContent ← IO.FS.readFile pfcPath
      let result := do
        let pfc ← PfcLog.parseCsv pfcContent (allowEmpty := true)
        if mechanism = "wfq" then WfqLog.parseCsv content >>= (WfqLog.checkRows · (some pfc))
        else FifoLog.parseCsv content >>= (FifoLog.checkRows · (some pfc))
      runOutcome result
  | _ =>
      IO.eprintln usage
      pure 2
