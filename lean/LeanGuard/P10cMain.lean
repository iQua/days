import LeanGuard.P10c.FifoEventLog

open LeanGuard.P10c.MechanismEventLog

def usage : String :=
  "usage: p10c_mechanisms_check <rate|pfc|drr|wrr|wfq|fifo> <events.csv> | p10c_mechanisms_check <wfq|fifo> <events.csv> <pfc_events.csv>"

def main (args : List String) : IO UInt32 := do
  match args with
  | [mechanism, path] =>
      let content ← IO.FS.readFile path
      let result :=
        match mechanism with
        | "rate" => RateLog.parseCsv content >>= RateLog.checkRows
        | "pfc" => PfcLog.parseCsv content >>= PfcLog.checkRows
        | "drr" => DrrLog.parseCsv content >>= DrrLog.checkRows
        | "wrr" => WrrLog.parseCsv content >>= WrrLog.checkRows
        | "wfq" => WfqLog.parseCsv content >>= (WfqLog.checkRows · none)
        | "fifo" => FifoLog.parseCsv content >>= (FifoLog.checkRows · none)
        | other => .error s!"invalid mechanism: {other}"
      match result with
      | .ok _ =>
          IO.println "ACCEPT"
          pure 0
      | .error error =>
          IO.eprintln s!"REJECT: {error}"
          pure 1
  | [mechanism, path, pfcPath] =>
      unless mechanism = "wfq" || mechanism = "fifo" do
        IO.eprintln usage
        return 2
      let content ← IO.FS.readFile path
      let pfcContent ← IO.FS.readFile pfcPath
      let result := do
        let pfc ← PfcLog.parseCsv pfcContent
        if mechanism = "wfq" then WfqLog.parseCsv content >>= (WfqLog.checkRows · (some pfc))
        else FifoLog.parseCsv content >>= (FifoLog.checkRows · (some pfc))
      match result with
      | .ok _ =>
          IO.println "ACCEPT"
          pure 0
      | .error error =>
          IO.eprintln s!"REJECT: {error}"
          pure 1
  | _ =>
      IO.eprintln usage
      pure 2
