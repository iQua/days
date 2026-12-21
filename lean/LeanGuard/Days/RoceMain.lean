import LeanGuard.Days.TransportMain
import LeanGuard.Days.DcqcnEventLog
import LeanGuard.Days.RoceEventLog
import LeanGuard.Days.RoceSelectiveEventLog
import LeanGuard.Days.RoceStages

open LeanGuard.Shared (parseDecimal?)
open LeanGuard.Days.RoceEventLog

def usage : String :=
  "usage: days_roce_check witnesses <directory>\n" ++
  "       days_roce_check receiver <roce_receiver.csv>\n" ++
  "       days_roce_check sender <roce_sender.csv> <dcqcn.csv> --pfc <pfc.csv> [--horizon-ns <ns>] [<stop_time_ns>]\n" ++
  "       days_roce_check trace <roce_sender.csv> <roce_receiver.csv> <dcqcn.csv> --pfc <pfc.csv> [--horizon-ns <ns>] [--collective <collective.csv>] [<stop_time_ns>]\n" ++
  "  <dcqcn.csv> is the dcqcn_transitions_csv of the same run: each queue pair's controller\n" ++
  "  transitions, at the sender rows that make them (the sender's rate and status).\n" ++
  "  <pfc.csv> is the required pfc_transitions_csv of the same run (header-only without PFC).\n" ++
  "  The checker matches pauses and resumes for the sender log's data_class against\n" ++
  "  the host PAUSE and RESUME records in that log.\n" ++
  "  --horizon-ns <ns> checks a prefix of a run: the logs hold exactly its events with\n" ++
  "  time_ns < <ns>; pending events at or after it need not have fired.\n" ++
  "  --collective <collective.csv> (trace mode) is the collective_transitions_csv of the same run:\n" ++
  "  each RoCE stage's queue pair starts at its release and completes its successor's prerequisite.\n" ++
  "  The sender log must carry every column the executor writes. The checker names and\n" ++
  "  rejects missing columns. No other sender format is read.\n" ++
  "  <stop_time_ns> is the image's stop_time_ns, which no CSV records; when omitted, one stop\n" ++
  "  time must fit every armed and stopped pacer decision in the log."

/-- The optional arguments after the logs, in any order: `--pfc <path>`, `--horizon-ns <ns>`,
`--collective <path>` (trace mode only) and a stop time, each at most once. -/
structure Options where
  pfc : Option String := none
  horizon : Option Nat := none
  collective : Option String := none
  stop : Option Nat := none

def parseOptions : List String → Option Options
  | [] => some {}
  | "--pfc" :: path :: rest => do
      let options ← parseOptions rest
      if options.pfc.isSome then none else some { options with pfc := some path }
  | "--collective" :: path :: rest => do
      let options ← parseOptions rest
      if options.collective.isSome then none else some { options with collective := some path }
  | "--horizon-ns" :: value :: rest => do
      let horizon ← parseDecimal? value
      let options ← parseOptions rest
      if options.horizon.isSome then none else some { options with horizon := some horizon }
  | value :: rest => do
      let stop ← parseDecimal? value
      let options ← parseOptions rest
      if options.stop.isSome then none else some { options with stop := some stop }

def readPfc (path : Option String) :
    IO (Except String (Option (List LeanGuard.Days.MechanismEventLog.PfcLog.Row))) := do
  match path with
  | none => pure (.ok none)
  | some path =>
      let content ← IO.FS.readFile path
      let rows := LeanGuard.Days.MechanismEventLog.PfcLog.parseCsv content (allowEmpty := true)
      pure (inRole "pfc" (some <$> rows))

def report (result : Except String Unit) : IO UInt32 :=
  match result with
  | .ok _ => do
      IO.println "ACCEPT"
      pure 0
  | .error error => do
      IO.eprintln s!"REJECT: {error}"
      pure 1

def parseError (error : String) : IO UInt32 := do
  IO.eprintln error
  pure 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["witnesses", dir] => LeanGuard.Days.Transport.checkDirectory dir
  | ["receiver", path] =>
      let content ← IO.FS.readFile path
      match parseReceiverCsv content with
      | .error error => parseError error
      | .ok rows => report (checkReceiverRows rows)
  | ["selective-receiver", path] =>
      let content ← IO.FS.readFile path
      match LeanGuard.Days.RoceSelectiveEventLog.parseReceiverCsv content with
      | .error error => parseError error
      | .ok rows => report (LeanGuard.Days.RoceSelectiveEventLog.checkReceiverRows rows)
  | ["selective-trace", senderPath, receiverPath, dcqcnPath] =>
      let sender ← IO.FS.readFile senderPath
      let receiver ← IO.FS.readFile receiverPath
      let dcqcn ← IO.FS.readFile dcqcnPath
      let parsed := do
        let s ← inRole "selective-sender" (LeanGuard.Days.RoceSelectiveEventLog.parseSenderCsv sender)
        let r ← inRole "selective-receiver" (LeanGuard.Days.RoceSelectiveEventLog.parseReceiverCsv receiver)
        let d ← inRole "dcqcn" (LeanGuard.Days.DcqcnEventLog.parseCsv dcqcn (allowEmpty := true))
        pure (s, r, d)
      match parsed with
      | .error error => parseError error
      | .ok (s, r, d) => report (LeanGuard.Days.RoceSelectiveEventLog.checkSelectiveTrace s r d)
  | "sender" :: senderPath :: dcqcnPath :: rest =>
      match parseOptions rest with
      | none =>
          IO.eprintln usage
          pure 2
      | some options =>
          -- The collective joins need the receiver log too: trace mode only.
          if options.collective.isSome then
            IO.eprintln usage
            return 2
          let sender ← IO.FS.readFile senderPath
          let dcqcn ← IO.FS.readFile dcqcnPath
          let pfc ← readPfc options.pfc
          let parsed := do
            let senderRows ← inRole "sender" (parseSenderCsv sender)
            let dcqcnRows ← inRole "dcqcn"
              (LeanGuard.Days.DcqcnEventLog.parseCsv dcqcn (allowEmpty := true))
            let pfcRows ← pfc
            pure (senderRows, dcqcnRows, pfcRows)
          match parsed with
          | .error error => parseError error
          | .ok (senderRows, dcqcnRows, pfcRows) =>
              report do
                unless dcqcnRows.isEmpty do
                  inRole "dcqcn" (LeanGuard.Days.DcqcnEventLog.checkRows dcqcnRows)
                checkSenderRows options.stop options.horizon senderRows dcqcnRows pfcRows
  | "trace" :: senderPath :: receiverPath :: dcqcnPath :: rest =>
      match parseOptions rest with
      | none =>
          IO.eprintln usage
          pure 2
      | some options =>
          let sender ← IO.FS.readFile senderPath
          let receiver ← IO.FS.readFile receiverPath
          let dcqcn ← IO.FS.readFile dcqcnPath
          let pfc ← readPfc options.pfc
          let collective ←
            match options.collective with
            | none => pure none
            | some path => some <$> IO.FS.readFile path
          let parsed := do
            let senderRows ← inRole "sender" (parseSenderCsv sender)
            let receiverRows ← inRole "receiver" (parseReceiverCsv receiver)
            let dcqcnRows ← inRole "dcqcn"
              (LeanGuard.Days.DcqcnEventLog.parseCsv dcqcn (allowEmpty := true))
            let pfcRows ← pfc
            let stages ← collective.mapM fun content => inRole "collective"
              (LeanGuard.Days.CollectiveEventLog.parseCsv content (allowEmpty := true))
            pure (senderRows, receiverRows, dcqcnRows, pfcRows, stages)
          match parsed with
          | .error error => parseError error
          | .ok (senderRows, receiverRows, dcqcnRows, pfcRows, stages) =>
              report do
                unless dcqcnRows.isEmpty do
                  inRole "dcqcn" (LeanGuard.Days.DcqcnEventLog.checkRows dcqcnRows)
                let stop := options.stop.orElse (fun _ => stages.bind fun rs => rs.head?.map (·.stopTimeNs))
                checkTrace stop options.horizon senderRows receiverRows dcqcnRows pfcRows
                if let some rows := stages then
                  LeanGuard.Days.RoceStages.checkStages stop options.horizon rows senderRows receiverRows
  | _ =>
      IO.eprintln usage
      pure 2
