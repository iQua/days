import LeanGuard.Days.TcpWitness
import LeanGuard.Days.TransportStages
import LeanGuard.Days.DcqcnWitness
import LeanGuard.Days.RoceWitness

namespace LeanGuard.Days.Transport

/-- Parse and replay all transport witnesses in `dir`, returning the verified `Trace`. -/
def readAndCheck (dir : String) : IO (Except String Trace) := do
  let read := fun (stem : String) => IO.FS.readFile (System.FilePath.mk dir / (stem ++ ".csv"))
  let trace := readTrace (← read "run") (← read "flows") (← read "links") (← read "sources") (← read "events")
    (← read "packets") (← read "senders")
  let stages ← read "stages"
  let progress ← read "progress"
  let controllers ← read "controllers"
  let dcqcn ← read "dcqcn"
  let np ← read "dcqcn_receivers"
  let sender ← read "roce_sender"
  let receiver ← read "roce_receiver"
  let pfc ← read "pfc"
  let roce ← read "roce"
  let rx ← read "roce_receivers"
  let control ← read "tcp_events"
  let tcp ← read "tcp"
  let tcpRx ← read "tcp_receivers"
  let ledger ← read "ledger"
  return do
    let t ← checkStages (← trace) stages progress
    let rows ← DcqcnEventLog.parseCsv dcqcn true
    if !rows.isEmpty then DcqcnEventLog.checkRows rows
    let rates ← DcqcnWitness.check t controllers np rows
    RoceWitness.check t sender receiver pfc roce rx rows rates
    TcpWitness.check t control tcp tcpRx ledger
    return t

/-- All transport families in one Scalar Full witness directory share the same packet
namespace, dispatch order and cut. Companion files are required even when header-only. -/
def checkDirectory (dir : String) : IO UInt32 := do
  match ← readAndCheck dir with
  | .ok _ => IO.println "ACCEPT"; return 0
  | .error error => IO.eprintln s!"REJECT: {error}"; return 1

end LeanGuard.Days.Transport
