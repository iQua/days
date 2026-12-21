import Lean
import Proof.Dispatch.RecordedCut
import Proof.Dispatch.PortRun

open Lean DispatchProof.Tcp

deriving instance FromJson for Snapshot
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a Scalar dispatch capture")
  let actual ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson? (α := Capture))
  if h : actual = capture then
    have _completion := h ▸ completion
    have _service := h ▸ service_pair
    have _channel := h ▸ channel_created
    have _prefix := h ▸ tcp_projection
    have _record := h ▸ recorded_cut
    have _hot := h ▸ port_cut true
    have _ordinary := h ▸ port_cut false
    IO.println s!"PASS 2 Scalar cuts with {actual.after.trace.length} TCP departures and 1 FIFO service pair"
  else
    throw (IO.userError s!"Scalar dispatch capture mismatch {repr actual}")
