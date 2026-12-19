import Lean
import Proof.Pfc.HostRoleWitness

/-! CI binds the kernel-checked host witness to scalar owner states,
raw descriptors, the two dispatch sequences and sender observations. -/

open Lean PfcControl.HostRole.Witness

deriving instance FromJson for EventRow
deriving instance FromJson for FlowRow
deriving instance FromJson for HeaderRow
deriving instance FromJson for PacketRow
deriving instance FromJson for ConfigRow
deriving instance FromJson for ControllerRow
deriving instance FromJson for PairRow
deriving instance FromJson for StateRow
deriving instance FromJson for TraceRow
deriving instance FromJson for Sender
deriving instance FromJson for PortRow
deriving instance FromJson for Service
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the host role capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println "PASS PFC host role"
  else if actual.sender ≠ captured.sender then
    throw (IO.userError "PFC sender capture mismatch")
  else
    throw (IO.userError "PFC service capture mismatch")
