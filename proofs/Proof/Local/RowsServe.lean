import Proof.Local.RowsSelect

/-! # Serving a high trimming queue or an ordinary switch queue -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {HPCC S T : Bool} {F : Rows} {R : Owed} {g k : State} {n : Node} {parent : event.Event} {port : scalar.switch.SwitchPort}

open StoreProof (StoreInv payloadOf)
open scalar.switch.TransitionState

/-- Retain the actual port read so that the high queue can be identified in the full line. -/
theorem read_trim {q : image.SwitchQueueState} {j : Nat} :
    Follow (Calls fun a b => a = b ∧ q.trim_state = ok a) q.trim_state
      (image.SwitchQueueState.trim_state { q with pfc := filterLink F j q.pfc }) := by
  intro a run _
  obtain ⟨b, run', eq⟩ := trim_state (F := F) (j := j) _ run trivial
  exact ⟨b, run', eq, run⟩

@[agree] theorem high {head} (O : Owing R g k) (store : StoreInv payloadOf g.packets) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y ∧ a.packet.id = head)
      (serve_high S g parent port head) (serve_high S k parent port head) := by
  unfold serve_high
  walk
  exact started_id store ‹_›

@[agree] theorem serve_port (O : Owing R g k) (store : StoreInv payloadOf g.packets)
    (own : Waiting F port.state_slot.val port.queue_slot.val g) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y ∧ Clear F a)
      (serve HPCC S T g n parent port) (serve HPCC S T k n parent port) := by
  unfold serve
  have := @read_trim
  walk
  cases ‹some _ = some _›
  exact own _ _ ‹_› ‹_› _ (header_waits ‹_› ‹_›)

end LocalProof.Rows
