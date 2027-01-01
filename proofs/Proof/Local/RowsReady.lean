import Proof.Local.RowsFrame
import Proof.Local.RowsTelemetry

/-! # A transmission start at a host uses a visible row -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open StoreProof (StoreInv payloadOf)

variable {HPCC S C : Bool} {R : Owed} {g k : State} {n : Node} {parent : event.Event} {children : alloc.vec.Vec event.Event}

/-- The packet removed by service was in the line supplied by the ready handler. -/
theorem service {position : Usize} (O : Owing R g k) (store : StoreInv payloadOf g.packets) (I : Lies R n g.hosts) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y ∧ StoreInv payloadOf x.packets ∧ R.at n a.2.val = none)
      (scalar.host.TransitionState.host_service g n (home n) position) (scalar.host.TransitionState.host_service k n (home n) position) := by
  unfold scalar.host.TransitionState.host_service
  walk <;> exact I.lent ‹_› _ ((take_took ‹_›).2 _ rfl).2.1


theorem serve_host {position : Usize} {out} (O : Owing R g k) (store : StoreInv payloadOf g.packets) (I : Lies R n g.hosts) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (HostArm.serve HPCC S C g n parent (home n) position children out) (HostArm.serve HPCC S C k n parent (home n) position children out) := by
  unfold HostArm.serve
  have := @service R
  have := @start_id R
  walk

/-- The two calls make the same choice, build the same frame if needed, and move the same reply. -/
@[agree] theorem host_ready {out} (O : Owing R g k) (store : StoreInv payloadOf g.packets)
    (own : Undue R n g parent.payload .HostTxReady) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (scalar.host.TransitionState.host_tx_ready HPCC S C g n parent children out)
      (scalar.host.TransitionState.host_tx_ready HPCC S C k n parent children out) := by
  rw [starts_as, starts_as]
  unfold startOf
  have I : Lies R n g.hosts := own.1
  have := @host_choice R
  have := @next_round R
  have := @host_frame S R
  have := @serve_host HPCC S C R
  have wait (hs) (L : Lies R n hs) : Waited R n { g with hosts := hs } := ⟨L, own.2⟩
  walk
  exact own.2 _ ‹_›

end LocalProof.Rows
