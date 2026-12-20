import Proof.Roce.Run
import Proof.Roce.Admission
import Proof.Roce.Prior
import Proof.Roce.Opening

/-! Validation on the actual initial generator and the unedited,
individually validated owner states at the exclusive cuts. -/

namespace RoceProof.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def inventory : Inventory :=
  ⟨false, stop, some tick1.key.time_ns, some token,
    fun atTime => if atTime = none ∨ atTime = some tick1.key.time_ns then 1#usize else 0#usize,
    false, fun _ => 0#u64, true, some start.peer⟩

structure Good (p : Pair) : Prop where
  kind : p.g.kind = .Roce p.r
  noMark : p.peer.last_nack = none
  state : StateOk p.g p.r
  peer : peerOk p.g p.r p.peer
  ready : Ready p.r
  maximum : variableOk p.r
  resident : tokenOk p.g p.r token = true

def states := [start, sent, rewound, received, acknowledged, lastSent, lastReceived, complete]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem checkpoints : ∀ p ∈ states, Good p := by
  simp only [states, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine ⟨rfl, rfl, ?_, ⟨rfl, rfl⟩, ⟨rfl, ?_, ?_, ?_⟩, ?_, rfl⟩
    · constructor <;> first | rfl | decide +kernel
    · decide
    · first | exact fun _ => rfl | intro h; contradiction
    · intro h; contradiction
    · exact fun _ => by decide

theorem admitted : Admitted start.g start.r inventory := by
  have h := checkpoints start (by simp [states])
  exact ⟨h.state, ⟨token, rfl, h.resident⟩, rfl, rfl, by decide +kernel, rfl, rfl,
    by intro h; contradiction, rfl, ⟨start.peer, rfl, h.peer⟩⟩

theorem validated :
    RustTime.validate.qp.receiver start.r start.g.bytes_emitted start.peer = ok (.Ok ()) ∧
    RustTime.validate.qp.token start.g start.r inventory.resident = ok (.Ok ()) := by
  have h := checkpoints start (by simp [states])
  exact ⟨(receiver_refines _ _ _ h.state.mtu (by decide)).mpr h.peer,
    (token_refines _ _ _).mpr admitted.token⟩

theorem opening :
    senderState start.g start.r = RoceSpec.opening (senderConfig start.r) 0 false ∧
    receiverState start.peer = initialReceiver ∧
    DcqcnProof.state start.r.controller =
      LeanGuard.Days.Dcqcn.pristine (DcqcnProof.cfg start.r.controller.config) := by
  decide +kernel

end RoceProof.Witness
