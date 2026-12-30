import Proof.Local.Chosen
import Proof.Local.RowsRoce

/-! # Identify the resident payload of a successful lookup or transmission start -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {R : Owed} {g k : State} {p : event.PayloadId}

@[agree] theorem packet_id (O : Owing R g k) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets) :
    Follow (Tries fun a b => a = b ∧ a.id = p) (scalar.TransitionState.packet g p) (scalar.TransitionState.packet k p) := by
  rw [O.rest]
  rintro r run ⟨a, rfl⟩
  exact ⟨_, run, a, a, rfl, rfl, rfl, read_id store run⟩

@[agree] theorem start_id {node : event.NodeId} (O : Owing R g k) (store : StoreProof.StoreInv StoreProof.payloadOf g.packets) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y ∧ a.id = p) (scalar.TransitionState.start_transmission g node p) (scalar.TransitionState.start_transmission k node p) := by
  rintro ⟨r, x⟩ run ⟨a, rfl⟩
  obtain ⟨b, two, a', b', i, j, eq, B⟩ := start_transmission O _ run ⟨a, rfl⟩
  refine ⟨b, two, a', b', i, j, eq, B, ?_⟩
  cases i
  unfold scalar.TransitionState.start_transmission at run
  obtain ⟨⟨_, _⟩, one, run⟩ := bound run
  cases same run; exact started_id store one

end LocalProof.Rows
