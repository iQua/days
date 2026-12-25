import Proof.Pfc.ReceptionHost
import Proof.Pfc.ReceptionWitnessSwitch

/-! A RESUME that reaches a host in a live run. It frees the class of a RoCE
sender, so the call reports a release and the card of the host asks who sends
next. -/

namespace PfcControl.Reception.Witness.Host

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open alloc.vec (Vec)
open LeanGuard.Days.Semantics

def input : Input :=
  ⟨⟨1#u64, .Host, 1#u32⟩, ⟨480512#u64, 0#u16, 7#u64, 181#u64⟩, 1#u64, 2541#u64,
    false, 124#u64, none, ⟨[7#u64], by simp, by simp; scalar_tac⟩, [], Nat.zero_le _, false⟩

private theorem freed : released input.port input.frame = true := by
  have held : Pfc.eligible input.mask 3 = false := by simp [Pfc.eligible, Input.mask, input]
  have after : Pfc.eligible (input.frame.maskAfter input.mask) 3 = true := by
    simp [Pfc.eligible, Frame.maskAfter, Pfc.applyControl, Input.frame, Input.mask, input]
  change ((!Pfc.eligible input.mask 3) && Pfc.eligible (input.frame.maskAfter input.mask) 3) = true
  rw [held, after]
  rfl

/-- The call edits the sets, returns the row of the edit and reports the release. -/
def Realized (c : Capture) : Prop :=
  c = input.capture ∧ ∃ row after,
    pfc.reception.host OrderedSet.ops input.event input.header input.sets = ok ((row, true), after) ∧
    Switch.RecordView row (step input.port input.frame).record ∧
    Holds OrderedSet.ids after (input.frame.maskAfter input.mask)

theorem applies : Realized input.capture := by
  have small : input.held.values.length < Usize.max := by simp [input]; scalar_tac
  obtain ⟨row, after, run, record, held⟩ :=
    host_refines OrderedSet.model (input.wire rfl) input.state.mask (input.room small)
  exact ⟨rfl, row, after, freed ▸ run, record, held⟩

end PfcControl.Reception.Witness.Host
