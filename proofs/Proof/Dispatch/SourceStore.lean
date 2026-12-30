import Proof.Dispatch.SourceTick
import Proof.Dispatch.SavedWrites

/-! # Recording, storing and retiring packets at a host -/

namespace DispatchProof.SourceTick

open Aeneas Aeneas.Std Result RustTime
open Completion

abbrev Inv := StoreProof.StoreInv StoreProof.payloadOf
abbrev entries (x : Rust) := StoreProof.specOf StoreProof.storeView x.packets

/-- `y` is `x` with another packet store. -/
def Restored (x y : Rust) : Prop := ∃ ps, y = { x with packets := ps }

/-- Recording leaves the packet store alone. -/
theorem _root_.DispatchProof.Completion.Recorded.packets {x y : Rust} (h : Recorded x y) :
    y.packets = x.packets := by obtain ⟨_, _, _, _, rfl⟩ := h; rfl

/-- Recording a sourced packet changes only the observation fields. -/
theorem recorded {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.sourced sink x node packet = ok (status, y)) : Recorded x y := by
  unfold scalar.record.sourced at run
  obtain ⟨full, _, run⟩ := bound run
  split at run
  · obtain ⟨⟨r, z⟩, observe, run⟩ := bound run
    have head := observed observe
    cases r with
    | Err e =>
      obtain ⟨cf, again, run⟩ := bound run
      cases same again
      obtain ⟨_, back, run⟩ := bound run
      cases same run
      exact head
    | Ok _ =>
      obtain ⟨cf, again, run⟩ := bound run
      cases same again
      obtain ⟨⟨totals, back⟩, read, run⟩ := bound run
      obtain ⟨⟨r, i, j⟩, _, run⟩ := bound run
      cases same run
      cases same read
      exact head.trans ⟨_, _, _, _, rfl⟩
  · obtain ⟨⟨totals, back⟩, read, run⟩ := bound run
    obtain ⟨⟨r, i, j⟩, _, run⟩ := bound run
    cases same run
    cases same read
    exact ⟨_, _, _, _, rfl⟩

/-- A new packet becomes resident with the given source time. -/
theorem entered {x y : Rust} {packet : image.PacketDescriptor} {time : Option U64} (inv : Inv x.packets)
    (run : scalar.TransitionState.insert_packet x packet time = ok (.Ok (), y)) :
    entries x packet.id.val = none ∧ Restored x y ∧ Inv y.packets ∧
      entries y = (entries x).put packet.id.val ⟨packet, time.map (·.val), ⟨0, false⟩⟩ := by
  unfold scalar.TransitionState.insert_packet at run
  obtain ⟨⟨r, ps⟩, step, run⟩ := bound run
  cases same run
  have spec := StoreProof.shipped_enter_returned x.packets inv packet time packet.flow step
  unfold StoreSpec.enter at spec
  cases at' : entries x packet.id.val with
  | some e =>
    simp only [entries] at at'
    rw [at'] at spec
    obtain ⟨_, ran, _⟩ := spec
    cases same (step.symm.trans ran)
  | none =>
    simp only [entries] at at'
    rw [at'] at spec
    obtain ⟨t, ran, kept, view⟩ := spec
    cases same (step.symm.trans ran)
    exact ⟨rfl, ⟨_, rfl⟩, kept, view⟩

/-- A new packet has no saved length, and the other packets keep theirs. -/
theorem entered_saved {x y : Rust} {packet : image.PacketDescriptor} {time : Option U64} (inv : Inv x.packets)
    (run : scalar.TransitionState.insert_packet x packet time = ok (.Ok (), y)) :
    SwitchArm.saved y.packets = SwitchArm.saved x.packets := by
  unfold scalar.TransitionState.insert_packet at run
  obtain ⟨⟨r, ps⟩, step, run⟩ := bound run
  cases same run
  exact SwitchArm.enter_saved inv step

/-- A packet that ends keeps its saved length as long as it is stored, and so do the others. -/
theorem retired_saved {x y : Rust} {payload : event.PayloadId} (inv : Inv x.packets)
    (run : scalar.TransitionState.mark_terminal_mode false x payload = ok (.Ok (), y)) :
    ∀ p, entries y p ≠ none → SwitchArm.saved y.packets p = SwitchArm.saved x.packets p := by
  unfold scalar.TransitionState.mark_terminal_mode at run
  obtain ⟨⟨r, z⟩, mark, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true,
    ite_false] at run
  cases same run
  unfold scalar.TransitionState.mark_terminal at mark
  obtain ⟨⟨r, ps⟩, step, mark⟩ := bound mark
  cases same mark
  exact fun p at' => SwitchArm.terminal_saved inv step p fun none' => at' (by simp [StoreProof.specOf, none'])

/-- A terminal packet is released unless a transmitter still holds it. -/
theorem retired {x y : Rust} {payload : event.PayloadId} (inv : Inv x.packets)
    (run : scalar.TransitionState.mark_terminal_mode false x payload = ok (.Ok (), y)) :
    Restored x y ∧ Inv y.packets ∧
      StoreSpec.drop (entries x) payload.val false = .ok (entries y) := by
  unfold scalar.TransitionState.mark_terminal_mode at run
  obtain ⟨⟨r, z⟩, mark, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true,
    ite_false] at run
  cases same run
  unfold scalar.TransitionState.mark_terminal at mark
  obtain ⟨⟨r, ps⟩, step, mark⟩ := bound mark
  cases same mark
  have spec := StoreProof.shipped_terminal x.packets inv payload payload false
  cases dropped : StoreSpec.drop (entries x) payload.val false with
  | error e =>
    simp only [entries] at dropped
    rw [dropped] at spec
    obtain ⟨_, ran, _⟩ := spec
    cases same (step.symm.trans ran)
  | ok m =>
    simp only [entries] at dropped
    rw [dropped] at spec
    obtain ⟨t, ran, kept, view⟩ := spec
    cases same (step.symm.trans ran)
    exact ⟨⟨_, rfl⟩, kept, congrArg Except.ok view.symm⟩

end DispatchProof.SourceTick
