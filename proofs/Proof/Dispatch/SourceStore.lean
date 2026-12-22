import Proof.Dispatch.SourceTick

/-! # The store part of a source's pacing tick, on the shipped code

`TransitionState::store_tick` (`executor/src/scalar/host.rs`) follows the host
part of a rate or DCQCN tick. The packet that left gets its source time and is
recorded. A token with no further tick is released. The next tick's fresh
token becomes resident. This file covers runs without spraying. -/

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

/-- The packet that leaves takes its source time. -/
theorem dated {x y : Rust} {payload : event.PayloadId} {time : U64} (inv : Inv x.packets)
    (run : scalar.TransitionState.set_source_time x payload time = ok (.Ok (), y)) :
    ∃ e, entries x payload.val = some e ∧ Restored x y ∧ Inv y.packets ∧
      entries y = (entries x).put payload.val { e with sourceTime := some time.val } := by
  unfold scalar.TransitionState.set_source_time at run
  obtain ⟨⟨o, back⟩, read, run⟩ := bound run
  obtain ⟨back', read', _, write⟩ := StoreProof.packet_store_ops.get_mut x.packets payload inv
  change packet_store.PacketStore.get_mut _ _ x.packets payload = _ at read'
  rw [read] at read'
  obtain ⟨found, rfl⟩ := Prod.mk.inj (same read')
  cases o with
  | none => cases same run
  | some r =>
    cases same run
    have here : StoreProof.storeView x.packets payload.val = some r := found.symm
    have key := StoreProof.packet_store_ops.keys _ inv _ _ here
    obtain ⟨kept, view⟩ := write { r with source_time_ns := some time }
      (UScalar.eq_of_val_eq key) (by rw [here]; simp)
    refine ⟨StoreProof.entryOf r, by simp [entries, StoreProof.specOf, here], ⟨_, rfl⟩, kept, ?_⟩
    funext k
    simp only [entries, StoreProof.specOf, view, StoreSpec.Map.put]
    split <;> simp [StoreProof.entryOf]

/-- Recording a sourced packet changes only the observation fields. -/
theorem recorded {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.sourced sink x node packet = ok (status, y)) : Recorded x y := by
  unfold scalar.record.sourced at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨z, first, run⟩ := bound run
  have head : Recorded x z := by
    split at first
    · exact observed first
    · cases same first; exact .refl x
  obtain ⟨⟨totals, back⟩, read, run⟩ := bound run
  obtain ⟨⟨r, i, j⟩, _, run⟩ := bound run
  cases same run
  refine head.trans ?_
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

/-- A token with no further tick is terminal, and released unless it is still on the wire. -/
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

/-- The packet table after the token itself is settled: it left, it retired, or it
    carries the next tick. -/
def Token (before after : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (token : Nat)
    (time : U64) (emitted terminal : Bool) : Prop :=
  if emitted then ∃ e, before token = some e ∧
    after = before.put token { e with sourceTime := some time.val }
  else if terminal then StoreSpec.drop before token false = .ok after
  else after = before

/-- The packet table after the next tick's fresh token enters. -/
def Enters (before after : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) :
    Option image.PacketDescriptor → Prop
  | none => after = before
  | some f => before f.id.val = none ∧ after = before.put f.id.val ⟨f, none, ⟨0, false⟩⟩

end DispatchProof.SourceTick
