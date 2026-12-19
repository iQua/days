import Proof.Pfc.CheckedQueue

/-! Shared reads for the control, queue and generator paths. A port owns
eight sets, each with the collection's actual length. Packet and flow
reads return the descriptors before classification. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics

abbrev Sets (S : Type) := Aeneas.Std.Array S 8#usize
abbrev Bits := Aeneas.Std.Array Bool 8#usize

variable {S : Type} {ops : pfc.reception.Controllers S} {sets : Sets S}
  {m : Pfc.PauseMask}

/-- The only read needed to classify every gate is each set's size. -/
def Counts {S : Type} (ops : pfc.reception.Controllers S) (sets : Sets S)
    (m : Pfc.PauseMask) : Prop :=
  ∀ i : Nat, i < 8 → ∃ s n, sets.val[i]? = some s ∧ ops.len s = ok n ∧
    n.val = (m.getD i []).length

private theorem bit (i : Nat) (n : Usize) (length : n.val = (m.getD i []).length) :
    (n != 0#usize) = !Pfc.eligible m i := by
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, UScalar.eq_equiv, length, Pfc.eligible]

private theorem fill (counts : Counts ops sets m) (bits : Bits) (i : Usize)
    (done : ∀ j : Nat, j < i.val → bits.val[j]? = some (!Pfc.eligible m j)) :
    ∃ out, pfc.reception.mask_loop ops sets bits i = ok out ∧ Switch.Mask out m := by
  rw [pfc.reception.mask_loop.eq_def]
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 from rfl]
  split
  case isFalse =>
    exact ⟨_, rfl, fun j hj => done j (by omega)⟩
  case isTrue =>
    rename_i hi
    obtain ⟨s, n, slot, count, len⟩ := counts i.val hi
    obtain ⟨updated, set, rfl⟩ :=
      Protocols.success (Array.update_spec bits i (n != 0#usize) (by simpa using hi))
    obtain ⟨next, add, eq⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change next.val = i.val + 1 at eq
    simp only [Array.index_usize, Array.getElem?_Usize_eq, slot, bind_ok, count, set, add]
    refine fill counts _ next ?_
    intro j hj
    rw [Array.set_val_eq]
    by_cases same : j = i.val
    · subst j
      rw [List.getElem?_set_self (by simpa using hi), bit i.val n len]
    · rw [List.getElem?_set_ne (Ne.symm same)]
      exact done j (by omega)
termination_by 8 - i.val
decreasing_by omega

/-- Every class gate is closed exactly when the corresponding set is nonempty. -/
theorem mask_refines (counts : Counts ops sets m) :
    ∃ bits, pfc.reception.mask ops sets = ok bits ∧ Switch.Mask bits m :=
  fill counts _ 0#usize (by simp)

abbrev PacketRead (T : Type) :=
  core.ops.function.Fn T PayloadId (core.result.Result PacketDescriptor ExecutionError)
abbrev FlowRead (T : Type) :=
  core.ops.function.Fn T FlowId (core.result.Result FlowDescriptor ExecutionError)

variable {P F : Type} {read : PacketRead P} {flows : FlowRead F}
  {ctx : P} {fctx : F} {id : PayloadId} {d : PacketDescriptor} {f : FlowDescriptor}

theorem class_read (packet : read.call ctx id = ok (.Ok d))
    (flow : flows.call fctx d.flow = ok (.Ok f)) :
    pfc.reception.class read flows id ctx fctx = (do
      let c ← f.packet_priority d.kind
      ok (.Ok (core.convert.num.FromUsizeU8.from c))) := by
  simp only [pfc.reception.class, packet, flow, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, lift]

theorem class_refines (packet : read.call ctx id = ok (.Ok d))
    (flow : flows.call fctx d.flow = ok (.Ok f)) :
    ∃ c, pfc.reception.class read flows id ctx fctx = ok (.Ok c) ∧
      c.val = Admission.packetClass f d.kind := by
  obtain ⟨c, run, eq, _⟩ := Admission.packet_priority_refines f d.kind
  rw [class_read packet flow, run]
  exact ⟨core.convert.num.FromUsizeU8.from c, by simp,
    (core.convert.num.FromUsizeU8.from_val_eq c).trans eq⟩

theorem missing_packet (packet : read.call ctx id = ok (.Err e)) (flows : FlowRead F) (fctx : F) :
    pfc.reception.class read flows id ctx fctx = ok (.Err e) := by
  simp [pfc.reception.class, packet, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem missing_flow (packet : read.call ctx id = ok (.Ok d))
    (flow : flows.call fctx d.flow = ok (.Err e)) :
    pfc.reception.class read flows id ctx fctx = ok (.Err e) := by
  simp [pfc.reception.class, packet, flow, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end PfcControl.Reception
