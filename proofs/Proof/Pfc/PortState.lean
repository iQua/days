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

/-- The two closures that the host passes read one packet table and one
flow table: the class of a resident packet, and a flow's data priority. -/
structure Closures {C Q : Type} (look : Switch.ClassRead C) (c : C) (prio : Host.Priority Q) (q : Q)
    (read : PacketRead P) (ctx : P) (flows : FlowRead F) (fctx : F) : Prop where
  classes : ∀ {id d f}, read.call ctx id = ok (.Ok d) → flows.call fctx d.flow = ok (.Ok f) →
    look.call c id = (do
      let p ← f.packet_priority d.kind
      ok (.Ok (core.convert.num.FromUsizeU8.from p)))
  priority : ∀ {id f}, flows.call fctx id = ok (.Ok f) → prio.call q id = ok (.Ok f.priority)

end PfcControl.Reception
