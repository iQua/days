import Proof.Pfc.ValidatedRecord
import Proof.Pfc.Requests

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control

abbrev Held (B : Type) := core.ops.function.Fn B (Usize × NodeId) Bool
abbrev History (H : Type) := core.ops.function.Fn H LaneClass (Slice Bool)

private theorem replay (initial paused : Bool) (xs : Slice Bool)
    (run : (if xs.val.length = 0 then ok initial else do
      let i ← xs.len - 1#usize
      xs.index_usize i) = ok paused) :
    xs.val.foldl (fun _ b => b) initial = paused := by
  rcases List.eq_nil_or_concat' xs.val with empty | ⟨before, last, full⟩
  · simpa [empty] using run
  have nonempty : xs.val.length ≠ 0 := by simp [full]
  rw [ite_eq_right nonempty] at run
  obtain ⟨i, sub, row⟩ := bound run
  obtain ⟨j, eq, diff, _⟩ :=
    Protocols.success (Usize.sub_spec (x := xs.len) (y := 1#usize) (by scalar_tac))
  have atEnd := read row
  rw [eq, ok.injEq] at sub
  subst i
  simp only [Slice.len_val, Slice.length, show (1#usize).val = 1 by rfl, full,
    List.length_append, List.length_singleton, Nat.add_sub_cancel] at diff
  rw [diff, full, List.getElem?_append_right le_rfl] at atEnd
  simpa [full, List.foldl_append] using atEnd

variable {B H : Type} {held : Held B} {history : History H} {b : B} {hist : H}
  {owner : NodeId} {m : PfcIngressState}

/-- A monitor can stay below XOFF while another port is holding the
    same link. This is the only extra case of the comparison. -/
def Agrees (qs : Slice SwitchQueueState) (m : PfcIngressState) (p : Nat)
    (initial : Bool) (xs : List Bool) : Prop :=
  reconciled initial (Admission.monitors m p).asserted xs ∨
    (reconciled initial true xs ∧ qs.val.length ≠ 1 ∧ qs.val.any (asks m.controlled_link p))

variable {qs : Slice SwitchQueueState}

private theorem consistent (p : Usize) (h : p.val < 8) (initial : Bool) (xs : Slice Bool)
    (holding : held.call b (p, owner) = ok initial)
    (pending : history.call hist (m.control_channel_index, UScalar.cast .U8 p) = ok xs)
    (enabled : (Admission.monitors m p.val).xoff ≠ 0)
    (i : Usize) (le : i.val ≤ p.val)
    (run : mismatch_loop held history owner qs m b hist i = ok none) :
    Agrees qs m p.val initial xs.val := by
  have hi := le.trans_lt h
  rw [mismatch_loop] at run
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 by rfl, hi, ↓reduceIte,
    Admission.index_slot _ i hi, bind_ok, lift, bne_iff_ne] at run
  rcases Nat.eq_or_lt_of_le le with same | lt
  · have eq := (UScalar.eq_equiv _ _).mpr same
    subst i
    rw [Admission.monitor_at _ p h] at enabled
    have on : m.xoff_threshold_bytes.val[p.val]'(by simpa using h) ≠ 0#u64 := by
      rw [Ne, UScalar.eq_equiv]
      exact enabled
    simp only [ite_eq_left on, pending, bind_ok, core.slice.Slice.is_empty,
      Slice.length, decide_eq_true_eq, holding] at run
    obtain ⟨paused, pick, run⟩ := bound run
    have exactBit := replay initial paused xs pick
    split at run
    · split at run
      · rename_i active
        split at run
        · simp at run
        rename_i multi
        obtain ⟨n, count, run⟩ := bound run
        split at run
        · simp at run
        rename_i nz
        have many := (pause_requests_refines qs m.controlled_link p).1 n count
        have pos : 0 < qs.val.countP (asks m.controlled_link p.val) := by
          rw [← many]
          exact Nat.pos_of_ne_zero (fun z => nz ((UScalar.eq_equiv _ _).mpr z))
        refine .inr ⟨beq_iff_eq.mpr (exactBit.trans active), ?_, ?_⟩
        · exact fun one => multi ((UScalar.eq_equiv _ _).mpr (by rw [Slice.len_val]; exact one))
        · exact List.any_eq_true.mpr (List.countP_pos_iff.mp pos)
      · simp at run
    · rename_i same
      apply Or.inl
      rw [Admission.monitor_at _ p h]
      exact beq_iff_eq.mpr (exactBit.trans (not_ne_iff.mp same))
  · obtain ⟨next, inc, succ⟩ := increment i (by scalar_tac)
    have proceed := consistent p h initial xs holding pending enabled next (by omega)
    split at run
    · obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      split at run
      · split at run
        · split at run
          · simp at run
          obtain ⟨_, _, run⟩ := bound run
          split at run
          · simp at run
          · simp only [inc, bind_ok] at run
            exact proceed run
        · simp at run
      · simp only [inc, bind_ok] at run
        exact proceed run
    · simp only [inc, bind_ok] at run
      exact proceed run
termination_by p.val - i.val
decreasing_by omega

/-- Acceptance replays the actual ordered bits, including the case of
no pending assignments at all and any repeated idempotent assignments. -/
theorem mismatch_free (p : Usize) (h : p.val < 8) (initial : Bool) (xs : Slice Bool)
    (holding : held.call b (p, owner) = ok initial)
    (pending : history.call hist (m.control_channel_index, UScalar.cast .U8 p) = ok xs)
    (enabled : (Admission.monitors m p.val).xoff ≠ 0)
    (run : mismatch held history owner qs m b hist = ok none) :
    Agrees qs m p.val initial xs.val :=
  consistent p h initial xs holding pending enabled 0#usize (Nat.zero_le _) run

end PfcControl.Validated
