import Proof.Pfc.ValidatedTable
import Proof.Adaptive.Search

/-! # Requests from the ports of one switch

The same search is used by the checkpoint validator and by the two
publishers. Only the first matching ingress of a queue contributes.
The outer scan counts ports, including a port with SACK side state. -/

namespace PfcControl

open Aeneas Aeneas.Std Result RustTime
open AdaptiveProof (readVec readSlice)
open Validated (at_index increment bound)

def queuePfc (q : image.SwitchQueueState) : Option image.PfcQueueState :=
  match q.pfc with
  | some (.Pfc p) => some p
  | some (.PfcInt both) => some both.pfc
  | some (.Sack s) => s.pfc
  | _ => none

theorem queue_pfc (q : image.SwitchQueueState) : q.pfc_state = ok (queuePfc q) := by
  unfold image.SwitchQueueState.pfc_state image.SwitchLinkControl.pfc_in queuePfc
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _, _⟩) <;>
    first | rfl | simp [core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]

def atLink (q : image.SwitchQueueState) (l : event.LinkId) : Option image.PfcIngressState :=
  (queuePfc q).bind fun p => p.ingresses.val.find? fun m => m.controlled_link == l

def asks (l : event.LinkId) (p : Nat) (q : image.SwitchQueueState) : Bool :=
  (atLink q l).any fun m => (Admission.monitors m p).asserted

private theorem find_ingress (l : event.LinkId) (s : image.PfcQueueState) (i : Usize) :
    ∃ j, adaptive.port_asks_loop l s i = ok (s.ingresses, j) ∧
      ((s.ingresses.val.drop i.val).find? fun m => m.controlled_link == l) = s.ingresses.val[j.val]? := by
  rw [adaptive.port_asks_loop.eq_def]
  by_cases inside : i.val < s.ingresses.val.length
  · have test : i < alloc.vec.Vec.len s.ingresses := inside
    have at' := List.getElem?_eq_getElem inside
    simp only [test, ↓reduceIte, readVec (i := i) (v := s.ingresses) at', bind_ok,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, List.drop_eq_getElem_cons inside]
    by_cases eq : s.ingresses.val[i.val].controlled_link = l
    · refine ⟨i, ?_, ?_⟩
      · simp
        intro diff
        exact (diff ((UScalar.eq_equiv _ _).mp eq)).elim
      · rw [List.find?_cons_of_pos, at']
        exact beq_iff_eq.mpr eq
    obtain ⟨k, add, vk⟩ := increment i (Nat.lt_of_lt_of_le inside s.ingresses.property)
    obtain ⟨j, run, found⟩ := find_ingress l s k
    rw [vk] at found
    refine ⟨j, ?_, ?_⟩
    · simp [add, run]
      intro same
      exact (eq ((UScalar.eq_equiv _ _).mpr same)).elim
    · rw [List.find?_cons_of_neg]
      · exact found
      · exact fun h => eq (beq_iff_eq.mp h)
  · have past : ¬ i < alloc.vec.Vec.len s.ingresses := inside
    exact ⟨i, by simp [past], by rw [List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none (by omega)]; rfl⟩
termination_by s.ingresses.val.length - i.val
decreasing_by omega

/-- In particular there is no class-array read on an unmonitored link. -/
theorem port_asks_refines (q : image.SwitchQueueState) (l : event.LinkId) (p : Usize) :
    adaptive.port_asks q l p =
      match atLink q l with
      | none => ok false
      | some m => m.pause_asserted.index_usize p := by
  rw [adaptive.port_asks, queue_pfc, bind_ok, atLink]
  cases queuePfc q with
  | none => rfl
  | some s =>
    obtain ⟨j, run, found⟩ := find_ingress l s 0#usize
    rw [show (0#usize).val = 0 by rfl, List.drop_zero] at found
    simp only [run, bind_ok, uncurry_apply_pair, Option.bind_some, found]
    by_cases inside : j.val < s.ingresses.val.length
    · have test : j < alloc.vec.Vec.len s.ingresses := inside
      have at' := List.getElem?_eq_getElem inside
      simp only [test, ↓reduceIte, readVec (v := s.ingresses) (i := j) at', bind_ok, at']
    · have past : ¬ j < alloc.vec.Vec.len s.ingresses := inside
      simp only [past, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt inside)]

theorem port_asks_valid (q : image.SwitchQueueState) (l : event.LinkId) (p : Usize)
    (h : p.val < 8) : adaptive.port_asks q l p = ok (asks l p.val q) := by
  rw [port_asks_refines, asks]
  cases atLink q l with
  | none => rfl
  | some m => simp only [Admission.index_slot _ p h, Option.any_some, Admission.monitor_at _ p h]; rfl

private theorem asked {q : image.SwitchQueueState} {l : event.LinkId} {p : Usize} {b : Bool}
    (run : adaptive.port_asks q l p = ok b) : b = asks l p.val q := by
  rw [port_asks_refines] at run
  unfold asks
  cases row : atLink q l with
  | none => rw [row] at run; exact (ok.injEq.mp run).symm
  | some m =>
    simp only [row, Array.index_usize, Array.getElem?_Usize_eq] at run
    cases value : m.pause_asserted.val[p.val]? <;> simp [value] at run
    simp [Admission.monitors, value, run]

private theorem count_loop (qs : Slice image.SwitchQueueState) (l : event.LinkId) (p : Usize)
    (k i : Usize) (small : k.val ≤ i.val) :
    let step := adaptive.pause_requests_loop qs l p k i
    (∀ n, step = ok n → n.val = k.val + (qs.val.drop i.val).countP (asks l p.val)) ∧
      (p.val < 8 → ∃ n, step = ok n) := by
  dsimp only
  rw [adaptive.pause_requests_loop.eq_def]
  by_cases inside : i.val < qs.val.length
  · have test : i < Slice.len qs := inside
    have at' := List.getElem?_eq_getElem inside
    obtain ⟨j, add, inc⟩ := increment i (Nat.lt_of_lt_of_le inside qs.property)
    obtain ⟨more, plus, val⟩ := increment k (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt small inside) qs.property)
    have one := count_loop qs l p more j (by omega)
    have zero := count_loop qs l p k j (by omega)
    simp only [test, ↓reduceIte, readSlice (v := qs) (i := i) at', bind_ok, add, List.drop_eq_getElem_cons inside,
      List.countP_cons]
    constructor
    · intro n run
      obtain ⟨b, call, run⟩ := bound run
      rw [← asked call]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
        have eq := zero.1 n run
        rw [inc] at eq
        simpa using eq
      · simp only [↓reduceIte, plus, bind_ok] at run
        have eq := one.1 n run
        rw [inc, val] at eq
        simp only [↓reduceIte]
        omega
    · intro h
      rw [port_asks_valid _ _ _ h, bind_ok]
      cases asks l p.val qs.val[i.val] <;> simp only [Bool.false_eq_true, ↓reduceIte, plus, bind_ok]
      · exact zero.2 h
      · exact one.2 h
  · have past : ¬ i < Slice.len qs := inside
    simp [past, List.drop_eq_nil_of_le (Nat.le_of_not_lt inside)]
termination_by qs.val.length - i.val
decreasing_by all_goals omega

/-- The extracted counter terminates on all valid priorities and counts
    exactly the ports which assert this link and priority. -/
theorem pause_requests_refines (qs : Slice image.SwitchQueueState) (l : event.LinkId) (p : Usize) :
    (∀ n, adaptive.pause_requests qs l p = ok n → n.val = qs.val.countP (asks l p.val)) ∧
      (p.val < 8 → ∃ n, adaptive.pause_requests qs l p = ok n) := by
  simpa only [adaptive.pause_requests, show (0#usize).val = 0 by rfl, List.drop_zero, Nat.zero_add] using
    count_loop qs l p 0#usize 0#usize le_rfl

end PfcControl
