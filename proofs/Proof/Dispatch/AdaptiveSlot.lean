import Proof.Dispatch.AdaptiveDecision

/-! # Identifying an output queue from a successful port search

The result can be read without a separate premise about the coverage
of the link table. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion

variable {l : event.LinkId} {i : Usize} {s : Slice image.SwitchQueueState}

private theorem different (a : Option event.LinkId) (l : event.LinkId) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption event.LinkId.Insts.CoreCmpPartialEqLinkId)
      a (some l) = ok (decide (a ≠ some l)) := by
  cases a <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, UScalar.eq_equiv]

private theorem seek (k : Usize) (run : scalar.egress_slot_loop s l k = ok i)
    (inside : i.val < s.val.length) :
    ∃ q, s.val[i.val]? = some q ∧ q.egress_link = some l := by
  rw [scalar.egress_slot_loop.eq_def] at run
  by_cases lt : k.val < s.val.length
  · have test : k < Slice.len s := lt
    have here := List.getElem?_eq_getElem lt
    simp only [test, ↓reduceIte, readSlice (v := s) (i := k) here, bind_ok, different,
      decide_eq_true_eq, ne_eq] at run
    split at run
    · obtain ⟨n, add, val⟩ := StoreProof.succ_usize k (Nat.le_trans lt s.property)
      rw [add, bind_ok] at run
      exact seek n run inside
    · rename_i hit
      cases same run
      exact ⟨_, here, not_not.mp hit⟩
  · have test : ¬ k < Slice.len s := lt
    simp only [test, ↓reduceIte] at run
    cases same run
    exact (lt inside).elim
termination_by s.val.length - k.val

theorem addressed {qs : Queues} (run : scalar.port_slot qs.deref (some l) = ok i)
    (inside : i.val < qs.val.length) :
    ∃ q, qs.val[i.val]? = some q ∧ q.egress_link = some l := by
  have found := seek (s := qs.deref) (l := l) (i := i) 0#usize run (by rwa [viewVec])
  rwa [viewVec] at found

end DispatchProof.AdaptiveArm
