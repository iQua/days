import Proof.Adaptive.Search

/-! # A service counts at its launch size until completion -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result RustTime
open StoreProof (store_get residentInst copyInst payloadOf reads)

/-- When two senders coexist, only the one that launched the longer
packet has the other sender at the far end of its current link. -/
theorem Overlap.size {link r qs id bytes up cut more}
    (h : Overlap link r qs id bytes up cut more) :
    (r.transmitters = 1#u64 ∨ Serving qs id) ∧ bytes = r.before_trim.val ∨
    r.transmitters ≠ 1#u64 ∧ ¬ Serving qs id ∧ bytes = r.descriptor.size_bytes.val := by
  have count := h.count
  rcases h.position with ⟨_, toCut, before⟩ | ⟨_, later, noUp, noCut, after⟩
  · refine .inl ⟨?_, before⟩
    rcases h.sends with alone | together
    · exact .inl (UScalar.eq_of_val_eq (by simp [count, alone]))
    · exact .inr (h.target.mpr (by simp [toCut, together]))
  · refine .inr ⟨?_, ?_, after⟩
    · simp [count, later]
    · rw [h.target]
      simp [later, noUp, noCut]

theorem sent_bytes_refines : SentClaim := by
  intro x l id bytes inv launch
  obtain ⟨r, packet, age⟩ := launch
  unfold scalar.adaptive.TransitionState.sent_bytes
  rw [store_get residentInst copyInst payloadOf reads _ inv id, packet, bind_ok]
  rcases age with ⟨ordinary, size⟩ | ⟨changed, link, node, ss, up, cut, more, hl, hn, hs, overlap⟩
  · exact ⟨_, by simp [ordinary], size.symm⟩
  have state : x.switch_states.val[(UScalar.cast .Usize node.state_slot).val]? = some ss := by
    rwa [SprayProof.u32_to_usize_val]
  have nonzero : (r.before_trim != 0#u32) = true := bne_iff_ne.mpr changed
  simp only [nonzero, ↓reduceIte, lift, bind_ok, readVec hl, readVec hn, readVec state]
  obtain ⟨i, search, found⟩ := serving_queue ss.queues id
  rcases overlap.size with ⟨old, before⟩ | ⟨two, missing, after⟩
  · refine ⟨UScalar.cast .U64 r.before_trim, ?_, ?_⟩
    · by_cases alone : r.transmitters = 1#u64
      · simp only [alone, ↓reduceIte]
      have yes := found.mpr (old.resolve_left alone)
      simp only [alone, ↓reduceIte, search, bind_ok, yes]
    · exact (SprayProof.u32_to_u64_val _).trans before.symm
  · have no := mt found.mp missing
    exact ⟨r.descriptor.size_bytes, by simp only [two, ↓reduceIte, search, bind_ok, no], after.symm⟩

end AdaptiveProof
