import Proof.Trees.Admission
import Proof.Collective.Entries

/-! The compiler's compact adjacency index, cyclic displacement and exact predecessor keys. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof
open DependencySpec (treePosition)

abbrev Branch := days_executor.trees.Branch

def Packed (b : Branch) (p : Profile) (k r : Nat) : Prop :=
  b.parent.val = parent p k r ∧
  b.children.val.map (·.val) = children p k r ++ List.replicate (3 - (children p k r).length) (2^32-1)

structure Shape (p : Profile) (key : CollectiveProof.Key) (c : U32) (bs : alloc.vec.Vec Branch) : Prop where
  valid : p.Valid
  fits : p.fits = true
  algorithm : key.algorithm = .TreeAllReduce
  ranks : key.flow_count.val = p.ranks
  channels : c.val = p.channels
  shape : key.shape = some (.Trees c bs)
  atRank : ∀ k r, r < p.ranks → ∃ b, bs.val[(k%2)*p.ranks+r]? = some b ∧ Packed b p k r

variable {p : Profile} {key : CollectiveProof.Key} {c : U32} {bs : alloc.vec.Vec Branch}

theorem Shape.plan (h : Shape p key c bs) :
    scenario.compile.trees.plan key = ok (c, alloc.vec.Vec.deref bs) := by
  simp [scenario.compile.trees.plan, h.shape]

theorem branch_at (h : Shape p key c bs) (n k r : U32) (hn : n.val = p.ranks)
    (hr : r.val < p.ranks) :
    ∃ m base i b, k % 2#u32 = ok m ∧ m * n = ok base ∧ base + r = ok i ∧
      Slice.index_usize (alloc.vec.Vec.deref bs) (UScalar.cast .Usize i) = ok b ∧
      Packed b p k.val r.val := by
  obtain ⟨_,_,_,_,_,_,small,_⟩ := bounds h.fits
  obtain ⟨m, hm, mv⟩ := success (UScalar.rem_spec k (y := 2#u32) (by scalar_tac))
  have ml : m.val ≤ 1 := by simp at mv; omega
  have bnd := Nat.mul_le_mul_right n.val ml
  obtain ⟨base, hb, bv⟩ := success (UScalar.mul_spec (x := m) (y := n) (by scalar_tac))
  obtain ⟨i, hi, iv⟩ := success (UScalar.add_spec (x := base) (y := r) (by scalar_tac))
  have ix : (UScalar.cast .Usize i).val = k.val%2*p.ranks+r.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), iv, bv, hn, mv]
    rfl
  obtain ⟨b, get, pack⟩ := h.atRank k.val r.val hr
  rw [← ix] at get
  refine ⟨m, base, i, b, hm, hb, hi, ?_, pack⟩
  obtain ⟨lt, he⟩ := List.getElem?_eq_some_iff.mp get
  obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec (alloc.vec.Vec.deref bs)
    (UScalar.cast .Usize i) (by simpa [Slice.length] using lt))
  rw [hx, xv]
  apply congrArg ok; simpa using he

/-- The stored positive step is the cyclic distance even on the edge crossing rank zero. -/
theorem position_spec (n k r t : U32) (e : Edge) (hv : p.Valid) (he : e ∈ edges p)
    (hn : n.val = p.ranks) (hk : k.val = e.channel)
    (hr : r.val = e.source p) (ht : t.val = e.target p) :
    ∃ pos, scenario.compile.trees.position n k r t e.down = ok pos ∧
      PosIs pos (treePosition p e) := by
  obtain ⟨hs, hd, ne⟩ := endpoints hv he
  have step : ∃ a : U32, (if r < t then t - r else do
      let d ← n - r
      d + t) = ok a ∧ a.val = e.step p := by
    unfold Edge.step
    by_cases h : r < t
    · have hl : r.val < t.val := h
      obtain ⟨a, ha, av, _⟩ := success (UScalar.sub_spec (x := t) (y := r) (by omega))
      refine ⟨a, by rw [ite_eq_left h, ha], ?_⟩
      rw [av, ht, hr, show e.target p + p.ranks - e.source p =
        e.target p - e.source p + p.ranks by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · have hl : t.val ≤ r.val := le_of_not_gt h
      obtain ⟨d, hd', dv, _⟩ := success (UScalar.sub_spec (x := n) (y := r) (by omega))
      obtain ⟨a, ha, av⟩ := success (UScalar.add_spec (x := d) (y := t) (by scalar_tac))
      exact ⟨a, by simp only [ite_eq_right h, hd', bind_ok, ha],
        by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  obtain ⟨a, ha, av⟩ := step
  unfold scenario.compile.trees.position
  rw [ha]
  cases hd : e.down <;> simp [PosIs, treePosition, hd, phaseOf, hk, hr, av]

theorem key_eq {stamp : Stamp} (ordOf : String → U64) (nm : String)
    (ho : stamp.collective = ordOf nm) (hd : stamp.duplicate_ordinal = 0#u64)
    (hn : stamp.group_size.val = p.ranks) (k r t : U32) (e : Edge) (hv : p.Valid)
    (he : e ∈ edges p) (hk : k.val = e.channel) (hr : r.val = e.source p)
    (ht : t.val = e.target p) :
    scenario.compile.trees.key stamp k r t e.down = ok (toR ordOf (.stage nm (treePosition p e))) := by
  obtain ⟨⟨ph, ch, src, step⟩, hx, hph, hch, hsrc, hstep⟩ :=
    position_spec stamp.group_size k r t e hv he hn hk hr ht
  simp only at hph hch hsrc hstep
  simp [scenario.compile.trees.key, scenario.compile.stages.Stamp.message,
      scenario.compile.stages.Stamp.key, hx, toR, ho, hd, hph, ← hch, ← hsrc, ← hstep, u32_of_val]

end TreeProof
