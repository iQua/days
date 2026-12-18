import Proof.TcpRx.Merge

namespace TcpRxProof

open Aeneas Aeneas.Std Result Protocols
open RustTcpRx.image RustTcpRx.scalar

theorem runs_mono {lo hi : Nat} {xs : List Span} (h : Runs hi xs) (hle : lo ≤ hi) :
    Runs lo xs := by
  exact ⟨fun x hx => ⟨hle.trans (h.1 x hx).1, (h.1 x hx).2⟩, h.2⟩

private theorem keep_all (f : U64) (it keep : Buffer)
    (h : ∀ x ∈ it.val, f.val < x.start.val)
    (hlen : it.val.length + keep.val.length ≤ Usize.max) :
    ∃ out, tcp_receive_range_loop1 it f keep = ok (f, out) ∧
      out.val = keep.val ++ it.val := by
  generalize he : it.val = xs at *
  induction xs generalizing it keep with
  | nil =>
    refine ⟨keep, ?_, by simp⟩
    rw [tcp_receive_range_loop1.eq_1 it f keep]
    simp only [next_nil he, bind_ok]
    rfl
  | cons x xs ih =>
    obtain ⟨rest, en, hv⟩ := next_cons he
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    have hn := Nat.not_le.mpr hx
    simp only [List.length_cons] at hlen
    obtain ⟨keep', ep, vp⟩ := success (alloc.vec.Vec.push_spec keep x (by omega))
    obtain ⟨out, eo, vo⟩ := ih rest keep' hv ht (by rw [vp]; simp; omega)
    refine ⟨out, ?_, by rw [vo, vp]; simp⟩
    rw [tcp_receive_range_loop1.eq_1 it f keep]
    simp [en, hn, ep, eo]

/-- An ordered list with strict gaps becomes a contiguous prefix and the
    remaining sparse runs. The input prefix may already cover any number
    of complete runs or part of a run. -/
theorem frontier_spec (it : Buffer) (f : U64) (hr : Runs 0 (it.val.map span)) :
    ∃ next out,
      tcp_receive_range_loop1 it f (alloc.vec.Vec.new TcpReceiveRange) = ok (next, out) ∧
      Runs (next.val + 1) (out.val.map span) ∧
      ∀ b, Seen next.val (out.val.map span) b ↔ Seen f.val (it.val.map span) b := by
  generalize he : it.val = xs at *
  induction xs generalizing it f with
  | nil =>
    refine ⟨f, alloc.vec.Vec.new _, ?_, by simp [Runs], by simp⟩
    rw [tcp_receive_range_loop1.eq_1 it f _]
    simp only [next_nil he, bind_ok]
    rfl
  | cons x xs ih =>
    simp only [List.map_cons, runs_cons] at hr
    by_cases hle : x.start.val ≤ f.val
    · obtain ⟨rest, en, hv⟩ := next_cons he
      let f' := core.cmp.impls.OrdU64.max f x.end
      obtain ⟨next, out, eo, ho, hc⟩ := ih rest f' hv (runs_mono hr.2.2 (Nat.zero_le _))
      refine ⟨next, out, ?_, ho, ?_⟩
      · rw [tcp_receive_range_loop1.eq_1 it f _]
        simp [en, hle, lift]
        exact eo
      · intro b
        rw [hc]
        simp only [Seen, List.map_cons, covers_cons, f', core.cmp.impls.OrdU64.max_val, span]
        by_cases h : Covers (xs.map span) b
        · simp [h]
        · simp only [h, or_false]
          omega
    · have hfm : Runs (f.val + 1) ((x :: xs).map span) :=
        runs_cons.mpr ⟨Nat.lt_of_not_ge hle, hr.2⟩
      have hall : ∀ y ∈ it.val, f.val < y.start.val := by
        rw [he]
        intro y hy
        exact (hfm.1 (span y) (List.mem_map_of_mem hy)).1
      obtain ⟨out, eo, vo⟩ := keep_all f it (alloc.vec.Vec.new _) hall (by simp)
      have v : out.val = x :: xs := by simpa [he] using vo
      exact ⟨f, out, eo, v ▸ hfm, by simp [v]⟩

end TcpRxProof
