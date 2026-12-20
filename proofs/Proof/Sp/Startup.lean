import Proof.Sp.Class
import Proof.Pfc.ValidatedTable

/-! Validation reads the actual imported deque in order, including the
case of an empty deque. Its order is the initial FIFO order within each level. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.validate.sp
open PfcControl.Validated (Enumerates)

abbrev Waiting (S : Type) := core.ops.function.FnMut S Unit (Option (PayloadId × FlowId))

def waiting (x : Entry) : PayloadId × FlowId := (x.2.id, x.2.flow)

variable {S : Type} {next : Waiting S} {it : S} {xs : List Entry} {t : Slice U64}

private theorem ordered_from (valid : t.val ≠ []) (scan : Enumerates next it (xs.map waiting))
    (previous : U64) :
    ∃ out, ordered_loop next t it previous = ok out ∧
      (out = .Ok () ↔ (∀ x ∈ xs, level t x ≤ previous.val) ∧ SpSpec.Ordered (level t) xs) := by
  induction xs generalizing it previous with
  | nil =>
    obtain ⟨_, done⟩ := scan
    rw [ordered_loop.eq_def]
    exact ⟨.Ok (), by simp [done], by simp [SpSpec.Ordered]⟩
  | cons x xs ih =>
    obtain ⟨rest, head, more⟩ := scan
    obtain ⟨k, v, call, get, _, _, eq⟩ := classify valid x.2.flow
    change v.val = level t x at eq
    rw [ordered_loop.eq_def]
    simp only [head, bind_ok, uncurry, waiting, call, get, UScalar.lt_equiv, eq]
    split
    · rename_i bad
      refine ⟨.Err (.Inversion x.2.id), rfl, ?_⟩
      simp [Nat.not_le.mpr bad]
    · rename_i ok
      have le := Nat.le_of_not_lt ok
      obtain ⟨out, run, checks⟩ := ih more v
      refine ⟨out, run, ?_⟩
      rw [checks, eq]
      simp only [SpSpec.Ordered, List.pairwise_cons, List.forall_mem_cons]
      exact ⟨fun h => ⟨⟨le, fun y hy => Nat.le_trans (h.1 y hy) le⟩, h⟩, fun h => h.2⟩

/-- Both directions. Numeric ties are legal, including at the machine
maximum. An empty class table is refused even with no waiting packets. -/
theorem startup_refines (t : Slice U64) (scan : Enumerates next it (xs.map waiting)) :
    ∃ out, ordered next t it = ok out ∧
      (out = .Ok () ↔ t.val ≠ [] ∧ SpSpec.Represents (level t) xs xs) := by
  by_cases empty : t.val = []
  · refine ⟨.Err .Empty, ?_, by simp [empty]⟩
    simp [ordered, core.slice.Slice.is_empty, Slice.length, empty]
  obtain ⟨out, run, good⟩ := ordered_from empty scan core.num.U64.MAX
  refine ⟨out, ?_, ?_⟩
  · simpa [ordered, core.slice.Slice.is_empty, Slice.length, empty] using run
  · have bound : ∀ x ∈ xs, level t x ≤ core.num.U64.MAX.val := by
      intro x _
      obtain ⟨_, v, _, _, _, _, eq⟩ := classify empty x.2.flow
      rw [level, ← eq]
      change v.val ≤ 18446744073709551615
      scalar_tac
    rw [good]
    exact ⟨fun h => ⟨empty, h.2, fun _ => rfl⟩, fun h => ⟨bound, h.2.1⟩⟩

end SpProof
