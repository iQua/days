import Proof.Pfc.ScopeRemove

/-! Certify the Kahn traversal against the independent finite subset rule. -/

namespace PfcControl.Scope

open Aeneas Aeneas.Std Result RustTime.event RustTime.image
open RustTime.validate.pfc.scope
open Validated (Enumerates)

abbrev Outgoing (T I : Type) := core.ops.function.Fn T Raw I

/-- An iterator over the stored keys. Its order is irrelevant. -/
def Adjacent {I T : Type} (read : Iter I Raw) (each : Outgoing T I) (t : T)
    (all : List Raw) (g : Graph) : Prop :=
  ∀ v ∈ all, ∃ it targets, each.call t v = ok it ∧ Enumerates read it targets ∧
    targets.Nodup ∧ ∀ w, w ∈ targets ↔ w ∈ all ∧ g (key v) (key w)

variable {D R I T : Type} {ops : Frontier R} {has : R → Raw → Prop}
  {access : Counts D} {value : D → Raw → Nat} {r : R} {d : D}
  {all : List Raw} {g : Graph} {size : Usize}
  {read : Iter I Raw} {each : Outgoing T I} {t : T}

private theorem eliminate (lib : SetOps ops has) (cnt : DegreeOps access value all)
    (graph : Adjacent read each t all g) {vs : List Raw} {done : Usize} {r : R} {d : D}
    (state : Remaining all vs g (has r) (value d))
    (number : done.val + vs.length = size.val) :
    ∃ r' d' seen, strip_loop0 read ops access each r d t done = ok (r', d', seen) ∧
      (accepts (vs.map key) g ↔ seen = size) ∧
      ∀ w ∈ all, value d' w ≠ 0 ↔ Blocked vs g w := by
  obtain ⟨hit, r', pop, update⟩ := lib.take r
  rw [strip_loop0.eq_def]
  simp only [pop, bind_ok, uncurry]
  cases hit with
  | none =>
    obtain ⟨empty, rfl⟩ := update
    refine ⟨r', d, done, rfl, (state.fixed empty).1.trans ?_, state.blocked empty⟩
    rw [UScalar.eq_equiv, ← List.length_eq_zero_iff]
    omega
  | some v =>
    obtain ⟨member, popped⟩ := update
    obtain ⟨inside, free⟩ := state.free member
    have positive : 0 < vs.length := List.length_pos_of_mem inside
    have fits := size.hmax
    obtain ⟨done', inc, eq⟩ := Protocols.success
      (Usize.add_spec (x := done) (y := 1#usize) (by scalar_tac))
    obtain ⟨it, targets, call, scan, once, neighbors⟩ := graph v (state.subset inside)
    obtain ⟨pending, left, zero⟩ := state.reduce member popped neighbors
    obtain ⟨r'', d', drained, still⟩ := drain_refines lib cnt scan once left pending
    have sub : vs.erase v ⊆ all := List.Subset.trans (List.erase_subset ..) state.subset
    have smaller : Remaining all (vs.erase v) g (has r'') (value d') :=
      ⟨sub, state.distinct.erase _, zero,
        fun w hw => by simpa using still.exact_count w hw, still.exact_ready⟩
    have short := List.length_erase_of_mem inside
    have tally : done'.val + (vs.erase v).length = size.val := by simp at eq; omega
    obtain ⟨out, final, seen, run, decision, residual⟩ :=
      eliminate lib cnt graph smaller tally
    refine ⟨out, final, seen, ?_, ?_, ?_⟩
    · simp only [inc, call, drained, bind_ok, uncurry]
      exact run
    · rw [List.map_erase (fun _ _ h => key_inj h)] at decision
      exact (accepts_erase (List.mem_map_of_mem inside) free).trans decision
    · exact fun w hw => (residual w hw).trans (blocked_erase free w).symm
termination_by vs.length
decreasing_by omega

/-- The shipped decision, including the set used in its diagnostic.
No result from the topological sort is trusted. -/
theorem strip_refines (lib : SetOps ops has) (cnt : DegreeOps access value all)
    (graph : Adjacent read each t all g) (distinct : all.Nodup)
    (count : ∀ v ∈ all, value d v = incoming g all v)
    (ready : ∀ v, has r v ↔ v ∈ all ∧ incoming g all v = 0)
    (length : all.length = size.val) :
    ∃ r' d', strip read ops access each size r d t =
        ok (accepts (all.map key) g, r', d') ∧
      (accepts (all.map key) g ↔ Ranked (all.map key) g) ∧
      ∀ v ∈ all, value d' v ≠ 0 ↔ Blocked all g v := by
  have init : Remaining all all g (has r) (value d) := by
    refine ⟨fun _ h => h, distinct, fun _ mem out => (out mem).elim, count, fun v => ?_⟩
    rw [ready]
    exact and_congr_right fun hv => by rw [count v hv]
  obtain ⟨out, final, seen, run, answer, residual⟩ :=
    eliminate lib cnt graph init (done := 0#usize) (size := size) (by simpa)
  refine ⟨out, final, ?_, ranked_iff, residual⟩
  have same : decide (seen = size) = accepts (all.map key) g := by
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans answer.symm
  simp only [strip, run, bind_ok, uncurry, same]

end PfcControl.Scope
