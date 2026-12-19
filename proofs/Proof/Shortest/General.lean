import Proof.Shortest.Network

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest.topos.route.shortest ShortestSpec

/-- Extend the finite proposal to a potential on natural-number vertex IDs.
Every lookup in the checker is on an actual vertex of the graph. -/
def labelAt (labels : Slice Usize) (v : Nat) : Nat :=
  (labels.val[v]?.getD 0#usize).val

private theorem at_vertex (labels : Slice Usize) (v : Usize)
    (bound : v.val < labels.val.length) :
    ∃ w, Slice.index_usize labels v = ok w ∧ labelAt labels v.val = w.val :=
  ⟨_, read_slice labels v bound, by rw [labelAt, List.getElem?_eq_getElem bound]; rfl⟩

/-- Subtract only in the safe direction, even for a maximum-word proposal. -/
theorem gap_refines (a b step : Usize) :
    ∃ bad, gap_exceeds a b step = ok bad ∧
      (bad = false ↔ a.val ≤ b.val + step.val ∧ b.val ≤ a.val + step.val) := by
  simp only [gap_exceeds, gt_iff_lt, UScalar.lt_equiv]
  split
  · obtain ⟨x, run, value, _⟩ := Protocols.success
      (Usize.sub_spec (x := a) (y := b) (by omega))
    rw [run, bind_ok]
    exact ⟨_, rfl, by rw [decide_eq_false_iff_not]; omega⟩
  · obtain ⟨x, run, value, _⟩ := Protocols.success
      (Usize.sub_spec (x := b) (y := a) (by omega))
    rw [run, bind_ok]
    exact ⟨_, rfl, by rw [decide_eq_false_iff_not]; omega⟩

private def across (label : Nat → Nat) (step : Nat) (link : Nat × Nat) : Prop :=
  label link.1 ≤ label link.2 + step ∧ label link.2 ≤ label link.1 + step

variable {T : Type} {ops : Network T} {net : T} {g : Graph}

private theorem labels_iff {s t goal step : Nat} {label : Nat → Nat} :
    Labels g s t goal step label ↔ label s = 0 ∧ label t = goal ∧
      ∀ link ∈ g.links, across label step link := by
  constructor
  · intro h
    refine ⟨h.source, h.target, ?_⟩
    rintro ⟨a, b⟩ link
    exact ⟨h.edge b a (.inr link), h.edge a b (.inl link)⟩
  · rintro ⟨start, finish, all⟩
    exact ⟨start, finish, fun u v h => h.elim (fun link => (all (u, v) link).2)
      (fun link => (all (v, u) link).1)⟩

private theorem edges_from (lib : Library ops net g) (step : Usize) (labels : Slice Usize)
    (size : labels.val.length = g.size) (count : Usize) (len : count.val = g.links.length)
    (i : Usize) :
    ∃ b, labels_ok_loop ops net step labels count i = ok b ∧
      (b = true ↔ ∀ link ∈ g.links.drop i.val, across (labelAt labels) step.val link) := by
  rw [labels_ok_loop.eq_def]
  simp only [UScalar.lt_equiv]
  by_cases lt : i.val < count.val
  · obtain ⟨a, b, edge, entry, ha, hb⟩ := lib.edge i (by omega)
    obtain ⟨x, readA, va⟩ := at_vertex labels a (by omega)
    obtain ⟨y, readB, vb⟩ := at_vertex labels b (by omega)
    obtain ⟨bad, run, gap⟩ := gap_refines x y step
    obtain ⟨bound, link⟩ := List.getElem?_eq_some_iff.mp entry
    have here : across (labelAt labels) step.val (a.val, b.val) ↔ bad = false := by
      simpa only [across, va, vb] using gap.symm
    simp only [lt, ↓reduceIte, edge, bind_ok, uncurry, readA, readB, run,
      List.drop_eq_getElem_cons bound, link, List.forall_mem_cons, here]
    cases bad with
    | true => exact ⟨false, rfl, by simp⟩
    | false =>
      obtain ⟨j, add, next⟩ := advance i count lt
      obtain ⟨result, call, spec⟩ := edges_from lib step labels size count len j
      refine ⟨result, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, add, bind_ok, call]
      · simpa only [next, true_and] using spec
  · rw [ite_eq_right lt]
    have done : g.links.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
    exact ⟨true, rfl, by simp [done]⟩
termination_by count.val - i.val
decreasing_by omega

/-- The consumer checks precisely the length, the two endpoints and the
inequalities in both orientations of every original link. -/
theorem labels_ok_refines (lib : Library ops net g) (s t goal step : Usize)
    (labels : Slice Usize) (hs : s.val < g.size) (ht : t.val < g.size) :
    ∃ b, labels_ok ops net s t goal step labels = ok b ∧
      (b = true ↔ labels.val.length = g.size ∧
        Labels g s.val t.val goal.val step.val (labelAt labels)) := by
  obtain ⟨n, nodes, size⟩ := lib.nodes
  simp only [labels_ok, nodes, bind_ok, bne_iff_ne, ne_eq, UScalar.eq_equiv,
    Slice.len_val, Slice.length, size]
  by_cases same : labels.val.length = g.size
  · obtain ⟨x, readS, start⟩ := at_vertex labels s (by omega)
    obtain ⟨y, readT, finish⟩ := at_vertex labels t (by omega)
    obtain ⟨count, edges, len⟩ := lib.links
    obtain ⟨result, call, cert⟩ := edges_from lib step labels same count len 0#usize
    change (result = true ↔ ∀ link ∈ g.links, across (labelAt labels) step.val link) at cert
    simp only [same, not_true_eq_false, ↓reduceIte, readS, readT, edges, bind_ok, call,
      true_and, labels_iff, start, finish]
    split
    · exact ⟨false, rfl, by simp_all⟩
    split
    · exact ⟨false, rfl, by simp_all⟩
    · exact ⟨result, rfl, by simp_all⟩
  · exact ⟨false, by simp [same], by simp [same]⟩

/-- The producer need only return a vector. Its entries and length may be arbitrary. -/
theorem general_refines (lib : Library ops net g) (s t goal step : Usize)
    (hs : s.val < g.size) (ht : t.val < g.size) (cost : step.val ≤ 1) :
    ∃ b, general ops net s t goal step = ok b ∧
      (b = true → ∃ label, Labels g s.val t.val goal.val step.val label) := by
  obtain ⟨labels, proposed⟩ := lib.propose s goal step hs cost
  obtain ⟨b, call, checked⟩ := labels_ok_refines lib s t goal step labels.deref hs ht
  refine ⟨b, ?_, fun ok => ⟨_, (checked.mp ok).2⟩⟩
  rw [general, proposed, bind_ok, call]

end ShortestProof
