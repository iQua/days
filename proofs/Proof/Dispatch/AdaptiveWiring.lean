import Proof.Adaptive.PathSpec

/-! # A single physical cable per entry of the routing tables

The rest of the image need not be a simple graph. Restrict the endpoint
view used by the path proof to the links indexed by the fabric. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std RustTime AdaptiveProof
open RailSpec (Node)

open scoped Classical

/-- The fabric table entry from a neighbouring host or switch into
    switch `d`. This also identifies the ingress at a monitored port. -/
noncomputable def cable (f : spray.SprayFabric) (x : Node) (d : Nat) : Option event.LinkId :=
  let a := f.param_a.val
  let b := f.param_b.val
  match x with
  | .host h => f.host_uplink.val[h]?
  | .switch s =>
    if s < a then f.link_a.val[s * b + (d - a) % b]?
    else if f.kind = .Rail then f.link_b.val[(s - a) * a + d]?
    else if d < a then f.link_b.val[(s - a) * b + d % b]?
    else if s < 2 * a then f.link_c.val[(s - a) * b + (d - 2 * a) % b]?
    else f.link_d.val[(s - 2 * a) * (2 * b) + (d - a) / b]?

noncomputable def table (f : spray.SprayFabric) (ep : EndsOf) (l : event.LinkId) : Node × Node :=
  match ep l with
  | (x, .host h) =>
    if f.host_downlink.val[h]? = some l then (x, .host h) else (.host 0, .host 0)
  | (x, .switch d) =>
    if cable f x d = some l then (x, .switch d) else (.host 0, .host 0)

variable {f : spray.SprayFabric} {ep : EndsOf} {l : event.LinkId} {x : Node} {d : Nat}

theorem table_iff : table f ep l = (x, .switch d) ↔
    ep l = (x, .switch d) ∧ cable f x d = some l := by
  constructor
  · unfold table
    split
    · split <;> simp
    · split
      · rintro ⟨⟩
        exact ⟨by assumption, by assumption⟩
      · simp
  · rintro ⟨ends, row⟩
    simp [table, ends, row]

theorem physical (h : table f ep l = (x, .switch d)) : ep l = (x, .switch d) :=
  (table_iff.mp h).1

private theorem rem {i b : Nat} (p : Nat) (hi : i < b) : (p * b + i) % b = i := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem wiring (shape : Shape f) (w : SprayProof.FabricWired f ep) : Wiring f (table f ep) := by
  refine ⟨shape, ⟨w.params_match, w.host_up_len, w.host_dn_len, w.host_leaves, ?_, ?_,
    w.ft_cap, w.ft_len_a, w.ft_len_b, w.ft_len_c, w.ft_len_d, ?_, ?_, ?_, ?_,
    w.rail_cap, w.rail_len_a, w.rail_len_b, ?_, ?_⟩, ?_⟩
  · intro h hh hu
    exact table_iff.mpr ⟨w.host_up_ep h hh hu, List.getElem?_eq_getElem hu⟩
  · intro h hh hd
    simp only [table, w.host_down_ep h hh hd, List.getElem?_eq_getElem hd, ↓reduceIte]
  · intro k e g he hg hi
    refine table_iff.mpr ⟨w.ft_ep_a k e g he hg hi, ?_⟩
    simp only [cable, he, ↓reduceIte, Nat.add_assoc, Nat.add_sub_cancel_left, rem _ hg]
    exact List.getElem?_eq_getElem hi
  · intro k p g i hp hg hi row
    refine table_iff.mpr ⟨w.ft_ep_b k p g i hp hg hi row, ?_⟩
    have low : p * f.param_b.val + i < f.param_a.val := by
      rw [shape.tree k]; exact SprayProof.mul_add_lt_mul hp hi
    simp only [cable, k, low, Nat.add_assoc, Nat.add_sub_cancel_left,
      Nat.not_lt.mpr (Nat.le_add_right _ _), reduceCtorEq, ↓reduceIte, rem _ hi]
    exact List.getElem?_eq_getElem row
  · intro k p g c hp hg hc row
    refine table_iff.mpr ⟨w.ft_ep_c k p g c hp hg hc row, ?_⟩
    have low : p * f.param_b.val + g < f.param_a.val := by
      rw [shape.tree k]; exact SprayProof.mul_add_lt_mul hp hg
    have agg : f.param_a.val + (p * f.param_b.val + g) < 2 * f.param_a.val := by omega
    have core : ¬2 * f.param_a.val + (g * f.param_b.val + c) < f.param_a.val := by omega
    simp only [cable, k, Nat.add_assoc, Nat.add_sub_cancel_left, core, agg,
      Nat.not_lt.mpr (Nat.le_add_right _ _), reduceCtorEq, ↓reduceIte, rem _ hc]
    exact List.getElem?_eq_getElem row
  · intro k g c p hg hc hp row
    refine table_iff.mpr ⟨w.ft_ep_d k g c p hg hc hp row, ?_⟩
    have core : ¬2 * f.param_a.val + (g * f.param_b.val + c) < f.param_a.val := by omega
    have pod : (p * f.param_b.val + g) / f.param_b.val = p := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ shape.width, Nat.div_eq_of_lt hg, Nat.zero_add]
    simp only [cable, k, Nat.add_assoc, Nat.add_sub_cancel_left, core,
      Nat.not_lt.mpr (Nat.le_add_right _ _), reduceCtorEq, ↓reduceIte, pod]
    exact List.getElem?_eq_getElem row
  · intro k s p hs hp row
    refine table_iff.mpr ⟨w.rail_ep_a k s p hs hp row, ?_⟩
    simp only [cable, hs, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hp]
    exact List.getElem?_eq_getElem row
  · intro k p d hp hd row
    refine table_iff.mpr ⟨w.rail_ep_b k p d hp hd row, ?_⟩
    simp only [cable, k, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem row
  · intro a b x s l r
    exact Option.some.inj ((table_iff.mp l).2.symm.trans (table_iff.mp r).2)

end DispatchProof.AdaptiveArm
