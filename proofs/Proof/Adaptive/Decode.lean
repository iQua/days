import Proof.Adaptive.Uplink

/-! # Lift an unchanged switch prefix to equality on directed link IDs -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result RustTime
open SprayProof (decodedLinks)

theorem Ends.bounds {f ep} {e : Ends} (hw : Wiring f ep) (ha : e.attached f) :
    e.first.val < f.param_a.val ∧ e.last.val < f.param_a.val := by
  obtain ⟨hs, es⟩ := List.getElem?_eq_some_iff.mp ha.1
  obtain ⟨hd, ed⟩ := List.getElem?_eq_some_iff.mp ha.2
  rw [← es, ← ed]
  exact ⟨hw.wired.host_leaves _ hs, hw.wired.host_leaves _ hd⟩

def routeAt (f : spray.SprayFabric) (e : Ends) (r : U32) :=
  (model f).switchPath e.first.val e.last.val r.val

private theorem expose {ep : EndsOf} {xs : List event.LinkId} {a as'}
    (h : xs.map ep = a :: as') :
    ∃ l ls, xs = l :: ls ∧ ep l = a ∧ ls.map ep = as' := by
  cases xs with
  | nil => cases h
  | cons l ls =>
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    exact ⟨l, ls, rfl, h₁, h₂⟩

private theorem decode {f ep e r first more} (hw : Wiring f ep) (ha : Ends.attached e f)
    (path : routeAt f e r = some (first :: more)) :
    ∃ dp l ls last,
      spray.decode_path_links f e.src e.dst r = ok (some dp) ∧
      decodedLinks dp = l :: ls ∧ ep l = (.host e.src.val, .switch first) ∧
      ls.map ep = RailSpec.hops (first :: more) ++ [last] := by
  obtain ⟨hs, es⟩ := List.getElem?_eq_some_iff.mp ha.1
  obtain ⟨hd, ed⟩ := List.getElem?_eq_some_iff.mp ha.2
  obtain ⟨out, run, spec⟩ := SprayProof.decode_path_links_refines f ep hw.wired e.src e.dst r hs hd
  rw [es, ed, SpraySpec.Fabric.routeLinks] at spec
  unfold routeAt model at path
  rw [path, Option.map_some] at spec
  cases out with
  | none => cases spec
  | some dp =>
    have links := Option.some.inj spec
    cases hl : (first :: more).getLast? with
    | none => simp at hl
    | some last =>
      simp only [RailSpec.links, List.head?_cons, hl, List.cons_append] at links
      obtain ⟨l, ls, eq, cable, rest⟩ := expose links
      exact ⟨dp, l, ls, _, run, eq, cable, rest⟩

/-- The head of each spec path up to the chosen switch, plus the
new outgoing hop. No constraint on later choices. -/
inductive Prefix (f : spray.SprayFabric) (e : Ends) (s r p r' : U32) : Nat → Prop
  | leaf {xs ys} (before : routeAt f e r = some (s.val :: xs))
      (after : routeAt f e r' = some (s.val :: p.val :: ys)) : Prefix f e s r p r' 1
  | agg {xs ys} (before : routeAt f e r = some (e.first.val :: s.val :: xs))
      (after : routeAt f e r' = some (e.first.val :: s.val :: p.val :: ys)) : Prefix f e s r p r' 2

theorem links_of_prefix {f ep e s r p r' hop} (hw : Wiring f ep) (ha : Ends.attached e f)
    (many : 1 < (candidates f s e.last).length) (mem : p.val ∈ candidates f s e.last)
    (paths : Prefix f e s r p r' hop) :
    ∃ before after l,
      spray.decode_path_links f e.src e.dst r = ok (some before) ∧
      spray.decode_path_links f e.src e.dst r' = ok (some after) ∧
      adaptive.uplink f s p = ok (some l) ∧ ep l = (.switch s.val, .switch p.val) ∧
      (decodedLinks after)[hop]? = some l ∧
      (decodedLinks after).take hop = (decodedLinks before).take hop := by
  obtain ⟨_, l, _, _, found, cable⟩ := uplink_refines hw many mem
  cases paths with
  | leaf old new =>
    obtain ⟨a, u, us, _, left, la, hu, _⟩ := decode hw ha old
    obtain ⟨b, v, vs, _, right, lb, hv, rest⟩ := decode hw ha new
    rw [RailSpec.hops, List.cons_append] at rest
    obtain ⟨w, ws, eq, hw', _⟩ := expose rest
    obtain rfl := hw.unique hu hv
    obtain rfl := hw.unique cable hw'
    exact ⟨a, b, l, left, right, found, cable, by rw [lb, eq]; rfl, by rw [la, lb]; rfl⟩
  | agg old new =>
    obtain ⟨a, u, us, _, left, la, hu, ru⟩ := decode hw ha old
    obtain ⟨b, v, vs, _, right, lb, hv, rv⟩ := decode hw ha new
    rw [RailSpec.hops, List.cons_append] at ru rv
    obtain ⟨i, is', hi, ei, _⟩ := expose ru
    obtain ⟨j, js, hj, ej, rs⟩ := expose rv
    rw [RailSpec.hops, List.cons_append] at rs
    obtain ⟨w, ws, eq, hw', _⟩ := expose rs
    obtain rfl := hw.unique hu hv
    obtain rfl := hw.unique ei ej
    obtain rfl := hw.unique cable hw'
    exact ⟨a, b, l, left, right, found, cable, by rw [lb, hj, eq]; rfl,
      by rw [la, hi, lb, hj]; rfl⟩

theorem refined_of_prefix {f ep e s r p r' hop} (hw : Wiring f ep) (ha : Ends.attached e f)
    (many : 1 < (candidates f s e.last).length) (mem : p.val ∈ candidates f s e.last)
    (run : adaptive.refine f s e.last r p = ok r') (mono : r.val ≤ r'.val)
    (paths : Prefix f e s r p r' hop)
    (next : hop = 1 → f.kind = .FatTree →
      e.first.val / f.param_b.val ≠ e.last.val / f.param_b.val → Pending f e p r' 2) :
    Refined f ep e s r p r' hop := by
  exact ⟨run, mono, links_of_prefix hw ha many mem paths, next⟩

end AdaptiveProof
