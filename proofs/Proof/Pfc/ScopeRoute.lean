import Proof.Pfc.ScopeInsert

/-! Build exactly the controlled adjacent pairs across a route suffix. -/

namespace PfcControl.Scope

open Aeneas Aeneas.Std Result RustTime.event RustTime.image
open RustTime.validate.pfc.scope
open Validated (Enumerates)

variable {A D : Type} {row : Rows A} {edges : Adjacency A} {access : Counts D}
  {value : D → Raw → Nat} {vs : List Raw} {g : Graph} {e : A} {d : D}

def join (g h : Graph) : Graph := fun a b => g a b || h a b

def along (route : Slice LinkId) (priority : U8) (first : Nat) : Graph :=
  uses (route.val.map UScalar.val) priority.val first

/-- The first potential edge ends at hop one. When a packet has
already passed that service, its later dependencies still count. -/
private theorem walk (adj : EdgeOps edges row vs) (cnt : DegreeOps access value vs)
    (distinct : vs.Nodup) (fits : vs.length ≤ Usize.max)
    (route : Slice LinkId) (priority : U8) (j : Usize) (positive : 0 < j.val)
    {g : Graph} {e : A} {d : D} (state : Stored vs row value e d g) :
    ∃ e' d', path_loop edges access e d route priority j = ok (e', d') ∧
      Stored vs row value e' d' (join g (along route priority j.val)) := by
  rw [path_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse stop =>
    refine ⟨e, d, rfl, state.congr ?_⟩
    intro a ha b hb
    have endOfPath : (route.val.map UScalar.val).length ≤ j.val := by simpa using Nat.le_of_not_gt stop
    simp [join, along, exhausted endOfPath]
  case isTrue inside =>
    have left : j.val - 1 < route.val.length := by omega
    obtain ⟨i, sub, eq, _⟩ := Protocols.success
      (Usize.sub_spec (x := j) (y := 1#usize) (by simp; omega))
    have index : i.val = j.val - 1 := eq
    obtain ⟨x, prev, back⟩ := Protocols.success
      (Slice.index_usize_spec route i (by rw [index]; exact left))
    obtain ⟨y, front, here⟩ := Protocols.success (Slice.index_usize_spec route j inside)
    obtain ⟨n, inc, advanced⟩ := Protocols.success (Usize.add_spec (x := j) (y := 1#usize) (by
      have := route.length_ineq
      scalar_tac))
    let u := (x, priority)
    let v := (y, priority)
    have later : n.val = j.val + 1 := advanced
    have tail (e' : A) (d' : D) (after : Stored vs row value e' d' (add g u v)) :
        ∃ e'' d'', path_loop edges access e' d' route priority n = ok (e'', d'') ∧
          Stored vs row value e'' d'' (join g (along route priority j.val)) := by
      obtain ⟨last, final, run, stored⟩ := walk adj cnt distinct fits route priority n
        (by omega) after
      refine ⟨last, final, run, stored.congr ?_⟩
      intro a _ b _
      have leftAt : (route.val.map UScalar.val)[j.val - 1]? = some x.val := by
        rw [← index, List.getElem?_map, List.getElem?_eq_getElem (by omega), back]
        rfl
      have hereAt : (route.val.map UScalar.val)[j.val]? = some y.val := by
        rw [List.getElem?_map, List.getElem?_eq_getElem inside, here]
        rfl
      simp only [join, add, along, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, later,
        step_path positive leftAt hereAt, or_assoc]
      rfl
    simp only [sub, prev, front, adj.has, inc, bind_ok]
    by_cases inU : u ∈ vs
    · by_cases inV : v ∈ vs
      · obtain ⟨fresh, e', d', insert, update, after⟩ :=
          state.connect adj cnt distinct fits inU inV
        simp only [u, v] at inU inV insert update
        simp only [inU, inV, decide_true, ↓reduceIte, insert, update, bind_ok, uncurry]
        exact tail e' d' after
      · simp only [u, v] at inU inV
        simp only [inU, inV, decide_true, decide_false, ↓reduceIte, bind_ok, uncurry, Bool.false_eq_true]
        exact tail e d (state.outside (.inr inV))
    · simp only [u] at inU
      simp only [inU, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry]
      exact tail e d (state.outside (.inl inU))
termination_by route.val.length - j.val
decreasing_by omega

theorem path_refines (adj : EdgeOps edges row vs) (cnt : DegreeOps access value vs)
    (distinct : vs.Nodup) (fits : vs.length ≤ Usize.max)
    (route : Slice LinkId) (priority : U8) (start : Usize)
    (state : Stored vs row value e d g) :
    ∃ e' d', path edges access e d route priority start = ok (e', d') ∧
      Stored vs row value e' d' (join g (along route priority start.val)) := by
  rw [path]
  split
  case isTrue zero =>
    subst start
    obtain ⟨e', d', run, final⟩ := walk adj cnt distinct fits route priority 1#usize (by decide) state
    refine ⟨e', d', by rw [bind_ok]; exact run, final.congr ?_⟩
    intro a _ b _
    simp [join, along, uses_zero]
  case isFalse ne =>
    rw [bind_ok]
    exact walk adj cnt distinct fits route priority start
      (by simp [UScalar.eq_equiv] at ne; omega) state

def description (f : FlowDescriptor) (xs : List Nat) : Path :=
  ⟨f.route.val.map UScalar.val, f.priority.val, f.reverse_route.val.map UScalar.val,
    f.feedback_priority.val, xs⟩

/-- The reverse feedback priority always applies. An identical data
priority makes the imported suffix redundant. -/
theorem declare_refines (adj : EdgeOps edges row vs) (cnt : DegreeOps access value vs)
    (distinct : vs.Nodup) (fits : vs.length ≤ Usize.max)
    (state : Stored vs row value e d g) (f : FlowDescriptor) {xs : List Nat}
    {P : Type} {read : core.ops.function.FnOnce P Unit Usize} {ctx : P}
    (first : f.priority ≠ f.feedback_priority → ∃ j, read.call_once ctx () = ok j ∧
      ∀ i < Usize.max, j.val ≤ i ↔ ∃ k ∈ xs, k ≤ i) :
    ∃ e' d', declare edges access read e d f ctx = ok (e', d') ∧
      Stored vs row value e' d' (join g (description f xs).edge) := by
  obtain ⟨e₁, d₁, data, a⟩ :=
    path_refines adj cnt distinct fits f.route.deref f.priority 0#usize state
  obtain ⟨e₂, d₂, reverse, b⟩ :=
    path_refines adj cnt distinct fits f.reverse_route.deref f.feedback_priority 0#usize a
  rw [declare]
  simp only [data, reverse, bind_ok, uncurry, bne_iff_ne]
  split
  case isTrue different =>
    obtain ⟨start, get, minimum⟩ := first different
    obtain ⟨e₃, d₃, subset, c⟩ :=
      path_refines adj cnt distinct fits f.reverse_route.deref f.priority start b
    rw [get, bind_ok]
    refine ⟨_, _, subset, c.congr ?_⟩
    intro x _ y _
    have bound : (f.reverse_route.deref.val.map UScalar.val).length ≤ Usize.max := by
      simp
    have eq := uses_generic (j := start.val) (p := f.priority.val) (a := key x) (b := key y)
      (links := f.reverse_route.deref.val.map UScalar.val) (starts := xs)
      (fun i hi => minimum i (hi.trans_le bound))
    simp only [join, along, description, Path.edge, eq, Bool.or_assoc]
    simp [alloc.vec.Vec.deref]
  case isFalse equal =>
    have same := not_not.mp equal
    refine ⟨_, _, rfl, b.congr ?_⟩
    intro x _ y _
    simp only [join, along, description, Path.edge, Bool.or_eq_true, List.any_eq_true]
    have sub : (∃ k ∈ xs, uses (f.reverse_route.val.map UScalar.val) f.priority.val k
        (key x) (key y)) → uses (f.reverse_route.val.map UScalar.val) f.feedback_priority.val
          0 (key x) (key y) := by
      rintro ⟨k, _, use⟩
      rw [same] at use
      obtain ⟨p, q, i, _, back, front⟩ := uses_iff.mp use
      exact uses_iff.mpr ⟨p, q, i, Nat.zero_le _, back, front⟩
    simp only [alloc.vec.Vec.deref, show (0#usize).val = 0 from rfl]
    grind

end PfcControl.Scope
