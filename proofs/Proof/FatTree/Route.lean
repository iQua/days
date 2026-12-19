import Proof.FatTree.Shape
import Proof.Rail.Flows

/-! Every routed flow on the fat tree hands the sink the links of its selected path and of the
reversed path, or the first flow off the edge layer refuses the workload. -/

namespace FatTreeProof

open Aeneas Aeneas.Std Result Protocols RustRail FatTreeSpec RailProof
open RailSpec (Node hops)

theorem reads_usize :
    RailProof.Reads Usize.Insts.DaysScenarioCompileRoutesSwitch (fun s => UScalar.cast .U64 s) := by
  intro s; rfl

theorem cast_usize_val (s : Usize) : (UScalar.cast .U64 s).val = s.val := cast64 s

theorem reversed_loop (path : Slice Usize) (acc : alloc.vec.Vec Usize) (pos : Usize)
    (hp : pos.val ≤ path.length) (room : acc.length + pos.val ≤ Usize.max) :
    scenario.compile.routes.reversed_loop path acc pos ⦃ v =>
      v.val = acc.val ++ (path.val.take pos.val).reverse ⦄ := by
  rw [scenario.compile.routes.reversed_loop.eq_def]
  by_cases z : pos.val = 0
  · have : ¬ pos > 0#usize := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, z, List.take_zero, List.reverse_nil, List.append_nil]
  · have : pos > 0#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    obtain ⟨p1, hp1, p1v, _⟩ := success (Usize.sub_spec (x := pos) (y := 1#usize) (by scalar_tac))
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec path p1 (by
      simp [Slice.length] at hp ⊢; scalar_tac))
    obtain ⟨a1, ha1, a1v⟩ := success (alloc.vec.Vec.push_spec acc x (by scalar_tac))
    have ih := reversed_loop path a1 p1 (by scalar_tac) (by
      simp [alloc.vec.Vec.length] at room ⊢; rw [a1v]; simp; scalar_tac)
    simp only [hp1, bind_ok, hx, ha1]
    apply WP.spec_mono ih
    intro v hv
    rw [hv, a1v, List.append_assoc]
    congr 1
    have p1e : p1.val + 1 = pos.val := by scalar_tac
    rw [← p1e, List.take_succ_eq_append_getElem (by simp [Slice.length] at hp; omega),
      List.reverse_append]
    simp [xv]
termination_by pos.val
decreasing_by scalar_tac

theorem reversed_spec (path : Slice Usize) :
    ∃ v, scenario.compile.routes.reversed path = ok v ∧ v.val = path.val.reverse := by
  have := reversed_loop path (alloc.vec.Vec.with_capacity Usize (Slice.len path)) (Slice.len path)
    (by simp [Slice.length]) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.length])
  obtain ⟨v, hv, vv⟩ := success this
  refine ⟨v, by simp [scenario.compile.routes.reversed, hv], ?_⟩
  rw [vv]; simp [alloc.vec.Vec.with_capacity, Slice.length]

/-- Links of the fabric: each host of `hosts` to and from its switch, each cable both ways. -/
def TreeWired (t : Tree) (hosts : Nat → Prop) (attach : Nat → Nat) : Node × Node → Prop
  | (.host h, .switch s) => hosts h ∧ s = attach h
  | (.switch s, .host h) => hosts h ∧ s = attach h
  | (.switch a, .switch b) => (a, b) ∈ t.cables ∨ (b, a) ∈ t.cables
  | (.host _, .host _) => False

theorem edge_cable (t : Tree) (hw : 0 < t.width) (s : Nat) (hs : s < t.leaves) (g : Nat)
    (hg : g < t.width) : (s, t.agg (t.pod s) g) ∈ t.cables := by
  simp only [Tree.cables, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  left
  refine ⟨t.pod s, ?_, s % t.width, Nat.mod_lt _ hw, g, hg, ?_⟩
  · simp only [Tree.pod]; rw [Nat.div_lt_iff_lt_mul hw]; exact hs
  · simp only [Tree.edge, Tree.pod, Prod.mk.injEq, and_true]
    exact Nat.div_add_mod' s t.width

theorem agg_cable (t : Tree) (p g c : Nat) (hp : p < t.k) (hg : g < t.width) (hc : c < t.width) :
    (t.agg p g, t.core g c) ∈ t.cables := by
  simp only [Tree.cables, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  right
  exact ⟨p, hp, g, hg, c, hc, rfl⟩

theorem pod_lt (t : Tree) (f : Fits t) (s : Nat) (hs : s < t.leaves) : t.pod s < t.k := by
  simp only [Tree.pod]; rw [Nat.div_lt_iff_lt_mul f.width_pos]; exact hs

/-- Every hop of a selected path is a cable of the tree, in either direction. -/
theorem route_hops (t : Tree) (f : Fits t) (s d h : Nat) (hs : s < t.leaves) (hd : d < t.leaves)
    (p : List Nat) (hp : t.route s d h = some p) :
    ∀ l ∈ hops p, TreeWired t hosts attach l := by
  have hw := f.width_pos
  rw [route_eq t f s d h hs hd, Option.some.injEq] at hp
  subst hp
  have a := Nat.mod_lt h hw
  have c := Nat.mod_lt (h / 2 ^ 32) hw
  split
  · simp [hops]
  · split
    · rename_i _ same
      intro l hl
      simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact .inl (edge_cable t hw s hs _ a)
      · simp only [TreeWired]; right; rw [same]; exact edge_cable t hw d hd _ a
    · intro l hl
      simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact .inl (edge_cable t hw s hs _ a)
      · exact .inl (agg_cable t _ _ _ (pod_lt t f s hs) a c)
      · simp only [TreeWired]; right; exact agg_cable t _ _ _ (pod_lt t f d hd) a c
      · simp only [TreeWired]; right; exact edge_cable t hw d hd _ a

/-- And so is every hop of the reversed path. -/
theorem route_hops_rev (t : Tree) (f : Fits t) (s d h : Nat) (hs : s < t.leaves)
    (hd : d < t.leaves) (p : List Nat) (hp : t.route s d h = some p) :
    ∀ l ∈ hops p.reverse, TreeWired t hosts attach l := by
  have hw := f.width_pos
  rw [route_eq t f s d h hs hd, Option.some.injEq] at hp
  subst hp
  have a := Nat.mod_lt h hw
  have c := Nat.mod_lt (h / 2 ^ 32) hw
  split
  · simp [hops]
  · split
    · rename_i _ same
      intro l hl
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.singleton_append, hops, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact .inl (by rw [same]; exact edge_cable t hw d hd _ a)
      · simp only [TreeWired]; right; exact edge_cable t hw s hs _ a
    · intro l hl
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.singleton_append, hops, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact .inl (edge_cable t hw d hd _ a)
      · exact .inl (agg_cable t _ _ _ (pod_lt t f d hd) a c)
      · simp only [TreeWired]; right; exact agg_cable t _ _ _ (pod_lt t f s hs) a c
      · simp only [TreeWired]; right; exact edge_cable t hw s hs _ a

/-- The specification's input: each flow's endpoints and hash if it crosses the fabric. -/
def flowsOf (n : Nat) (rt : Nat → Bool) (ep : Nat → U64 × U64) (hash : Nat → U64) :
    List (Option (Nat × Nat × Nat)) :=
  (List.range n).map fun i => if rt i then some ((ep i).1.val, (ep i).2.val, (hash i).val) else none

theorem flowsOf_drop (n : Nat) (rt : Nat → Bool) (ep : Nat → U64 × U64) (hash : Nat → U64)
    (i : Nat) (hi : i < n) :
    (flowsOf n rt ep hash).drop i =
      (if rt i then some ((ep i).1.val, (ep i).2.val, (hash i).val) else none) ::
        (flowsOf n rt ep hash).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [flowsOf]; omega)]
  simp [flowsOf]

/-- The routed flows of a sequence starting at flow `start`, with their specified links. -/
def callsOf (start : Nat) :
    List (Option (Nat × Nat × Nat)) → List (List (Node × Node) × List (Node × Node)) →
      List (Nat × (List (Node × Node) × List (Node × Node)))
  | some _ :: ms, r :: rs => (start, r) :: callsOf (start + 1) ms rs
  | none :: ms, _ :: rs => callsOf (start + 1) ms rs
  | _, _ => []

/-- The attachment switches and hashes as the router reads them, for the flows it routes. -/
structure Hashed {H : Type} (HI : scenario.compile.routes.Hashes H) (hashes : H) (n : Usize)
    (rt : Nat → Bool) (ep : Nat → U64 × U64) (attach : Nat → Nat) (hash : Nat → U64) : Prop where
  source : ∀ i : Usize, i.val < n.val → rt i.val →
    ∃ x, HI.switch hashes (ep i.val).1 = ok x ∧ x.val = attach (ep i.val).1.val
  target : ∀ i : Usize, i.val < n.val → rt i.val →
    ∃ x, HI.switch hashes (ep i.val).2 = ok x ∧ x.val = attach (ep i.val).2.val
  hash : ∀ i : Usize, i.val < n.val → rt i.val → HI.hash hashes i = ok (hash i.val)

/-- The hosts of the routed flows. -/
def Endpoint (n : Nat) (rt : Nat → Bool) (ep : Nat → U64 × U64) (h : Nat) : Prop :=
  ∃ i < n, rt i ∧ (h = (ep i).1.val ∨ h = (ep i).2.val)

theorem links_wired (t : Tree) (f : Fits t) (hosts : Nat → Prop) (attach : Nat → Nat)
    (src dst h : Nat) (hsrc : hosts src) (hdst : hosts dst) (hs : attach src < t.leaves)
    (hd : attach dst < t.leaves) (p : List Nat) (hp : t.route (attach src) (attach dst) h = some p) :
    (∀ l ∈ RailSpec.links src dst p, TreeWired t hosts attach l) ∧
      ∀ l ∈ RailSpec.links dst src p.reverse, TreeWired t hosts attach l := by
  have mid := route_hops (hosts := hosts) (attach := attach) t f _ _ h hs hd p hp
  have rmid := route_hops_rev (hosts := hosts) (attach := attach) t f _ _ h hs hd p hp
  rw [route_eq t f _ _ h hs hd, Option.some.injEq] at hp
  have head : p.head? = some (attach src) := by rw [← hp]; split <;> [rfl; split <;> rfl]
  have last : p.getLast? = some (attach dst) := by
    rw [← hp]; split
    · rename_i e; simp [e]
    · split <;> simp
  have rhead : p.reverse.head? = some (attach dst) := by rw [List.head?_reverse, last]
  have rlast : p.reverse.getLast? = some (attach src) := by rw [List.getLast?_reverse, head]
  constructor
  · intro l hl
    simp only [RailSpec.links, head, last, List.cons_append, List.mem_cons, List.mem_append,
      List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl | rfl
    · exact ⟨hsrc, rfl⟩
    · exact mid l hl
    · exact ⟨hdst, rfl⟩
  · intro l hl
    simp only [RailSpec.links, rhead, rlast, List.cons_append, List.mem_cons, List.mem_append,
      List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | hl | rfl
    · exact ⟨hdst, rfl⟩
    · exact rmid l hl
    · exact ⟨hsrc, rfl⟩

theorem route_length (t : Tree) (f : Fits t) (s d h : Nat) (hs : s < t.leaves) (hd : d < t.leaves)
    (p : List Nat) (hp : t.route s d h = some p) : 0 < p.length ∧ p.length ≤ 5 := by
  rw [route_eq t f s d h hs hd, Option.some.injEq] at hp
  subst hp
  split
  · simp
  · split <;> simp

/-- The image routes of one selected path: forward along it, feedback along its reverse. -/
theorem emit_refines {L I : Type} (LI : scenario.compile.routes.Links L I) (t : Tree) (f : Fits t)
    (hosts : Nat → Prop) (attach : Nat → Nat) (links : L) (id : scenario.ids.LinkKey → I)
    (hl : Lookup LI links id (TreeWired t hosts attach)) (src dst : U64) (h : Nat)
    (hsrc : hosts src.val) (hdst : hosts dst.val) (hs : attach src.val < t.leaves)
    (hd : attach dst.val < t.leaves) (p : List Nat)
    (hp : t.route (attach src.val) (attach dst.val) h = some p) (path : alloc.vec.Vec Usize)
    (pv : path.val.map (·.val) = p) :
    ∃ fw fb, scenario.compile.routes.image_route LI Usize.Insts.DaysScenarioCompileRoutesSwitch
        links src dst (alloc.vec.Vec.deref path) = ok fw ∧
      (do
        let v ← scenario.compile.routes.reversed (alloc.vec.Vec.deref path)
        scenario.compile.routes.image_route LI Usize.Insts.DaysScenarioCompileRoutesSwitch links dst
          src (alloc.vec.Vec.deref v)) = ok fb ∧
      Emits id (fw, fb) (RailSpec.links src.val dst.val p, RailSpec.links dst.val src.val p.reverse) := by
  obtain ⟨w1, w2⟩ := links_wired t f hosts attach src.val dst.val h hsrc hdst hs hd p hp
  obtain ⟨lp, lq⟩ := route_length t f _ _ h hs hd p hp
  have room : 5 < Usize.max := by scalar_tac
  have mapc : ∀ xs : List Usize, xs.map (fun s => (UScalar.cast .U64 s).val) = xs.map (·.val) := by
    intro xs; simp [cast_usize_val]
  have plen : path.val.length = p.length := by rw [← pv, List.length_map]
  obtain ⟨fw, hfw, ka, fwv, kav⟩ := image_route_refines LI Usize.Insts.DaysScenarioCompileRoutesSwitch
    links id _ hl _ reads_usize src dst (alloc.vec.Vec.deref path)
    (by simp [alloc.vec.Vec.deref, Slice.length]; omega)
    (by simp [alloc.vec.Vec.deref, Slice.length]; omega)
    (by simpa [alloc.vec.Vec.deref, mapc, pv] using w1)
  obtain ⟨v, hv, vv⟩ := reversed_spec (alloc.vec.Vec.deref path)
  have rv : (alloc.vec.Vec.deref v).val.map (·.val) = p.reverse := by
    simp [alloc.vec.Vec.deref] at vv ⊢; rw [vv, List.map_reverse, pv]
  obtain ⟨fb, hfb, kb, fbv, kbv⟩ := image_route_refines LI Usize.Insts.DaysScenarioCompileRoutesSwitch
    links id _ hl _ reads_usize dst src (alloc.vec.Vec.deref v)
    (by have := congrArg List.length rv; simp [alloc.vec.Vec.deref, Slice.length] at this ⊢; omega)
    (by have := congrArg List.length rv; simp [alloc.vec.Vec.deref, Slice.length] at this ⊢; omega)
    (by rw [mapc, rv]; exact w2)
  refine ⟨fw, fb, hfw, by simp only [hv, bind_ok, hfb], ka, kb, fwv, ?_, fbv, ?_⟩
  · rw [kav, mapc]; simp [alloc.vec.Vec.deref, pv]
  · rw [kbv, mapc, rv]

theorem loop_refines {F H L R I : Type} (FI : scenario.compile.routes.Flows F)
    (HI : scenario.compile.routes.Hashes H) (LI : scenario.compile.routes.Links L I)
    (RI : scenario.compile.routes.Routed R I) (t : Tree) (f : Fits t) (leaves width : Usize)
    (hlv : leaves.val = t.leaves) (hwv : width.val = t.width) (flows : F) (n : Usize)
    (hr : Accepts RI n) (rt : Nat → Bool) (ep : Nat → U64 × U64) (hv : View FI flows n rt ep)
    (attach : Nat → Nat) (hash : Nat → U64) (hashes : H)
    (hh : Hashed HI hashes n rt ep attach hash) (links : L) (id : scenario.ids.LinkKey → I)
    (hl : Lookup LI links id (TreeWired t (Endpoint n.val rt ep) attach)) (index : Usize)
    (hi : index.val ≤ n.val) (routed : R) :
    match t.routesFrom attach index.val ((flowsOf n.val rt ep hash).drop index.val) with
    | .ok rs => ∃ calls r', scenario.compile.routes.fat_tree_loop FI HI LI RI flows hashes links
        routed leaves width n index = ok (.Ok (), r') ∧ run RI routed calls = ok r' ∧
        List.Forall₂ (Call id) calls (callsOf index.val ((flowsOf n.val rt ep hash).drop index.val) rs)
    | .error e => ∃ j r', scenario.compile.routes.fat_tree_loop FI HI LI RI flows hashes links
        routed leaves width n index = ok (.Err (.Unreachable j), r') ∧ e = .unreachable j.val := by
  rw [scenario.compile.routes.fat_tree_loop.eq_def]
  by_cases lt : index.val < n.val
  · have lt' : index < n := by scalar_tac
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := n.hBounds; scalar_tac))
    simp at i1v
    have dec : n.val - i1.val < n.val - index.val := by omega
    rw [flowsOf_drop _ _ _ _ _ lt]
    have r := hv.routed index lt
    have ih := fun r0 => loop_refines FI HI LI RI t f leaves width hlv hwv flows n hr rt ep hv attach
      hash hashes hh links id hl i1 (by omega) r0
    rw [i1v] at ih
    cases hrt : rt index.val with
    | false =>
      have ih := ih routed
      simp only [Bool.false_eq_true, ↓reduceIte, Tree.routesFrom]
      cases hrest : t.routesFrom attach (index.val + 1) ((flowsOf n.val rt ep hash).drop
          (index.val + 1)) with
      | error e =>
        rw [hrest] at ih
        obtain ⟨j, r', run, ej⟩ := ih
        refine ⟨j, r', ?_, ej⟩
        simp only [lt', ↓reduceIte, r, hrt, Bool.false_eq_true, bind_ok, hi1, run]
      | ok rs =>
        rw [hrest] at ih
        obtain ⟨calls, r', loop, hrun, fw⟩ := ih
        refine ⟨calls, r', ?_, hrun, ?_⟩
        · simp only [lt', ↓reduceIte, r, hrt, Bool.false_eq_true, bind_ok, hi1, loop]
        · simp only [callsOf]
          exact fw
    | true =>
      simp only [↓reduceIte, Tree.routesFrom]
      have e := hv.source index lt
      have e2 := hv.target index lt
      obtain ⟨sw, hsw, swv⟩ := hh.source index lt hrt
      obtain ⟨dw, hdw, dwv⟩ := hh.target index lt hrt
      have hhash := hh.hash index lt hrt
      obtain ⟨o, ho, ov⟩ := select_refines t f leaves width sw dw (hash index.val) hlv hwv
      rw [swv, dwv] at ov
      cases hroute : t.route (attach (ep index.val).1.val) (attach (ep index.val).2.val)
          (hash index.val).val with
      | none =>
        rw [hroute] at ov
        cases o with
        | some _ => simp at ov
        | none =>
          refine ⟨index, routed, ?_, rfl⟩
          simp only [lt', ↓reduceIte, r, hrt, bind_ok, e, e2, hsw, hdw, hhash, ho]
      | some p =>
        rw [hroute] at ov
        cases o with
        | none => simp at ov
        | some path =>
          simp only [Option.map_some, Option.some.injEq] at ov
          have inside : attach (ep index.val).1.val < t.leaves ∧
              attach (ep index.val).2.val < t.leaves := by
            by_contra hc
            simp only [Tree.route, hc, ↓reduceIte, reduceCtorEq] at hroute
          have hsrc : Endpoint n.val rt ep (ep index.val).1.val := ⟨index.val, lt, hrt, .inl rfl⟩
          have hdst : Endpoint n.val rt ep (ep index.val).2.val := ⟨index.val, lt, hrt, .inr rfl⟩
          obtain ⟨fw, fb, hfw, hfb, em⟩ := emit_refines LI t f _ attach links id hl
            (ep index.val).1 (ep index.val).2 _ hsrc hdst inside.1 inside.2 p hroute path ov
          obtain ⟨r1, hr1⟩ := hr routed index fw fb lt
          have ih := ih r1
          have step : (do
              let forward ← scenario.compile.routes.image_route LI
                Usize.Insts.DaysScenarioCompileRoutesSwitch links (ep index.val).1 (ep index.val).2
                (alloc.vec.Vec.deref path)
              let v ← scenario.compile.routes.reversed (alloc.vec.Vec.deref path)
              let feedback ← scenario.compile.routes.image_route LI
                Usize.Insts.DaysScenarioCompileRoutesSwitch links (ep index.val).2 (ep index.val).1
                (alloc.vec.Vec.deref v)
              let routed1 ← RI.set routed index forward feedback
              let index1 ← index + 1#usize
              scenario.compile.routes.fat_tree_loop FI HI LI RI flows hashes links routed1 leaves
                width n index1) =
              scenario.compile.routes.fat_tree_loop FI HI LI RI flows hashes links r1 leaves
                width n i1 := by
            simp only [hfw, bind_ok]
            obtain ⟨v, hv', _⟩ := reversed_spec (alloc.vec.Vec.deref path)
            simp only [hv', bind_ok] at hfb ⊢
            simp only [hfb, bind_ok, hr1, hi1]
          cases hrest : t.routesFrom attach (index.val + 1) ((flowsOf n.val rt ep hash).drop
              (index.val + 1)) with
          | error err =>
            rw [hrest] at ih
            obtain ⟨j, r', run, ej⟩ := ih
            refine ⟨j, r', ?_, ej⟩
            simp only [lt', ↓reduceIte, r, hrt, bind_ok, e, e2, hsw, hdw, hhash, ho]
            rw [step, run]
          | ok rs =>
            rw [hrest] at ih
            obtain ⟨calls, r', loop, hrun, fw'⟩ := ih
            refine ⟨(index, fw, fb) :: calls, r', ?_, ?_, ?_⟩
            · simp only [lt', ↓reduceIte, r, hrt, bind_ok, e, e2, hsw, hdw, hhash, ho]
              rw [step, loop]
            · simp only [run, hr1, bind_ok, hrun]
            · simp only [callsOf]
              exact List.Forall₂.cons ⟨rfl, em⟩ fw'
  · have ge : ¬ index < n := by scalar_tac
    have eq : index.val = n.val := by omega
    have drop : (flowsOf n.val rt ep hash).drop index.val = [] := by
      rw [eq]; simp [flowsOf]
    rw [drop]
    simp only [Tree.routesFrom]
    refine ⟨[], routed, by simp only [ge, ↓reduceIte], rfl, ?_⟩
    simp [callsOf]
termination_by n.val - index.val
decreasing_by all_goals exact dec

/-- One switch graph is at most one fat tree. -/
theorem is_unique {t t' : Tree} {n : Nat} {edges : List (Nat × Nat)} (h : t.Is n edges)
    (h' : t'.Is n edges) : t = t' := by
  obtain ⟨kw, wp, _, hn, _⟩ := is_facts h
  obtain ⟨kw', wp', _, hn', _⟩ := is_facts h'
  have : t.width * t.width = t'.width * t'.width := by omega
  have w : t.width = t'.width := Nat.mul_self_inj.mp this
  have k : t.k = t'.k := by rw [kw, kw', w]
  cases t; cases t'
  exact congrArg Tree.mk k

theorem routes_of_is {t : Tree} {n : Nat} {edges : List (Nat × Nat)} (h : t.Is n edges)
    (attach : Nat → Nat) (fl : List (Option (Nat × Nat × Nat))) :
    FatTreeSpec.routes n edges attach fl = t.routesFrom attach 0 fl := by
  have ex : ∃ t : Tree, t.Is n edges := ⟨t, h⟩
  unfold FatTreeSpec.routes
  rw [dif_pos ex, is_unique (Classical.choose_spec ex) h]

theorem routes_of_not {n : Nat} {edges : List (Nat × Nat)} (h : ∀ t : Tree, ¬ t.Is n edges)
    (attach : Nat → Nat) (fl : List (Option (Nat × Nat × Nat))) :
    FatTreeSpec.routes n edges attach fl = .error .notFatTree := by
  have ex : ¬ ∃ t : Tree, t.Is n edges := fun ⟨t, ht⟩ => h t ht
  unfold FatTreeSpec.routes
  rw [dif_neg ex]

/-- `routes::fat_tree` is the specification's `routes`: on a graph that is no fat tree it refuses
before any flow; on the fat tree every routed flow, in order, hands the sink the links of its
selected path and of the reversed path; the first routed flow off the edge layer refuses. -/
theorem fat_tree_refines {G F H L R I : Type} (GI : topos.route.fat_tree.Graph G)
    (FI : scenario.compile.routes.Flows F) (HI : scenario.compile.routes.Hashes H)
    (LI : scenario.compile.routes.Links L I) (RI : scenario.compile.routes.Routed R I) (graph : G)
    (nodes : Nat) (edges : List (Nat × Nat)) (hg : FatTreeProof.Reads GI graph nodes edges)
    (flows : F) (n : Usize) (hr : Accepts RI n) (rt : Nat → Bool) (ep : Nat → U64 × U64)
    (hv : View FI flows n rt ep) (attach : Nat → Nat) (hash : Nat → U64) (hashes : H)
    (hh : Hashed HI hashes n rt ep attach hash) (links : L) (id : scenario.ids.LinkKey → I)
    (hl : ∀ t : Tree, t.Is nodes edges → Lookup LI links id (TreeWired t (Endpoint n.val rt ep) attach))
    (routed : R) :
    match FatTreeSpec.routes nodes edges attach (flowsOf n.val rt ep hash) with
    | .ok rs => ∃ calls r', scenario.compile.routes.fat_tree GI FI HI LI RI graph flows hashes links
        routed = ok (.Ok (), r') ∧ run RI routed calls = ok r' ∧
        List.Forall₂ (Call id) calls (callsOf 0 (flowsOf n.val rt ep hash) rs)
    | .error .notFatTree => scenario.compile.routes.fat_tree GI FI HI LI RI graph flows hashes links
        routed = ok (.Err .NotFatTree, routed)
    | .error (.unreachable j) => ∃ j' r', scenario.compile.routes.fat_tree GI FI HI LI RI graph
        flows hashes links routed = ok (.Err (.Unreachable j'), r') ∧ j'.val = j := by
  obtain ⟨o, ho, some_case, none_case⟩ := shape_spec GI graph nodes edges hg
  unfold scenario.compile.routes.fat_tree
  simp only [ho, bind_ok]
  cases o with
  | none =>
    rw [routes_of_not (none_case rfl)]
  | some lwk =>
    obtain ⟨L, W, k⟩ := lwk
    obtain ⟨is, hL, hW⟩ := some_case L W k rfl
    rw [routes_of_is is]
    have f : Fits ⟨k.val⟩ := ⟨is.2.1, is.1, by rw [← is.2.2.1]; exact hg.bound⟩
    have loop := loop_refines FI HI LI RI ⟨k.val⟩ f L W hL hW flows n hr rt ep hv attach hash
      hashes hh links id (hl _ is) 0#usize (by simp) routed
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at loop
    simp only [hv.count, bind_ok]
    split at loop
    · rename_i rs hrs
      rw [hrs]
      exact loop
    · rename_i e he
      rw [he]
      obtain ⟨j, r', run, rfl⟩ := loop
      exact ⟨j, r', run, rfl⟩

end FatTreeProof
