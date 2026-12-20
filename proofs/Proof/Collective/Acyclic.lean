import Proof.Collective.Groups

/-! The cycle check over the stage groups' `after` edges (`groups::acyclic`): it accepts a graph
exactly when some depth decreases along every edge, and otherwise names a group on a cycle. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints DependencySpec

/-- The graph boundary's contract: `count` groups, `deg u` edges from `u`, the `c`-th to `e u c`,
which is a group. -/
structure GraphOk {T : Type} (GI : scenario.compile.groups.Graph T) (graph : T) (count : Nat)
    (deg : Nat → Nat) (e : Nat → Nat → Nat) : Prop where
  size : ∃ c : Usize, GI.count graph = ok c ∧ c.val = count
  degree : ∀ u : Usize, u.val < count → ∃ d : Usize, GI.degree graph u = ok d ∧ d.val = deg u.val
  edge : ∀ u c : Usize, u.val < count → c.val < deg u.val →
    ∃ v : Usize, GI.edge graph u c = ok v ∧ v.val = e u.val c.val
  closed : ∀ u < count, ∀ c < deg u, e u c < count

/-- The successors of `u`, in order. -/
def edgesOf (deg : Nat → Nat) (e : Nat → Nat → Nat) (u : Nat) : List Nat :=
  (List.range (deg u)).map (e u)

/-- A group's state as a natural: 0 unvisited, 1 on the walk's path, 2 finished. -/
def stv (st : List U8) (u : Nat) : Nat := (st[u]!).val

/-- The first `fr.length` entries of the stack hold the frames `fr`. -/
def Frames (stack : alloc.vec.Vec (Usize × Usize)) (fr : List (Nat × Nat)) : Prop :=
  fr.length ≤ stack.val.length ∧
    ∀ i < fr.length, ((stack.val[i]!).1.val, (stack.val[i]!).2.val) = fr[i]!

/-- Consecutive frames: the earlier group's last edge taken leads to the later group. -/
def Step (e : Nat → Nat → Nat) (p q : Nat × Nat) : Prop := 1 ≤ p.2 ∧ e p.1 (p.2 - 1) = q.1

/-- What the walk keeps: the states, the path on the stack with each group's next edge, and a
rank that decreases along the edges of every finished group. -/
structure WalkInv (count : Nat) (deg : Nat → Nat) (e : Nat → Nat → Nat) (st : List U8)
    (fr : List (Nat × Nat)) (ρ : Nat → Nat) (N : Nat) : Prop where
  len : st.length = count
  vals : ∀ u < count, stv st u ≤ 2
  frames : ∀ p ∈ fr, p.1 < count ∧ stv st p.1 = 1 ∧ p.2 ≤ deg p.1
  nodup : (fr.map Prod.fst).Nodup
  gray : ∀ u < count, stv st u = 1 → u ∈ fr.map Prod.fst
  chain : fr.IsChain (Step e)
  body : ∀ p ∈ fr.dropLast, ∀ c, c + 1 < p.2 → stv st (e p.1 c) = 2
  top : ∀ p ∈ fr.getLast?, ∀ c < p.2, stv st (e p.1 c) = 2
  closure : ∀ u < count, stv st u = 2 → ∀ c < deg u, stv st (e u c) = 2
  rank : ∀ u < count, stv st u = 2 → ρ u < N ∧ ∀ c < deg u, ρ (e u c) < ρ u

/-- The walk's measure: each frame's remaining edges plus one, and each unvisited group's edges
plus two. -/
def walkMeasure (count : Nat) (deg : Nat → Nat) (st : List U8) (fr : List (Nat × Nat)) : Nat :=
  (fr.map fun p => deg p.1 - p.2 + 1).sum +
    ((List.range count).map fun u => if stv st u = 0 then deg u + 2 else 0).sum

theorem sum_range_update (f g : Nat → Nat) (x : Nat) :
    ∀ n, x < n → (∀ u, u ≠ x → f u = g u) →
      ((List.range n).map f).sum + g x = ((List.range n).map g).sum + f x := by
  intro n hx hfg
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    by_cases e : x = n
    · subst e
      have : ((List.range x).map f).sum = ((List.range x).map g).sum := by
        congr 1; apply List.map_congr_left; intro u hu
        exact hfg u (by simp at hu; omega)
      omega
    · have := ih (by omega)
      rw [hfg n (Ne.symm e)]; omega

theorem stv_set (st : List U8) (x : Nat) (b : U8) (u : Nat) (hx : x < st.length) :
    stv (st.set x b) u = if u = x then b.val else stv st u := by
  unfold stv
  by_cases e : u = x
  · subst e; simp [hx]
  · simp [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]

theorem mem_edgesOf {deg : Nat → Nat} {e : Nat → Nat → Nat} {u v : Nat} :
    v ∈ edgesOf deg e u ↔ ∃ c < deg u, e u c = v := by
  simp [edgesOf]

theorem path_snoc {edges : Nat → List Nat} {a b c : Nat} (p : Path edges a b) (h : c ∈ edges b) :
    Path edges a c := by
  induction p with
  | edge hv => exact Path.step hv (Path.edge h)
  | step hv _ ih => exact Path.step hv (ih h)

/-- Along the stack's frames each group reaches every later one. -/
theorem frames_reach {deg : Nat → Nat} {e : Nat → Nat → Nat} {fr : List (Nat × Nat)}
    (hchain : ∀ i, i + 1 < fr.length → 1 ≤ (fr[i]!).2 ∧
      e (fr[i]!).1 ((fr[i]!).2 - 1) = (fr[i + 1]!).1)
    (hdeg : ∀ i < fr.length, (fr[i]!).2 ≤ deg (fr[i]!).1) :
    ∀ k i, i + k < fr.length → (fr[i]!).1 = (fr[i + k]!).1 ∨
      Path (edgesOf deg e) (fr[i]!).1 (fr[i + k]!).1 := by
  intro k
  induction k with
  | zero => intro i _; exact Or.inl rfl
  | succ k ih =>
    intro i hi
    have step : (fr[i + k + 1]!).1 ∈ edgesOf deg e (fr[i + k]!).1 := by
      obtain ⟨h1, h2⟩ := hchain (i + k) (by omega)
      rw [mem_edgesOf]
      exact ⟨_, by have := hdeg (i + k) (by omega); omega, h2⟩
    rcases ih i (by omega) with h | h
    · right; rw [h, show i + (k + 1) = i + k + 1 by omega]; exact Path.edge step
    · right; rw [show i + (k + 1) = i + k + 1 by omega]; exact path_snoc h step

/-- Along the frames' chain every group reaches the last one. -/
theorem chain_reach {deg : Nat → Nat} {e : Nat → Nat → Nat} :
    ∀ (l : List (Nat × Nat)), l.IsChain (Step e) → (∀ p ∈ l, p.2 ≤ deg p.1) →
      ∀ a ∈ l, ∀ t, l.getLast? = some t → a.1 = t.1 ∨ Path (edgesOf deg e) a.1 t.1
  | [], _, _, a, ha, _, _ => by simp at ha
  | [x], _, _, a, ha, t, ht => by
    simp at ha ht; subst ha; subst ht; exact Or.inl rfl
  | x :: y :: rest, hc, hd, a, ha, t, ht => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨h1, h2⟩, hrest⟩ := hc
    have ih := chain_reach (y :: rest) hrest (fun p hp => hd p (List.mem_cons_of_mem _ hp))
    have ht' : (y :: rest).getLast? = some t := by simpa using ht
    rcases List.mem_cons.mp ha with rfl | ha
    · have edge : y.1 ∈ edgesOf deg e a.1 := by
        rw [mem_edgesOf]; exact ⟨a.2 - 1, by have := hd a (by simp); omega, h2⟩
      rcases ih y (by simp) t ht' with h | h
      · right; rw [← h]; exact Path.edge edge
      · right; exact Path.step edge h
    · exact ih a ha t ht'

theorem stv_set_self (st : List U8) (x : Nat) (b : U8) (hx : x < st.length) :
    stv (st.set x b) x = b.val := by rw [stv_set st x b x hx]; simp

theorem stv_set_ne (st : List U8) (x : Nat) (b : U8) (u : Nat) (hx : x < st.length) (h : u ≠ x) :
    stv (st.set x b) u = stv st u := by rw [stv_set st x b u hx]; simp [h]

theorem inv_skip {count : Nat} {deg : Nat → Nat} {e : Nat → Nat → Nat} {st : List U8}
    {pre : List (Nat × Nat)} {top : Nat × Nat} {ρ : Nat → Nat} {N : Nat}
    (inv : WalkInv count deg e st (pre ++ [top]) ρ N) (hc : top.2 < deg top.1)
    (h2 : stv st (e top.1 top.2) = 2) :
    WalkInv count deg e st (pre ++ [(top.1, top.2 + 1)]) ρ N := by
  have ft := inv.frames top (by simp)
  refine ⟨inv.len, inv.vals, ?_, ?_, ?_, ?_, ?_, ?_, inv.closure, inv.rank⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact inv.frames p (by simp [hp])
    · simp at hp; subst hp; exact ⟨ft.1, ft.2.1, by simpa using hc⟩
  · simpa using inv.nodup
  · intro u hu h1; simpa using inv.gray u hu h1
  · have c := inv.chain
    rw [List.isChain_append] at c ⊢
    refine ⟨c.1, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    simp at hy; subst hy
    have := c.2.2 x hx top (by simp)
    exact this
  · intro p hp c hc'
    exact inv.body p (by simpa using hp) c hc'
  · intro p hp c hc'
    simp at hp; subst hp
    by_cases hlt : c < top.2
    · exact inv.top top (by simp) c hlt
    · have : c = top.2 := by simp at hc'; omega
      subst this; exact h2

theorem inv_push {count : Nat} {deg : Nat → Nat} {e : Nat → Nat → Nat} {st : List U8}
    {pre : List (Nat × Nat)} {top : Nat × Nat} {ρ : Nat → Nat} {N : Nat}
    (closed : ∀ u < count, ∀ c < deg u, e u c < count)
    (inv : WalkInv count deg e st (pre ++ [top]) ρ N) (hc : top.2 < deg top.1)
    (h0 : stv st (e top.1 top.2) = 0) :
    WalkInv count deg e (st.set (e top.1 top.2) 1#u8)
      (pre ++ [(top.1, top.2 + 1)] ++ [(e top.1 top.2, 0)]) ρ N := by
  set x := e top.1 top.2 with hx
  have ft := inv.frames top (by simp)
  have xc : x < count := closed _ ft.1 _ hc
  have xl : x < st.length := by rw [inv.len]; exact xc
  have s1 : stv (st.set x 1#u8) x = 1 := by rw [stv_set_self st x _ xl]; rfl
  have ne1 : ∀ u, stv st u = 1 → u ≠ x := by intro u h e'; subst e'; omega
  have ne2 : ∀ u, stv st u = 2 → u ≠ x := by intro u h e'; subst e'; omega
  have same : ∀ u, u ≠ x → stv (st.set x 1#u8) u = stv st u := fun u h => stv_set_ne st x _ u xl h
  refine ⟨by simp [inv.len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    by_cases e' : u = x
    · subst e'; rw [s1]; omega
    · rw [same u e']; exact inv.vals u hu
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · have f := inv.frames p (by simp [hp])
        exact ⟨f.1, by rw [same _ (ne1 _ f.2.1)]; exact f.2.1, f.2.2⟩
      · simp at hp; subst hp
        exact ⟨ft.1, by rw [same _ (ne1 _ ft.2.1)]; exact ft.2.1, by simpa using hc⟩
    · simp at hp; subst hp; exact ⟨xc, s1, by simp⟩
  · have nd := inv.nodup
    simp only [List.map_append, List.map_cons, List.map_nil] at nd ⊢
    rw [List.nodup_append]
    refine ⟨nd, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp at hb; subst hb
    intro e'
    have : stv st a = 1 := by
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨q, hq, hqa⟩ := List.mem_map.mp ha
        rw [← hqa]; exact (inv.frames q (by simp [hq])).2.1
      · simp at ha; rw [ha]; exact ft.2.1
    rw [e'] at this; omega
  · intro u hu h1
    by_cases e' : u = x
    · subst e'; simp
    · rw [same u e'] at h1
      have := inv.gray u hu h1
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append] at this ⊢
      exact Or.inl this
  · have c := inv.chain
    rw [List.isChain_append] at c
    rw [List.isChain_append]
    refine ⟨?_, List.isChain_singleton _, ?_⟩
    · rw [List.isChain_append]
      refine ⟨c.1, List.isChain_singleton _, ?_⟩
      intro a ha b hb
      simp at hb; subst hb
      exact c.2.2 a ha top (by simp)
    · intro a ha b hb
      simp at ha hb; subst ha; subst hb
      exact ⟨by omega, by simp [hx]⟩
  · intro p hp c hc'
    rw [List.dropLast_append_of_ne_nil (by simp)] at hp
    simp only [List.dropLast_singleton, List.append_nil] at hp
    rcases List.mem_append.mp hp with hp | hp
    · have := inv.body p (by simpa using hp) c hc'
      rw [same _ (ne2 _ this)]; exact this
    · simp at hp; subst hp
      have := inv.top top (by simp) c (by simp at hc'; omega)
      rw [same _ (ne2 _ this)]; exact this
  · intro p hp c hc'
    simp at hp; subst hp; simp at hc'
  · intro u hu h2 c hc'
    have hu2 : stv st u = 2 := by
      by_cases e' : u = x
      · subst e'; rw [s1] at h2; omega
      · rwa [same u e'] at h2
    have := inv.closure u hu hu2 c hc'
    rw [same _ (ne2 _ this)]; exact this
  · intro u hu h2
    have hu2 : stv st u = 2 := by
      by_cases e' : u = x
      · subst e'; rw [s1] at h2; omega
      · rwa [same u e'] at h2
    exact inv.rank u hu hu2

theorem inv_pop {count : Nat} {deg : Nat → Nat} {e : Nat → Nat → Nat} {st : List U8}
    {pre : List (Nat × Nat)} {top : Nat × Nat} {ρ : Nat → Nat} {N : Nat}
    (closed : ∀ u < count, ∀ c < deg u, e u c < count)
    (inv : WalkInv count deg e st (pre ++ [top]) ρ N) (hc : deg top.1 ≤ top.2) :
    WalkInv count deg e (st.set top.1 2#u8) pre (Function.update ρ top.1 N) (N + 1) := by
  set t := top.1 with ht
  have ft := inv.frames top (by simp)
  have tl : t < st.length := by rw [inv.len]; exact ft.1
  have s2 : stv (st.set t 2#u8) t = 2 := by rw [stv_set_self st t _ tl]; rfl
  have same : ∀ u, u ≠ t → stv (st.set t 2#u8) u = stv st u := fun u h => stv_set_ne st t _ u tl h
  have ne2 : ∀ u, stv st u = 2 → u ≠ t := by intro u h e'; subst e'; rw [ft.2.1] at h; omega
  have notin : t ∉ pre.map Prod.fst := by
    have nd := inv.nodup
    simp only [List.map_append, List.map_cons, List.map_nil] at nd
    exact fun h => (List.nodup_append.mp nd).2.2 t h t (by simp [ht]) rfl
  have pre_ne : ∀ p ∈ pre, p.1 ≠ t := by
    intro p hp e'; apply notin; rw [← e']; exact List.mem_map_of_mem hp
  refine ⟨by simp [inv.len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    by_cases e' : u = t
    · rw [e', s2]
    · rw [same u e']; exact inv.vals u hu
  · intro p hp
    have f := inv.frames p (by simp [hp])
    exact ⟨f.1, by rw [same _ (pre_ne p hp)]; exact f.2.1, f.2.2⟩
  · have nd := inv.nodup
    simp only [List.map_append] at nd
    exact (List.nodup_append.mp nd).1
  · intro u hu h1
    have ut : u ≠ t := by intro e'; rw [e', s2] at h1; omega
    rw [same u ut] at h1
    have := inv.gray u hu h1
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
      at this
    rcases this with h | h
    · exact h
    · exact absurd h ut
  · exact (List.isChain_append.mp inv.chain).1
  · intro p hp c hc'
    have hp' : p ∈ (pre ++ [top]).dropLast := by
      rw [List.dropLast_append_of_ne_nil (by simp)]; simp [List.mem_of_mem_dropLast hp]
    have := inv.body p hp' c hc'
    rw [same _ (ne2 _ this)]; exact this
  · intro m hm c hc'
    have mp : m ∈ pre := List.mem_of_getLast? hm
    by_cases hlt : c + 1 < m.2
    · have hp' : m ∈ (pre ++ [top]).dropLast := by
        rw [List.dropLast_append_of_ne_nil (by simp)]; simp [mp]
      have := inv.body m hp' c hlt
      rw [same _ (ne2 _ this)]; exact this
    · have step := (List.isChain_append.mp inv.chain).2.2 m hm top (by simp)
      have : c = m.2 - 1 := by omega
      rw [this, step.2, ← ht, s2]
  · intro u hu h2 c hc'
    by_cases e' : u = t
    · subst e'
      have := inv.top top (by simp) c (by omega)
      rw [same _ (ne2 _ this)]; exact this
    · rw [same u e'] at h2
      have := inv.closure u hu h2 c hc'
      rw [same _ (ne2 _ this)]; exact this
  · intro u hu h2
    by_cases e' : u = t
    · subst e'
      refine ⟨by simp, fun c hc' => ?_⟩
      have h2c := inv.top top (by simp) c (by omega)
      have := (inv.rank _ (closed _ ft.1 c hc') h2c).1
      rw [Function.update_of_ne (ne2 _ h2c), Function.update_self]; exact this
    · rw [same u e'] at h2
      obtain ⟨r1, r2⟩ := inv.rank u hu h2
      refine ⟨by rw [Function.update_of_ne e']; omega, fun c hc' => ?_⟩
      have h2c := inv.closure u hu h2 c hc'
      rw [Function.update_of_ne e', Function.update_of_ne (ne2 _ h2c)]; exact r2 c hc'

/-- An edge to a group on the path closes a cycle through it. -/
theorem cycle_of_gray {count : Nat} {deg : Nat → Nat} {e : Nat → Nat → Nat} {st : List U8}
    {pre : List (Nat × Nat)} {top : Nat × Nat} {ρ : Nat → Nat} {N : Nat}
    (inv : WalkInv count deg e st (pre ++ [top]) ρ N) (hc : top.2 < deg top.1)
    (h1 : stv st (e top.1 top.2) = 1) (xc : e top.1 top.2 < count) :
    Path (edgesOf deg e) (e top.1 top.2) (e top.1 top.2) := by
  have g := inv.gray _ xc h1
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp g
  have edge : e top.1 top.2 ∈ edgesOf deg e top.1 := mem_edgesOf.mpr ⟨top.2, hc, rfl⟩
  rcases chain_reach (deg := deg) _ inv.chain (fun q hq => (inv.frames q hq).2.2) p hp top
    (by simp) with h | h
  · have hxt : e top.1 top.2 = top.1 := by rw [← hpx, h]
    apply Path.edge
    rw [show edgesOf deg e (e top.1 top.2) = edgesOf deg e top.1 by rw [hxt]]
    exact edge
  · rw [← hpx]; exact path_snoc h (by rw [hpx]; exact edge)

theorem measure_skip (count : Nat) (deg : Nat → Nat) (st : List U8) (pre : List (Nat × Nat))
    (top : Nat × Nat) (hc : top.2 < deg top.1) :
    walkMeasure count deg st (pre ++ [(top.1, top.2 + 1)]) + 1 =
      walkMeasure count deg st (pre ++ [top]) := by
  simp only [walkMeasure, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil]
  omega

theorem measure_push (count : Nat) (deg : Nat → Nat) (st : List U8) (pre : List (Nat × Nat))
    (top : Nat × Nat) (hc : top.2 < deg top.1) (x : Nat) (xc : x < count) (xl : x < st.length)
    (h0 : stv st x = 0) :
    walkMeasure count deg (st.set x 1#u8) (pre ++ [(top.1, top.2 + 1)] ++ [(x, 0)]) + 2 =
      walkMeasure count deg st (pre ++ [top]) := by
  have upd := sum_range_update (fun u => if stv (st.set x 1#u8) u = 0 then deg u + 2 else 0)
    (fun u => if stv st u = 0 then deg u + 2 else 0) x count xc (by
      intro u hu; simp only [stv_set_ne st x _ u xl hu])
  simp only [stv_set_self st x _ xl, h0] at upd
  simp only [walkMeasure, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil]
  have : (1#u8 : U8).val = 1 := rfl
  simp only [this] at upd
  simp at upd
  omega

theorem measure_pop (count : Nat) (deg : Nat → Nat) (st : List U8) (pre : List (Nat × Nat))
    (top : Nat × Nat) (hc : deg top.1 ≤ top.2) (tl : top.1 < st.length) (h1 : stv st top.1 = 1)
    (tc : top.1 < count) :
    walkMeasure count deg (st.set top.1 2#u8) pre + 1 = walkMeasure count deg st (pre ++ [top]) := by
  have upd := sum_range_update (fun u => if stv (st.set top.1 2#u8) u = 0 then deg u + 2 else 0)
    (fun u => if stv st u = 0 then deg u + 2 else 0) top.1 count tc (by
      intro u hu; simp only [stv_set_ne st top.1 _ u tl hu])
  simp only [stv_set_self st top.1 _ tl, h1] at upd
  have : (2#u8 : U8).val = 2 := rfl
  simp only [this] at upd
  simp at upd
  simp only [walkMeasure, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil]
  omega

/-! ## The walk over the shipped stack -/

theorem getElem!_append_left {α} [Inhabited α] (l m : List α) (i : Nat) (h : i < l.length) :
    (l ++ m)[i]! = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem getElem!_append_single {α} [Inhabited α] (l : List α) (x : α) :
    (l ++ [x])[l.length]! = x := by
  simp [List.getElem!_eq_getElem?_getD]

theorem frames_top {stack : alloc.vec.Vec (Usize × Usize)} {pre : List (Nat × Nat)}
    {top : Nat × Nat} (hF : Frames stack (pre ++ [top])) :
    pre.length < stack.val.length ∧
      ((stack.val[pre.length]!).1.val, (stack.val[pre.length]!).2.val) = top := by
  obtain ⟨hl, hv⟩ := hF
  simp at hl
  refine ⟨by omega, ?_⟩
  rw [hv pre.length (by simp), getElem!_append_single]

theorem frames_pop {stack : alloc.vec.Vec (Usize × Usize)} {pre : List (Nat × Nat)}
    {top : Nat × Nat} (hF : Frames stack (pre ++ [top])) : Frames stack pre := by
  obtain ⟨hl, hv⟩ := hF
  simp at hl
  refine ⟨by omega, fun i hi => ?_⟩
  rw [hv i (by simp; omega), getElem!_append_left _ _ _ hi]

theorem frames_set_top {stack : alloc.vec.Vec (Usize × Usize)} {pre : List (Nat × Nat)}
    {top : Nat × Nat} (hF : Frames stack (pre ++ [top])) (i : Usize) (hi : i.val = pre.length)
    (a b : Usize) :
    Frames (alloc.vec.Vec.set stack i (a, b)) (pre ++ [(a.val, b.val)]) := by
  obtain ⟨hl, hv⟩ := hF
  simp at hl
  refine ⟨by simp; omega, fun j hj => ?_⟩
  simp only [alloc.vec.Vec.set_val_eq]
  simp at hj
  by_cases e : j = pre.length
  · subst e
    simp [List.getElem!_eq_getElem?_getD, hi, List.getElem?_set_self (by omega : pre.length <
      stack.val.length)]
  · have hj' : j < pre.length := by omega
    have h1 := hv j (by simp; omega)
    rw [getElem!_append_left _ _ _ hj'] at h1
    rw [getElem!_append_left _ _ _ hj']
    have : (stack.val.set i.val (a, b))[j]! = stack.val[j]! := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega : i.val ≠ j)]
    rw [this]; exact h1

theorem frames_set {stack : alloc.vec.Vec (Usize × Usize)} {fr : List (Nat × Nat)}
    (hF : Frames stack fr) (depth : Usize) (hd : depth.val = fr.length) (x : Usize × Usize)
    (room : depth.val = stack.val.length → stack.val.length < Usize.max) :
    ∃ s', scenario.compile.groups.set stack depth x = ok s' ∧
      Frames s' (fr ++ [(x.1.val, x.2.val)]) := by
  obtain ⟨hl, hv⟩ := hF
  unfold scenario.compile.groups.set
  have tail : ∀ s' : alloc.vec.Vec (Usize × Usize), fr.length < s'.val.length →
      (∀ j < fr.length, s'.val[j]! = stack.val[j]!) → s'.val[fr.length]! = x →
      Frames s' (fr ++ [(x.1.val, x.2.val)]) := by
    intro s' hl' hsame hx
    refine ⟨by simp; omega, fun j hj => ?_⟩
    simp at hj
    by_cases e : j = fr.length
    · subst e; rw [hx, getElem!_append_single]
    · have hj' : j < fr.length := by omega
      rw [hsame j hj', getElem!_append_left _ _ _ hj']; exact hv j hj'
  by_cases hlt : depth < alloc.vec.Vec.len stack
  · simp only [hlt, ite_true]
    have hlt' : depth.val < stack.val.length := by simpa using hlt
    obtain ⟨⟨y, back⟩, hy, yv, bv⟩ := success (alloc.vec.Vec.index_mut_usize_spec stack depth hlt')
    simp only [alloc.vec.Vec.index_mut_slice_index, hy, bind_ok]
    refine ⟨_, rfl, tail _ (by rw [bv]; simp; omega) (fun j hj => ?_) ?_⟩
    · rw [bv]; simp only [alloc.vec.Vec.set_val_eq]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega : depth.val ≠ j)]
    · rw [bv]; simp only [alloc.vec.Vec.set_val_eq]
      simp [List.getElem!_eq_getElem?_getD, ← hd, List.getElem?_set_self hlt']
  · simp only [hlt, ite_false]
    have e : depth.val = stack.val.length := by
      have : ¬ depth.val < stack.val.length := by simpa using hlt
      omega
    obtain ⟨s', hs, sv⟩ := success (alloc.vec.Vec.push_spec stack x (room e))
    refine ⟨s', hs, tail s' (by rw [sv]; simp; omega) (fun j hj => ?_) ?_⟩
    · rw [sv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega : j < stack.val.length)]
    · rw [sv, ← hd, e]; simp [List.getElem!_eq_getElem?_getD]

theorem set_length (stack : alloc.vec.Vec (Usize × Usize)) (depth : Usize) (x : Usize × Usize)
    (hdl : depth.val ≤ stack.val.length)
    (room : depth.val = stack.val.length → stack.val.length < Usize.max)
    (s' : alloc.vec.Vec (Usize × Usize)) (h : scenario.compile.groups.set stack depth x = ok s') :
    s'.val.length ≤ max stack.val.length (depth.val + 1) := by
  unfold scenario.compile.groups.set at h
  by_cases hlt : depth < alloc.vec.Vec.len stack
  · simp only [hlt, ite_true] at h
    have hlt' : depth.val < stack.val.length := by simpa using hlt
    obtain ⟨⟨y, back⟩, hy, yv, bv⟩ := success (alloc.vec.Vec.index_mut_usize_spec stack depth hlt')
    simp only [alloc.vec.Vec.index_mut_slice_index, hy, bind_ok] at h
    change Result.ok (back x) = Result.ok s' at h
    rw [← Result.ok_injective h, bv]; simp
  · simp only [hlt, ite_false] at h
    have e : depth.val = stack.val.length := by
      have : ¬ depth.val < stack.val.length := by simpa using hlt
      omega
    obtain ⟨s2, hs2, sv⟩ := success (alloc.vec.Vec.push_spec stack x (room e))
    rw [hs2] at h
    rw [← Result.ok_injective h, sv]; simp; omega

theorem frames_length {count : Nat} {deg : Nat → Nat} {e : Nat → Nat → Nat} {st : List U8}
    {fr : List (Nat × Nat)} {ρ : Nat → Nat} {N : Nat} (inv : WalkInv count deg e st fr ρ N) :
    fr.length ≤ count := by
  have sub : fr.map Prod.fst ⊆ List.range count := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    simpa using (inv.frames p hp).1
  have := (inv.nodup.subperm sub).length_le
  simpa using this

theorem usize_le (x : Usize) : x.val ≤ Usize.max := by scalar_tac

theorem usize_succ (x y : Usize) (h : x.val < y.val) :
    x.val + (1#usize).val ≤ UScalar.max .Usize := by scalar_tac

/-- After the walk: on success no group is on the path and every visited group stays visited;
on a refusal, a group on a cycle. -/
def WalkPost (count : Nat) (deg : Nat → Nat) (e : Nat → Nat → Nat) (st0 : List U8)
    (res : core.result.Result Unit Usize × Slice U8 × alloc.vec.Vec (Usize × Usize)) : Prop :=
  match res.1 with
  | .Ok _ => (∃ ρ N, WalkInv count deg e res.2.1.val [] ρ N) ∧
      (∀ u < count, stv st0 u ≠ 0 → stv res.2.1.val u ≠ 0) ∧ res.2.2.val.length ≤ count
  | .Err v => v.val < count ∧ Path (edgesOf deg e) v.val v.val

theorem post_mono {count : Nat} {deg : Nat → Nat} {e : Nat → Nat → Nat} {st0 st1 : List U8}
    {res : core.result.Result Unit Usize × Slice U8 × alloc.vec.Vec (Usize × Usize)}
    (h : ∀ u < count, stv st0 u ≠ 0 → stv st1 u ≠ 0) (p : WalkPost count deg e st1 res) :
    WalkPost count deg e st0 res := by
  rcases res with ⟨r, sres, kres⟩
  cases r with
  | Ok _ => exact ⟨p.1, fun u hu h0 => p.2.1 u hu (h u hu h0), p.2.2⟩
  | Err v => exact p

theorem walk_loop_spec {T : Type} (GI : scenario.compile.groups.Graph T) (graph : T)
    (count : Nat) (deg : Nat → Nat) (e : Nat → Nat → Nat) (hG : GraphOk GI graph count deg e)
    (hcount : count ≤ Usize.max) :
    ∀ (n : Nat) (state : Slice U8) (stack : alloc.vec.Vec (Usize × Usize)) (depth : Usize)
      (fr : List (Nat × Nat)) (ρ : Nat → Nat) (N : Nat),
      walkMeasure count deg state.val fr = n → Frames stack fr → depth.val = fr.length →
      stack.val.length ≤ count → WalkInv count deg e state.val fr ρ N →
      ∃ res, scenario.compile.groups.walk_loop GI graph state stack depth = ok res ∧
        WalkPost count deg e state.val res := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro state stack depth fr ρ N hm hF hd hsl inv
  rw [scenario.compile.groups.walk_loop.eq_def]
  by_cases hd0 : depth > 0#usize
  · simp only [hd0, ite_true]
    have hfr : fr ≠ [] := by intro h; rw [h] at hd; simp at hd0; scalar_tac
    obtain ⟨pre, top, rfl⟩ : ∃ pre top, fr = pre ++ [top] :=
      ⟨fr.dropLast, fr.getLast hfr, (List.dropLast_append_getLast hfr).symm⟩
    simp at hd
    obtain ⟨i, hi, iv⟩ := success (UScalar.sub_spec (x := depth) (y := 1#usize) (by
      simp; omega))
    have iv' : i.val = pre.length := by simp at iv; omega
    simp only [hi, bind_ok, alloc.vec.Vec.index_slice_index]
    obtain ⟨tl, tv⟩ := frames_top hF
    obtain ⟨⟨cur, csr⟩, hcs, csv⟩ := success (alloc.vec.Vec.index_usize_spec stack i (by
      rw [iv']; exact tl))
    simp only [hcs, bind_ok]
    have hlt : i.val < stack.val.length := by rw [iv']; exact tl
    have hget : stack.val[pre.length]! = (cur, csr) := by
      rw [← iv', csv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have curv : cur.val = top.1 ∧ csr.val = top.2 := by
      rw [hget] at tv; rw [← tv]; exact ⟨rfl, rfl⟩
    have ft := inv.frames top (by simp)
    obtain ⟨d, hdg, dv⟩ := hG.degree cur (by rw [curv.1]; exact ft.1)
    show ∃ res, (Aeneas.Std.bind (GI.degree graph cur) _) = ok res ∧ _
    simp only [hdg, bind_ok]
    rw [curv.1] at dv
    have dmax : d.val ≤ Usize.max := usize_le d
    by_cases hc : csr < d
    · simp only [hc, ite_true]
      have hcv : csr.val < d.val := by simpa using hc
      have hc' : top.2 < deg top.1 := by rw [← curv.2, ← dv]; exact hcv
      obtain ⟨c1, hc1, c1v⟩ := success (UScalar.add_spec (x := csr) (y := 1#usize)
        (usize_succ csr d hcv))
      simp only [hc1, bind_ok, alloc.vec.Vec.index_mut_slice_index]
      obtain ⟨⟨y, back⟩, hy, yv, bv⟩ := success (alloc.vec.Vec.index_mut_usize_spec stack i (by
        rw [iv']; exact tl))
      simp only [hy, bind_ok]
      obtain ⟨nx, hnx, nxv⟩ := hG.edge cur csr (by rw [curv.1]; exact ft.1) (by
        rw [curv.1, curv.2]; exact hc')
      rw [curv.1, curv.2] at nxv
      show ∃ res, (Aeneas.Std.bind (GI.edge graph cur csr) _) = ok res ∧ _
      simp only [hnx, bind_ok]
      have xc : e top.1 top.2 < count := hG.closed _ ft.1 _ hc'
      have xl : nx.val < state.val.length := by rw [nxv, inv.len]; exact xc
      obtain ⟨v, hv, vv⟩ := success (Slice.index_usize_spec state nx xl)
      simp only [hv, bind_ok]
      have vstv : v.val = stv state.val (e top.1 top.2) := by
        rw [vv, ← nxv]; simp [stv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem xl]
      have hframes' := frames_set_top hF i iv' cur c1
      have c1val : c1.val = top.2 + 1 := by rw [c1v, ← curv.2]; simp
      rw [curv.1, c1val] at hframes'
      split
      · next h1 =>
        -- An edge back to the path: a cycle through `next`.
        refine ⟨_, rfl, ?_⟩
        simp only [WalkPost]
        have one : stv state.val (e top.1 top.2) = 1 := by rw [← vstv, h1]; rfl
        rw [nxv]
        exact ⟨xc, cycle_of_gray inv hc' one xc⟩
      · next h1 =>
        split
        · next h0 =>
          have zero : stv state.val (e top.1 top.2) = 0 := by rw [← vstv, h0]; rfl
          obtain ⟨s1, hs1, s1v⟩ := success (Slice.update_spec state nx 1#u8 xl)
          simp only [hs1, bind_ok]
          have inv' := inv_push hG.closed inv hc' zero
          have flen := frames_length inv'
          simp at flen
          have blen : (back (cur, c1)).val.length = stack.val.length := by rw [bv]; simp
          have room : depth.val = (back (cur, c1)).val.length →
              (back (cur, c1)).val.length < Usize.max := by
            intro h; have := usize_le depth; omega
          obtain ⟨s2, hs2, s2v⟩ := frames_set (by rw [bv]; exact hframes') depth (by simp; omega)
            (nx, 0#usize) room
          have s2len := set_length _ depth (nx, 0#usize) (by rw [blen, hd]; simpa using hF.1) room
            s2 hs2
          simp only [hs2, bind_ok]
          obtain ⟨d1, hd1, d1v⟩ := success (UScalar.add_spec (x := depth) (y := 1#usize) (by
            have := usize_le depth; rw [UScalar.max_USize_eq]; simp; omega))
          simp only [hd1, bind_ok]
          have s1val : s1.val = state.val.set (e top.1 top.2) 1#u8 := by
            rw [s1v, Slice.set_val_eq, nxv]
          rw [nxv] at s2v
          have m := measure_push count deg state.val pre top hc' _ xc (by rw [inv.len]; exact xc) zero
          obtain ⟨res, hres, post⟩ := ih (walkMeasure count deg s1.val
              (pre ++ [(top.1, top.2 + 1)] ++ [(e top.1 top.2, 0)])) (by rw [s1val, ← hm]; omega)
            s1 s2 d1 _ ρ N rfl (by simpa using s2v) (by simp at d1v; simp; omega)
            (by rw [blen] at s2len; omega) (by rw [s1val]; exact inv')
          refine ⟨res, hres, post_mono (fun u hu h => ?_) post⟩
          rw [s1val]
          by_cases eu : u = e top.1 top.2
          · rw [eu, stv_set_self _ _ _ (by rw [inv.len]; exact xc)]; decide
          · rw [stv_set_ne _ _ _ _ (by rw [inv.len]; exact xc) eu]; exact h
        · next h0 =>
          have two : stv state.val (e top.1 top.2) = 2 := by
            have := inv.vals _ xc
            have a : stv state.val (e top.1 top.2) ≠ 1 := by
              intro h; apply h1; apply UScalar.eq_of_val_eq; rw [vstv, h]; rfl
            have b : stv state.val (e top.1 top.2) ≠ 0 := by
              intro h; apply h0; apply UScalar.eq_of_val_eq; rw [vstv, h]; rfl
            omega
          have inv' := inv_skip inv hc' two
          have m := measure_skip count deg state.val pre top hc'
          obtain ⟨res, hres, post⟩ := ih (walkMeasure count deg state.val
              (pre ++ [(top.1, top.2 + 1)])) (by rw [← hm]; omega) state (back (cur, c1)) depth _ ρ N
            rfl (by rw [bv]; exact hframes') (by simp; omega) (by rw [bv]; simpa using hsl) inv'
          exact ⟨res, hres, post⟩
    · simp only [hc, ite_false]
      have hcv : ¬ csr.val < d.val := by simpa using hc
      have hc' : deg top.1 ≤ top.2 := by rw [← curv.2, ← dv]; omega
      have tl' : cur.val < state.val.length := by rw [curv.1, inv.len]; exact ft.1
      obtain ⟨s1, hs1, s1v⟩ := success (Slice.update_spec state cur 2#u8 tl')
      simp only [hs1, bind_ok]
      have s1val : s1.val = state.val.set top.1 2#u8 := by rw [s1v, Slice.set_val_eq, curv.1]
      have inv' := inv_pop hG.closed inv hc'
      have m := measure_pop count deg state.val pre top hc' (by rw [inv.len]; exact ft.1) ft.2.1 ft.1
      obtain ⟨res, hres, post⟩ := ih (walkMeasure count deg s1.val pre) (by rw [s1val, ← hm]; omega)
        s1 stack i pre _ _ rfl (frames_pop hF) iv' hsl (by rw [s1val]; exact inv')
      refine ⟨res, hres, post_mono (fun u hu h => ?_) post⟩
      rw [s1val]
      by_cases eu : u = top.1
      · rw [eu, stv_set_self _ _ _ (by rw [inv.len]; exact ft.1)]; decide
      · rw [stv_set_ne _ _ _ _ (by rw [inv.len]; exact ft.1) eu]; exact h
  · simp only [hd0, ite_false]
    have : fr = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [← hd]; simp at hd0; scalar_tac
    subst this
    refine ⟨_, rfl, ?_⟩
    simp only [WalkPost]
    exact ⟨⟨ρ, N, inv⟩, fun u _ h => h, hsl⟩

theorem inv_start {count : Nat} {deg : Nat → Nat} {e : Nat → Nat → Nat} {st : List U8}
    {ρ : Nat → Nat} {N : Nat} (inv : WalkInv count deg e st [] ρ N) (x : Nat) (xc : x < count)
    (h0 : stv st x = 0) :
    WalkInv count deg e (st.set x 1#u8) [(x, 0)] ρ N := by
  have xl : x < st.length := by rw [inv.len]; exact xc
  have s1 : stv (st.set x 1#u8) x = 1 := by rw [stv_set_self st x _ xl]; rfl
  have same : ∀ u, u ≠ x → stv (st.set x 1#u8) u = stv st u := fun u h => stv_set_ne st x _ u xl h
  have ne2 : ∀ u, stv st u = 2 → u ≠ x := by intro u h e'; subst e'; omega
  refine ⟨by simp [inv.len], ?_, ?_, by simp, ?_, List.isChain_singleton _, by simp, ?_, ?_, ?_⟩
  · intro u hu
    by_cases e' : u = x
    · rw [e', s1]; omega
    · rw [same u e']; exact inv.vals u hu
  · intro p hp; simp at hp; subst hp; exact ⟨xc, s1, by simp⟩
  · intro u hu h1
    by_cases e' : u = x
    · simp [e']
    · rw [same u e'] at h1; have := inv.gray u hu h1; simp at this
  · intro p hp c hc; simp at hp; subst hp; simp at hc
  · intro u hu h2 c hc
    have hu2 : stv st u = 2 := by
      by_cases e' : u = x
      · rw [e', s1] at h2; omega
      · rwa [same u e'] at h2
    have := inv.closure u hu hu2 c hc
    rw [same _ (ne2 _ this)]; exact this
  · intro u hu h2
    have hu2 : stv st u = 2 := by
      by_cases e' : u = x
      · rw [e', s1] at h2; omega
      · rwa [same u e'] at h2
    exact inv.rank u hu hu2

theorem walk_spec {T : Type} (GI : scenario.compile.groups.Graph T) (graph : T)
    (count : Nat) (deg : Nat → Nat) (e : Nat → Nat → Nat) (hG : GraphOk GI graph count deg e)
    (hcount : count ≤ Usize.max) (state : Slice U8) (stack : alloc.vec.Vec (Usize × Usize))
    (start : Usize) (ρ : Nat → Nat) (N : Nat) (inv : WalkInv count deg e state.val [] ρ N)
    (hs : start.val < count) (h0 : stv state.val start.val = 0) (hsl : stack.val.length ≤ count) :
    ∃ res, scenario.compile.groups.walk GI graph state stack start = ok res ∧
      WalkPost count deg e (state.val.set start.val 1#u8) res := by
  unfold scenario.compile.groups.walk
  have sl : start.val < state.val.length := by rw [inv.len]; exact hs
  obtain ⟨s1, hs1, s1v⟩ := success (Slice.update_spec state start 1#u8 sl)
  simp only [hs1, bind_ok]
  have s1val : s1.val = state.val.set start.val 1#u8 := by rw [s1v, Slice.set_val_eq]
  have room : (0#usize).val = stack.val.length → stack.val.length < Usize.max := by
    intro h; have : stack.val.length = 0 := by simpa using h.symm
    omega
  obtain ⟨k, hk, kv⟩ := frames_set (stack := stack) (fr := []) ⟨by simp, by simp⟩ 0#usize (by simp)
    (start, 0#usize) room
  have klen := set_length stack 0#usize (start, 0#usize) (by simp) room k hk
  simp only [hk, bind_ok]
  have inv' := inv_start inv start.val hs h0
  obtain ⟨res, hres, post⟩ := walk_loop_spec GI graph count deg e hG hcount _ s1 k 1#usize
    [(start.val, 0)] ρ N rfl (by simpa using kv) (by simp) (by simp at klen; omega)
    (by rw [s1val]; exact inv')
  rw [s1val] at post
  exact ⟨res, hres, post⟩

/-- The outer walk over the groups in order. -/
theorem acyclic_loop_spec {T : Type} (GI : scenario.compile.groups.Graph T) (graph : T)
    (count : Nat) (deg : Nat → Nat) (e : Nat → Nat → Nat) (hG : GraphOk GI graph count deg e)
    (cnt : Usize) (hcnt : cnt.val = count)
    (start : Usize) (state : alloc.vec.Vec U8) (stack : alloc.vec.Vec (Usize × Usize))
    (ρ : Nat → Nat) (N : Nat) (hle : start.val ≤ count) (inv : WalkInv count deg e state.val [] ρ N)
    (hvis : ∀ u < start.val, stv state.val u ≠ 0) (hsl : stack.val.length ≤ count) :
    ∃ r, scenario.compile.groups.acyclic_loop GI graph cnt state stack start = ok r ∧
      (r = .Ok () → Acyclic count (edgesOf deg e)) ∧
      (∀ v, r = .Err v → v.val < count ∧ Path (edgesOf deg e) v.val v.val) := by
  have hcount : count ≤ Usize.max := by rw [← hcnt]; exact usize_le cnt
  rw [scenario.compile.groups.acyclic_loop.eq_def]
  by_cases hl : start < cnt
  · simp only [hl, ite_true]
    have hl' : start.val < count := by rw [← hcnt]; simpa using hl
    have sl : start.val < state.val.length := by rw [inv.len]; exact hl'
    obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec state start sl)
    simp only [alloc.vec.Vec.index_slice_index, hx, bind_ok]
    obtain ⟨i2, hi2, i2v⟩ := success (UScalar.add_spec (x := start) (y := 1#usize) (by
      rw [UScalar.max_USize_eq]; simp; omega))
    have i2v' : i2.val = start.val + 1 := by simp at i2v; omega
    have xs : x.val = stv state.val start.val := by
      rw [xv]; simp [stv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem sl]
    by_cases h0 : x = 0#u8
    · simp only [h0, ite_true]
      have z : stv state.val start.val = 0 := by rw [← xs, h0]; rfl
      obtain ⟨res, hres, post⟩ := walk_spec GI graph count deg e hG hcount
        (alloc.vec.Vec.deref_mut state).1 stack start ρ N inv hl' z hsl
      rcases res with ⟨r, s1, stack1⟩
      simp only [lift, bind_ok]
      show ∃ r', (Aeneas.Std.bind (scenario.compile.groups.walk GI graph
        (alloc.vec.Vec.deref_mut state).1 stack start) _) = ok r' ∧ _
      rw [hres]
      simp only [bind_ok]
      cases r with
      | Ok u =>
        obtain ⟨⟨ρ', N', inv'⟩, mono, slen⟩ := post
        show ∃ r', (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Ok u : core.result.Result Unit Usize)) _) = ok r' ∧ _
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hi2]
        have sl1 : (alloc.vec.Vec.deref_mut state).1.val = state.val := rfl
        rw [sl1] at mono
        exact acyclic_loop_spec GI graph count deg e hG cnt hcnt i2 { slice := s1 } stack1 ρ' N'
          (by omega) inv' (fun u hu => by
            by_cases eu : u = start.val
            · rw [eu]; apply mono _ hl'
              rw [stv_set_self _ _ _ sl]; decide
            · apply mono u (by omega)
              rw [stv_set_ne _ _ _ _ sl eu]; exact hvis u (by omega)) slen
      | Err v =>
        show ∃ r', (Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Err v : core.result.Result Unit Usize)) _) = ok r' ∧ _
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, bind_ok]
        refine ⟨.Err v, by simp [core.convert.FromSame.from], by simp, fun w hw => ?_⟩
        simp at hw; subst hw; exact post
    · simp only [h0, ite_false, hi2, bind_ok]
      exact acyclic_loop_spec GI graph count deg e hG cnt hcnt i2 state stack ρ N
        (by omega) inv (fun u hu => by
          by_cases eu : u = start.val
          · rw [eu, ← xs]; intro h; apply h0; exact UScalar.eq_of_val_eq (by simpa using h)
          · exact hvis u (by omega)) hsl
  · simp only [hl, ite_false]
    refine ⟨_, rfl, fun _ => ?_, fun v hv => by simp at hv⟩
    have all2 : ∀ u < count, stv state.val u = 2 := by
      intro u hu
      have := inv.vals u hu
      have a : stv state.val u ≠ 0 := hvis u (by
        have : ¬ start.val < count := by rw [← hcnt]; simpa using hl
        omega)
      have b : stv state.val u ≠ 1 := fun h => by simpa using inv.gray u hu h
      omega
    refine ⟨ρ, fun u hu v hv => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_edgesOf.mp hv
    exact (inv.rank u hu (all2 u hu)).2 c hc
termination_by count - start.val
decreasing_by all_goals (simp at i2v; omega)

theorem stv_replicate (n u : Nat) (hu : u < n) : stv (List.replicate n 0#u8) u = 0 := by
  simp [stv, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, hu]

/-- **The cycle check.** For a graph boundary that answers by `deg` and `e`, `acyclic` accepts
exactly the graphs with a depth that decreases along every edge, and otherwise returns a group on
a cycle. -/
theorem acyclic_spec {T : Type} (GI : scenario.compile.groups.Graph T) (graph : T)
    (count : Nat) (deg : Nat → Nat) (e : Nat → Nat → Nat) (hG : GraphOk GI graph count deg e) :
    ∃ r, scenario.compile.groups.acyclic GI graph = ok r ∧
      (r = .Ok () ↔ Acyclic count (edgesOf deg e)) ∧
      (∀ v, r = .Err v → v.val < count ∧ Path (edgesOf deg e) v.val v.val) := by
  unfold scenario.compile.groups.acyclic
  obtain ⟨c, hc, cv⟩ := hG.size
  simp only [hc, bind_ok]
  obtain ⟨st, hst, stv1, stl⟩ := success (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 c
    (by rfl))
  simp only [hst, bind_ok]
  have inv0 : WalkInv count deg e st.val [] (fun _ => 0) 0 := by
    refine ⟨by rw [stv1]; simp [cv], fun u hu => ?_, by simp, by simp, fun u hu h => ?_,
      List.isChain_nil, by simp, by simp, fun u hu h => ?_, fun u hu h => ?_⟩
    all_goals rw [stv1, stv_replicate _ _ (by omega)] at *
    all_goals first | omega | (simp at h)
  obtain ⟨r, hr, hok, herr⟩ := acyclic_loop_spec GI graph count deg e hG c cv 0#usize st
    (alloc.vec.Vec.new (Usize × Usize)) (fun _ => 0) 0 (by simp) inv0 (by simp) (by simp)
  refine ⟨r, hr, ⟨hok, fun hA => ?_⟩, herr⟩
  cases r with
  | Ok _ => rfl
  | Err v =>
    obtain ⟨vc, p⟩ := herr v rfl
    exact absurd p (acyclic_no_path (fun u hu w hw => by
      obtain ⟨k, hk, rfl⟩ := mem_edgesOf.mp hw; exact hG.closed u hu k hk) hA v.val vc)

end CollectiveProof
