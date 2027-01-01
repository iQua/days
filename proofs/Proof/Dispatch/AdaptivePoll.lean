import Proof.Adaptive.Choice

/-! # The reads of a successful adaptive decision

Only the two samples and the current memory port are read. The selection
lemma consequently needs the load equation only at those ports. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result Protocols RustTime AdaptiveProof

def draws (a : Arrival) :=
  AdaptiveSpec.samples a.x.image.seed.val a.node.state_slot.val a.st.decisions.val a.hops.length

structure Sampled (a : Arrival) (i j : U32) : Prop where
  many : 1 < a.hops.length
  room : a.st.decisions.val + 1 < SeededSpec.word
  first : a.hops[(draws a).1]! = i.val
  second : a.hops[(draws a).2]! = j.val
  left : i.val ∈ a.hops
  right : j.val ∈ a.hops

variable {a : Arrival} {i j p : U32} {next : adaptive.AdaptiveState}

theorem sampled (shape : Shape a.plan.fabric) (probe : a.probe = ok (some (.Compare i j))) :
    Sampled a i j := by
  obtain ⟨h, hops, order, _⟩ := next_hops_refines a.plan.fabric a.node.state_slot a.ends.last shape
  have order' : a.hops = expand h := order.symm
  simp only [Arrival.probe, adaptive.route, hops, bind_ok, full_iff] at probe
  split at probe
  · simp at probe
  split at probe
  · simp at probe
  split at probe
  · simp at probe
  rename_i room
  have many : 2 ≤ h.count.val := by
    by_contra small
    rw [samples_none _ _ _ _ (by omega), bind_ok] at probe
    simp at probe
  obtain ⟨u, v, draw, pos⟩ := samples_refines a.x.image.seed a.node.state_slot a.st.decisions h.count many
  have valid := AdaptiveSpec.samples_valid a.x.image.seed.val a.node.state_slot.val a.st.decisions.val h.count.val many
  rw [← pos] at valid
  obtain ⟨hu, hv, _⟩ := valid
  obtain ⟨q, add, vq⟩ := success (U32.add_spec (x := h.first) (y := u) (by scalar_tac))
  obtain ⟨w, add', vw⟩ := success (U32.add_spec (x := h.first) (y := v) (by scalar_tac))
  simp only [draw, bind_ok, uncurry_apply_pair, add, add', ok.injEq, Option.some.injEq,
    adaptive.Route.Compare.injEq] at probe
  obtain ⟨rfl, rfl⟩ := probe
  have drawn : draws a = (u.val, v.val) := by unfold draws; rw [order', length_expand]; exact pos.symm
  have look (k : Nat) (lt : k < h.count.val) : a.hops[k]! = h.first.val + k := by
    rw [order', getElem!_pos _ _ (by rw [length_expand]; exact lt)]
    simp [expand]
  refine ⟨by rw [order', length_expand]; exact many, Nat.lt_of_not_ge room, ?_, ?_, ?_, ?_⟩
  · rw [drawn]; exact (look _ hu).trans vq.symm
  · rw [drawn]; exact (look _ hv).trans vw.symm
  · rw [order']; exact List.mem_map.mpr ⟨_, List.mem_range.mpr hu, vq.symm⟩
  · rw [order']; exact List.mem_map.mpr ⟨_, List.mem_range.mpr hv, vw.symm⟩

/-- The successful comparison, before touching the rank or modifying any queue. -/
structure Poll (a : Arrival) (i j p : U32) (next : adaptive.AdaptiveState) : Prop extends Sampled a i j where
  valid : ∀ ports, (a.sw ports).valid (model a.plan.fabric)
  probe : a.probe = ok (some (.Compare i j))
  reads : ∃ x y z, a.measure i = ok (.Ok x) ∧ a.measure j = ok (.Ok y) ∧
    ((a.st.memory = none ∧ z = 0#u64) ∨ ∃ m, a.st.memory = some m ∧ a.measure m = ok (.Ok z)) ∧
    adaptive.choose a.st i j x y z = ok (some (p, next))

def Asked (a : Arrival) (i j m : U32) : Prop := m = i ∨ m = j ∨ a.st.memory = some m

theorem Poll.candidate (h : Poll a i j p next) {m : U32} (seen : Asked a i j m) :
    m.val ∈ a.hops := by
  rcases seen with rfl | rfl | mem
  · exact h.left
  · exact h.right
  unfold Arrival.hops candidates
  rw [AdaptiveSpec.nextHops_choice _ _ _ h.many]
  apply h.valid (fun _ => AdaptiveSpec.emptyPort) m.val
  change a.st.memory.map (·.val) = some m.val
  rw [mem]; rfl

theorem Poll.read (h : Poll a i j p next) {m : U32} (seen : Asked a i j m) :
    ∃ n, a.measure m = ok (.Ok n) := by
  obtain ⟨_, _, _, left, right, prior, _⟩ := h.reads
  rcases seen with rfl | rfl | mem
  · exact ⟨_, left⟩
  · exact ⟨_, right⟩
  rcases prior with ⟨none', _⟩ | ⟨m', stored, read⟩
  · cases none'.symm.trans mem
  · cases mem.symm.trans stored; exact ⟨_, read⟩

def Measures (a : Arrival) (i j : U32) (load : Nat → Nat) : Prop :=
  ∀ m : U32, Asked a i j m → ∀ n, a.measure m = ok (.Ok n) → load m.val = n.val

theorem Poll.compare (h : Poll a i j p next) {load} (reads : Measures a i j load) :
    p.val = AdaptiveSpec.choose load i.val j.val (a.st.memory.map (·.val)) ∧
    next.memory = some p ∧ next.decisions.val = a.st.decisions.val + 1 := by
  obtain ⟨x, y, z, left, right, prior, pick⟩ := h.reads
  have remembered : ∀ m ∈ a.st.memory, load m.val = z.val := by
    intro m stored
    have eq : a.st.memory = some m := stored
    rcases prior with ⟨empty, _⟩ | ⟨m', has, found⟩
    · cases empty.symm.trans eq
    · cases eq.symm.trans has; exact reads _ (.inr (.inr eq)) _ found
  obtain ⟨_, _, got, rest⟩ := choose_refines a.st i j x y z load
    (reads i (.inl rfl) x left) (reads j (.inr (.inl rfl)) y right) remembered h.room
  have eq := pick.symm.trans got
  rw [ok.injEq] at eq
  cases eq
  exact rest

/-- Repeated reads of one port see the same pre-state. Membership does
    not depend on the representation of the queue or its counters. -/
theorem Poll.picked (h : Poll a i j p next) :
    p.val ∈ a.hops ∧ next.memory = some p ∧ next.decisions.val = a.st.decisions.val + 1 := by
  let load := fun k : Nat => match (a.measure (⟨BitVec.ofNat _ k⟩ : U32)).match with
    | .ok (.Ok n) => n.val
    | _ => 0
  have reads : Measures a i j load := by
    intro m _ n read
    have original : (⟨BitVec.ofNat _ m.val⟩ : U32) = m := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
    simp only [load, original, read, Result.match.ok]
  obtain ⟨pick, rest⟩ := h.compare reads
  refine ⟨?_, rest⟩
  rw [pick]
  rcases AdaptiveSpec.choose_mem load i.val j.val (a.st.memory.map (·.val)) with eq | eq | eq
  · rw [eq]; exact h.left
  · rw [eq]; exact h.right
  · obtain ⟨m, mem, same⟩ := Option.map_eq_some_iff.mp eq
    rw [← same]; exact h.candidate (.inr (.inr mem))

theorem Poll.select (h : Poll a i j p next) {ports} (reads : Measures a i j (a.sw ports).load) :
    (a.sw ports).select a.x.image.seed.val a.hops = some (p.val, asSwitch a.node.state_slot ports next) := by
  obtain ⟨pick, saved, count⟩ := h.compare reads
  have many := h.many
  have select (xs : List Nat) (wide : 2 ≤ xs.length) :
      (a.sw ports).select a.x.image.seed.val xs =
        if a.st.decisions.val + 1 ≥ SeededSpec.word then none else
          let (i, j) := AdaptiveSpec.samples a.x.image.seed.val a.node.state_slot.val a.st.decisions.val xs.length
          let out := AdaptiveSpec.choose (a.sw ports).load xs[i]! xs[j]! (a.st.memory.map (·.val))
          some (out, {a.sw ports with memory := some out, decisions := a.st.decisions.val + 1}) := by
    match xs with
    | [] | [_] => simp at wide
    | _ :: _ :: _ => rfl
  rw [select _ many, ite_eq_right (Nat.not_le.mpr h.room)]
  let selected := AdaptiveSpec.choose (a.sw ports).load a.hops[(draws a).1]! a.hops[(draws a).2]!
    (a.st.memory.map (·.val))
  have choose : selected = p.val := by unfold selected; rw [h.first, h.second, ← pick]
  change some (selected, {a.sw ports with memory := some selected, decisions := a.st.decisions.val + 1}) = _
  rw [choose]
  simp only [Arrival.sw, asSwitch, saved, count, Option.map_some]

end DispatchProof.AdaptiveArm
