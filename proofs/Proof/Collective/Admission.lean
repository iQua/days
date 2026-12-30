import Proof.Collective.Lowering
import Proof.Collective.AdmissionSpec
import Proof.Collective.Descriptor

/-! Collective admission: every declaration that `endpoints`, `key`, `shape` and `participants`
accept is admissible by the documented rules, its key denotes the declared collective, and the
key is `Admitted` for the lowering theorems. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec AdmissionSpec

abbrev Refusal := scenario.compile.admission.Rejection

/-- A list of `u64` words as naturals. -/
def ulist (l : List U64) : List Nat := l.map (·.val)

/-- A declared list as naturals, `none` when omitted. -/
def listOf (o : Option (Slice U64)) : Option (List Nat) := o.map fun s => ulist s.val

theorem is_ring_eq (a : days_executor.image.CollectiveAlgorithm) :
    scenario.compile.admission.is_ring a = ok (algOf a).ring := by
  cases a <;> rfl

@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem ulist_eq_nil (l : List U64) : ulist l = [] ↔ l = [] := by simp [ulist]

theorem ulist_length (l : List U64) : (ulist l).length = l.length := by simp [ulist]

/-- A bound computation that succeeds ran its first step successfully. -/
theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {r : β} (h : (m >>= f) = ok r) :
    ∃ x, m = ok x ∧ f x = ok r := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis => simp at h
  | div => simp at h

/-! ## Endpoints -/

theorem count_inv (a : days_executor.image.CollectiveAlgorithm) (fc : U64)
    (h : scenario.compile.admission.count a fc = ok (.Ok ())) :
    1 ≤ fc.val ∧ (algOf a = .allReduce → 2 ≤ fc.val) ∧ (algOf a = .sendRecv → fc.val = 2) := by
  unfold scenario.compile.admission.count at h
  cases a <;> simp at h <;> split at h <;> simp_all [algOf] <;> scalar_tac

theorem listed_inv (o : Option (Slice U64)) (v : Slice U64)
    (h : scenario.compile.admission.listed o = ok (.Ok v)) :
    listOf o ≠ some [] ∧ v.val = (o.map (·.val)).getD [] := by
  unfold scenario.compile.admission.listed at h
  cases o with
  | none =>
    simp [lift] at h
    subst h
    simp [listOf, Array.to_slice, Std.Array.empty]
  | some s =>
    simp [core.slice.Slice.is_empty] at h
    split at h
    · simp at h
    · next hne => simp at h; subst h; simp_all [listOf, ulist, Slice.length]


theorem usize_of_small (fc : U64) (h : fc.val ≤ 2 ^ 31) :
    (UScalar.cast .Usize fc).val = fc.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  cases System.Platform.numBits_eq <;> simp_all [UScalar.max, Usize.numBits] <;> omega

/-- What `lists` checks, on the lists as written (empty when omitted). -/
theorem lists_inv (a : days_executor.image.CollectiveAlgorithm) (fc : U64) (src snk : Slice U64)
    (hc : Bool) (hsmall : fc.val ≤ 2 ^ 31)
    (h : scenario.compile.admission.lists a fc (src, snk) hc = ok (.Ok ())) :
    ((algOf a).ring = false → snk.val = [] ∧ (algOf a = .sendRecv → src.val.length = 2) ∧
      (src.val ≠ [] → src.val.length = fc.val)) ∧
    ((algOf a).ring = true → hc = true → src.val.length = fc.val ∧ snk.val = []) ∧
    ((algOf a).ring = true → hc = false → (src.val = [] ↔ snk.val = []) ∧
      (src.val ≠ [] → src.val.length = fc.val ∧ snk.val.length = fc.val)) := by
  have cast := usize_of_small fc hsmall
  unfold scenario.compile.admission.lists at h
  simp only [lift, bind_tc_ok, is_ring_eq, core.slice.Slice.is_empty] at h
  have lenv : ∀ (s : Slice U64) (n : Usize), (Slice.len s != n) = false → s.val.length = n.val := by
    intro s n e; simp at e; rw [← e]; simp [Slice.len]
  cases a <;> simp only [algOf, Algorithm.ring, Algorithm.phases, List.isEmpty_cons,
    List.isEmpty_nil, Bool.not_false, Bool.not_true] at h ⊢
  all_goals (cases hc <;> simp_all [Slice.len] <;> split_ifs at h <;> simp_all)


theorem index_fail {α : Type} (s : Slice α) (i : Usize) (h : ¬ i.val < s.val.length) :
    Slice.index_usize s i = fail .arrayOutOfBounds := by
  grind [Slice.index_usize]

theorem ring_order_loop_inv (src snk : Slice U64) (h0 : 0 < src.val.length) :
    ∀ (rank : Usize), scenario.compile.admission.ring_order_loop src snk rank = ok (.Ok ()) →
      ∀ r, rank.val ≤ r → r < src.val.length → ∃ (hr : r < snk.val.length),
        snk.val[r] = src.val[(r + 1) % src.val.length]'(Nat.mod_lt _ h0) := by
  intro rank h r hle hlt
  rw [scenario.compile.admission.ring_order_loop.eq_def] at h
  by_cases hl : rank < Slice.len src
  · simp only [hl, ite_true] at h
    have hl' : rank.val < src.val.length := by simpa [Slice.len] using hl
    by_cases hs : rank.val < snk.val.length
    · obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec snk rank hs)
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := rank) (y := 1#usize) (by
        have := src.property; scalar_tac))
      simp at i2v
      obtain ⟨m, hm, mv⟩ := success (Usize.rem_spec (y := Slice.len src) i2 (by
        simp [Slice.len]; exact List.ne_nil_of_length_pos h0))
      have mv' : m.val = (rank.val + 1) % src.val.length := by rw [mv, i2v]; simp [Slice.len]
      have mlt : m.val < src.val.length := by rw [mv']; exact Nat.mod_lt _ h0
      obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec src m mlt)
      simp only [hx, hi2, hm, hy, bind_ok, bind_tc_ok] at h
      split at h
      · simp at h
      · next ne =>
        simp at ne
        by_cases e : r = rank.val
        · subst e
          refine ⟨hs, ?_⟩
          have e1 : x = y := UScalar.eq_of_val_eq (by simpa using ne)
          rw [← xv, e1, yv]; simp only [mv']
        · exact ring_order_loop_inv src snk h0 i2 h r (by rw [i2v]; omega) hlt
    · rw [index_fail snk rank hs] at h; simp at h
  · have : ¬ rank.val < src.val.length := by simpa [Slice.len] using hl
    omega
termination_by rank => src.val.length - rank.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem ringNext_getElem (l : List Nat) (i : Nat) (h0 : 0 < l.length) (h : i < l.length) :
    (ringNext l)[i]'(by simp [ringNext]; omega) = l[(i + 1) % l.length]'(Nat.mod_lt _ h0) := by
  simp only [ringNext]
  by_cases hi : i + 1 < l.length
  · rw [List.getElem_append_left (by simp; omega)]
    simp [Nat.mod_eq_of_lt hi]
  · have : i + 1 = l.length := by omega
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_take, List.length_drop, this, Nat.mod_self]
    congr 1; omega

theorem ringNext_of (s k : List U64) (h0 : 0 < s.length) (hlen : k.length = s.length)
    (h : ∀ r (hr : r < s.length), ∃ (hk : r < k.length),
      k[r] = s[(r + 1) % s.length]'(Nat.mod_lt _ h0)) :
    ulist k = ringNext (ulist s) := by
  apply List.ext_getElem
  · simp [ulist, ringNext, hlen]; omega
  · intro i h1 h2
    have hi : i < s.length := by simp [ulist] at h1; omega
    rw [ringNext_getElem (ulist s) i (by simp [ulist]; omega) (by simp [ulist]; omega)]
    obtain ⟨hk, e⟩ := h i hi
    simp [ulist, e]

/-- What `endpoints` establishes about a declaration's rank count and lists. -/
structure EndpointFacts (a : days_executor.image.CollectiveAlgorithm) (fc : U64)
    (src snk : Option (List Nat)) (hc : Bool) : Prop where
  count : 1 ≤ fc.val ∧ (algOf a = .allReduce → 2 ≤ fc.val) ∧ (algOf a = .sendRecv → fc.val = 2)
  nonempty : src ≠ some [] ∧ snk ≠ some []
  other : (algOf a).ring = false → snk = none ∧ (algOf a = .sendRecv → (src.getD []).length = 2) ∧
    ∀ s, src = some s → s.length = fc.val
  channels : (algOf a).ring = true → hc = true → (src.getD []).length = fc.val ∧ snk = none
  rings : (algOf a).ring = true → hc = false → (src = none ↔ snk = none) ∧
    ∀ s, src = some s → s.length = fc.val ∧ snk = some (ringNext s)

theorem getD_nil_iff (o : Option (List Nat)) (h : o ≠ some []) : o.getD [] = [] ↔ o = none := by
  cases o <;> simp_all

/-- An error propagated by `?` is never a success. -/
theorem residual_ne {T E : Type} (e : E) (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) ≠ ok (.Ok v) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

/-- Unfolds a `?` step whose operand is `Ok`, or closes the goal when it is `Err`. -/
macro "peel " h:ident : tactic => `(tactic| (
  (try dsimp only at $h:ident)
  first
  | (simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at $h:ident; done)
  | (try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at $h:ident)
    (try simp only [bind_ok] at $h:ident)))

theorem endpoints_inv (a : days_executor.image.CollectiveAlgorithm) (fc : U64)
    (sources sinks : Option (Slice U64)) (hc : Bool) (hsmall : fc.val ≤ 2 ^ 31)
    (h : scenario.compile.admission.endpoints a fc sources sinks hc = ok (.Ok ())) :
    EndpointFacts a fc (listOf sources) (listOf sinks) hc := by
  unfold scenario.compile.admission.endpoints at h
  obtain ⟨r, hcount, h⟩ := bind_eq_ok h
  rcases r with u | e <;> peel h
  have hc1 := count_inv a fc hcount
  obtain ⟨r1, hsrc, h⟩ := bind_eq_ok h
  rcases r1 with sv | e <;> peel h
  obtain ⟨ns, svv⟩ := listed_inv sources sv hsrc
  obtain ⟨r2, hsnk, h⟩ := bind_eq_ok h
  rcases r2 with kv | e <;> peel h
  obtain ⟨nk, kvv⟩ := listed_inv sinks kv hsnk
  obtain ⟨r3, hl, h⟩ := bind_eq_ok h
  rcases r3 with u3 | e <;> peel h
  obtain ⟨lo, lc, lr⟩ := lists_inv a fc sv kv hc hsmall hl
  simp only [is_ring_eq, core.slice.Slice.is_empty, bind_tc_ok, bind_ok] at h
  -- The lists as naturals.
  have es : listOf sources = (if sv.val = [] then none else some (ulist sv.val)) := by
    cases sources <;> simp_all [listOf, ulist]
  have ek : listOf sinks = (if kv.val = [] then none else some (ulist kv.val)) := by
    cases sinks <;> simp_all [listOf, ulist]
  refine ⟨hc1, ⟨ns, nk⟩, ?_, ?_, ?_⟩
  · intro hr
    obtain ⟨k0, s2, sn⟩ := lo hr
    refine ⟨by rw [ek]; simp [k0], fun hs => ?_, fun s hs => ?_⟩
    · rw [es]; have := s2 hs; split <;> simp_all [ulist]
    · rw [es] at hs; split at hs
      · simp at hs
      · next hne => simp at hs; subst hs; simp [ulist]; exact sn hne
  · intro hr hct
    obtain ⟨l1, k0⟩ := lc hr hct
    refine ⟨?_, by rw [ek]; simp [k0]⟩
    rw [es]; split
    · next e => simp; rw [e] at l1; simp at l1; omega
    · simp [ulist, l1]
  · intro hr hcf
    obtain ⟨iff, lens⟩ := lr hr hcf
    refine ⟨by rw [es, ek]; split <;> split <;> simp_all, fun s hs => ?_⟩
    rw [es] at hs
    split at hs
    · simp at hs
    · next hne =>
      simp at hs; subst hs
      obtain ⟨l1, l2⟩ := lens hne
      refine ⟨by simp [ulist, l1], ?_⟩
      rw [ek]
      have kne : ¬ kv.val = [] := fun e => hne (iff.mpr e)
      simp only [kne, ite_false, Option.some.injEq]
      simp only [hr, hcf, ite_true, Bool.false_eq_true, ite_false] at h
      have hne' : ¬ (sv.length = 0) := by simpa [Slice.length] using hne
      simp only [hne', decide_false, Bool.false_eq_true, ite_false] at h
      obtain ⟨r4, hro, h⟩ := bind_eq_ok h
      rcases r4 with u4 | e <;> peel h
      have h0 : 0 < sv.val.length := List.length_pos_of_ne_nil hne
      exact ringNext_of sv.val kv.val h0 (by omega) (fun r hr =>
        ring_order_loop_inv sv kv h0 0#usize hro r (by simp) hr)

/-! ## The library boundary -/

/-- A seeded table's parameters, as the Seeded row's specification reads them. -/
def paramsOf (p : days_executor.seeded_matrix.SeededAllToAll) : SeededSpec.Params where
  seed := p.seed.val
  matrix := p.matrix.val
  group := p.group.val
  transpose := p.transpose
  experts := p.experts.val
  topk := p.topk.val
  tokens := p.tokens.val
  bytesPerCopy := p.bytes_per_copy.val
  skew := match p.skew with
    | .Uniform => .uniform
    | .Zipf1 => .zipf1

/-- The contracts of admission's library calls, over the configured hosts `H` (ascending and
distinct): sorting permutes, the seeded wrapper accepts only what the Seeded row's admission
accepts, and the host queries answer for `H`. Each holds whenever the call returns. -/
structure ToolsOk {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) : Prop where
  sorted : ∀ s v, TI.sorted tools s = ok v → (ulist v.val).Perm (ulist s.val)
  seeded : ∀ sd n t, TI.seeded tools sd n t = ok (.Ok ()) →
    SeededSpec.admission (paramsOf sd) n.val t.val = none
  host_count : ∀ c, TI.host_count tools = ok c → c.val = H.length
  hosts : ∀ v, TI.hosts tools = ok v → ulist v.val = H
  is_host : ∀ h b, TI.is_host tools h = ok b → (b = true ↔ h.val ∈ H)
  distinct : ∀ s b, TI.distinct tools s = ok b → (b = true ↔ (ulist s.val).Nodup)
  nodup : H.Nodup

/-! ## Participants -/

theorem ascending_loop_inv (hosts : Slice U64) :
    ∀ (index : Usize), 1 ≤ index.val →
      scenario.compile.admission.ascending_loop hosts index = ok true →
      ∀ i (hi : i < hosts.val.length), index.val ≤ i →
        (hosts.val[i - 1]'(by omega)).val < (hosts.val[i]'hi).val := by
  intro index h1 h i hi hle
  rw [scenario.compile.admission.ascending_loop.eq_def] at h
  by_cases hl : index < Slice.len hosts
  · simp only [hl, ite_true] at h
    have hl' : index.val < hosts.val.length := by simpa [Slice.len] using hl
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.sub_spec (x := index) (y := 1#usize) (by simp; omega))
    obtain ⟨a, ha, av⟩ := success (Slice.index_usize_spec hosts i1 (by scalar_tac))
    obtain ⟨b, hb, bv⟩ := success (Slice.index_usize_spec hosts index hl')
    obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := hosts.property; scalar_tac))
    simp only [hi1, ha, hb, bind_ok] at h
    split at h
    · simp at h
    · next nge =>
      simp only [hi2, bind_ok] at h
      by_cases e : i = index.val
      · subst e
        have : ¬ b.val ≤ a.val := by simpa using nge
        have e1 : (hosts.val[index.val - 1]'(by omega)) = a := by
          rw [av]; congr 1; simp at i1v; omega
        rw [e1, ← bv]; omega
      · exact ascending_loop_inv hosts i2 (by simp at i2v; omega) h i hi (by simp at i2v; omega)
  · have : ¬ index.val < hosts.val.length := by simpa [Slice.len] using hl
    omega
termination_by index => hosts.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem ascending_nodup (hosts : Slice U64)
    (h : scenario.compile.admission.ascending hosts = ok true) : (ulist hosts.val).Nodup := by
  have step := ascending_loop_inv hosts 1#usize (by simp) h
  have lt : ∀ i j (hj : j < hosts.val.length) (hij : i < j),
      (hosts.val[i]'(by omega)).val < (hosts.val[j]'hj).val := by
    intro i j hj hij
    induction j with
    | zero => omega
    | succ j ih =>
      have := step (j + 1) hj (by simp)
      simp only [Nat.add_sub_cancel] at this
      by_cases e : i = j
      · subst e; exact this
      · exact Nat.lt_trans (ih (by omega) (by omega)) this
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [ulist, List.getElem_map, ne_eq]
  simp [ulist] at hi hj
  have := lt i j hj hij
  omega

theorem foreign_loop_inv {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsOk TI tools H) (hosts : Slice U64) :
    ∀ (index : Usize), scenario.compile.admission.foreign_loop TI hosts tools index = ok none →
      ∀ i (hi : i < hosts.val.length), index.val ≤ i → (hosts.val[i]'hi).val ∈ H := by
  intro index h i hi hle
  rw [scenario.compile.admission.foreign_loop.eq_def] at h
  by_cases hl : index < Slice.len hosts
  · simp only [hl, ite_true] at h
    have hl' : index.val < hosts.val.length := by simpa [Slice.len] using hl
    obtain ⟨a, ha, av⟩ := success (Slice.index_usize_spec hosts index hl')
    simp only [ha, bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    split at h
    · next bt =>
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := hosts.property; scalar_tac))
      simp only [hi2, bind_ok] at h
      by_cases e : i = index.val
      · subst e
        have := (hT.is_host a b hb).mp bt
        rw [av] at this; exact this
      · exact foreign_loop_inv TI tools H hT hosts i2 h i hi (by simp at i2v; omega)
    · simp at h
  · have : ¬ index.val < hosts.val.length := by simpa [Slice.len] using hl
    omega
termination_by index => hosts.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem foreign_inv {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsOk TI tools H) (hosts : Slice U64)
    (h : scenario.compile.admission.foreign TI hosts tools = ok none) :
    ∀ x ∈ ulist hosts.val, x ∈ H := by
  intro x hx
  simp only [ulist, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  exact foreign_loop_inv TI tools H hT hosts 0#usize h i hi (by simp)

theorem ring_next_loop_spec (src : Slice U64) :
    ∀ (rank : Usize) (acc : alloc.vec.Vec U64), 1 ≤ rank.val → rank.val ≤ src.val.length →
      acc.val.length + (src.val.length - rank.val) < Usize.max →
      ∃ out, scenario.compile.admission.ring_next_loop src acc rank = ok out ∧
        out.val = acc.val ++ src.val.drop rank.val := by
  intro rank acc h1 hle room
  rw [scenario.compile.admission.ring_next_loop.eq_def]
  by_cases hl : rank < Slice.len src
  · have hl' : rank.val < src.val.length := by simpa [Slice.len] using hl
    obtain ⟨a, ha, av⟩ := success (Slice.index_usize_spec src rank hl')
    obtain ⟨acc1, hp, pv⟩ := success (alloc.vec.Vec.push_spec acc a (by scalar_tac))
    obtain ⟨r1, hr1, r1v⟩ := success (Usize.add_spec (x := rank) (y := 1#usize) (by
      have := src.property; scalar_tac))
    have r1v' : r1.val = rank.val + 1 := by rw [r1v]; rfl
    obtain ⟨out, ho, ov⟩ := ring_next_loop_spec src r1 acc1 (by omega) (by omega) (by
      rw [pv]; simp; omega)
    refine ⟨out, ?_, ?_⟩
    · simp [hl, ha, hp, hr1, ho]
    · rw [ov, pv, r1v', av]
      simp only [List.append_assoc, List.singleton_append]
      congr 1
      rw [List.drop_eq_getElem_cons hl']
  · have : rank.val = src.val.length := by
      have : ¬ rank.val < src.val.length := by simpa [Slice.len] using hl
      omega
    refine ⟨acc, by simp [hl], by simp [this]⟩
termination_by rank => src.val.length - rank.val
decreasing_by all_goals (simp_wf; omega)

theorem ring_next_spec (src : Slice U64) (h0 : 0 < src.val.length) :
    ∃ out, scenario.compile.admission.ring_next src = ok out ∧
      ulist out.val = ringNext (ulist src.val) := by
  have bound := src.property
  obtain ⟨acc, ha, av⟩ := ring_next_loop_spec src 1#usize
    (alloc.vec.Vec.with_capacity U64 (Slice.len src)) (by simp) (by simp; omega) (by
      simp [alloc.vec.Vec.with_capacity]; scalar_tac)
  obtain ⟨a, hx, xv⟩ := success (Slice.index_usize_spec src 0#usize (by simpa using h0))
  obtain ⟨out, hp, pv⟩ := success (alloc.vec.Vec.push_spec acc a (by
    simp only [alloc.vec.Vec.length, av]; simp [alloc.vec.Vec.with_capacity]; scalar_tac))
  refine ⟨out, by simp [scenario.compile.admission.ring_next, ha, hx, hp], ?_⟩
  rw [pv, av]
  simp only [alloc.vec.Vec.with_capacity, List.nil_append, ringNext, ulist, List.map_append,
    List.map_drop, List.map_take, xv]
  congr 1
  rw [List.take_one, List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  simp

/-- What `participants` establishes: omitted sources become the configured hosts (an omitted
ring's sinks their ring-next hosts); declared ones are distinct configured hosts, as are the
sinks. -/
theorem participants_inv {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsOk TI tools H) (k k2 : scenario.compile.CollectiveKey)
    (hn : 1 ≤ k.flow_count.val)
    (h : scenario.compile.admission.participants TI k tools = ok (.Ok (), k2)) :
    (k.sources.val = [] → H.length = k.flow_count.val ∧
      ∃ v w, k2 = { k with sources := v, sinks := w } ∧ ulist v.val = H ∧
        ((algOf k.algorithm).ring = true → ulist w.val = ringNext H) ∧
        ((algOf k.algorithm).ring = false → w = k.sinks)) ∧
    (k.sources.val ≠ [] → k2 = k ∧ (∀ x ∈ ulist k.sources.val, x ∈ H) ∧
      (∀ x ∈ ulist k.sinks.val, x ∈ H) ∧ (ulist k.sources.val).Nodup) := by
  unfold scenario.compile.admission.participants at h
  simp only [alloc.vec.Vec.is_empty, bind_ok] at h
  by_cases he : k.sources.val = []
  · have hl : k.sources.length = 0 := by simp [alloc.vec.Vec.length, he]
    simp only [hl, decide_true, ite_true] at h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    have cv := hT.host_count c hc
    split at h
    · simp at h
    · next ceq =>
      have ceq' : c = k.flow_count := UScalar.eq_of_val_eq (by simpa using ceq)
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      have vv := hT.hosts v hv
      have hH : H.length = k.flow_count.val := by rw [← cv, ceq']
      refine ⟨fun _ => ⟨hH, ?_⟩, fun hne => absurd he hne⟩
      rw [is_ring_eq, bind_ok] at h
      split at h
      · next hr =>
        have h0 : 0 < (alloc.vec.Vec.deref v).val.length := by
          have : (ulist v.val).length = H.length := by rw [vv]
          simp [ulist] at this; simp [alloc.vec.Vec.deref]; omega
        obtain ⟨w, hw, wv⟩ := ring_next_spec (alloc.vec.Vec.deref v) h0
        rw [hw, bind_ok] at h
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        refine ⟨v, w, h.2.symm, vv, fun _ => ?_, fun hf => by simp [hr] at hf⟩
        rw [wv, ← vv, deref_val]
      · next hr =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        refine ⟨v, k.sinks, h.2.symm, vv, fun ht => by simp [ht] at hr, fun _ => rfl⟩
  · have hl : ¬ k.sources.length = 0 := by simpa [alloc.vec.Vec.length] using he
    simp only [hl, decide_false, Bool.false_eq_true, ite_false] at h
    refine ⟨fun e => absurd e he, fun _ => ?_⟩
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | some x => simp at h
    | none =>
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    cases o1 with
    | some x => simp at h
    | none =>
    have fs : ∀ x ∈ ulist k.sources.val, x ∈ H := by
      simpa using foreign_inv TI tools H hT _ ho
    have fk : ∀ x ∈ ulist k.sinks.val, x ∈ H := by
      simpa using foreign_inv TI tools H hT _ ho1
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    split at h
    · next bt =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      refine ⟨h.2.symm, fs, fk, ?_⟩
      rw [bt] at hb1; simpa using ascending_nodup (alloc.vec.Vec.deref k.sources) hb1
    · obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      split at h
      · next bt =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        exact ⟨h.2.symm, fs, fk, by simpa using (hT.distinct (alloc.vec.Vec.deref k.sources) b2 hb2).mp bt⟩
      · simp at h

/-! ## The key and its shape -/

/-- The key before issue order, names, placement and CTS settings are applied. -/
abbrev initialKey (a : days_executor.image.CollectiveAlgorithm) (n : U64)
    (src snk : alloc.vec.Vec U64) (p : U8) (t : scenario.compile.TrafficKey) :
    scenario.compile.CollectiveKey where
  issue_order := 0#u32
  algorithm := a
  flow_count := n
  sources := src
  sinks := snk
  priority := p
  traffic := t
  «name» := none
  after := none
  shape := none
  chunk := .EqualRemainderLast
  rendezvous := none

theorem key_inv (a : days_executor.image.CollectiveAlgorithm) (fc : U64)
    (src snk : alloc.vec.Vec U64) (p : U8) (t : scenario.compile.TrafficKey)
    (k0 : scenario.compile.CollectiveKey)
    (h : scenario.compile.admission.key (a, fc) (src, snk) p t = ok (.Ok k0)) :
    ∃ S, t.termination = .Bytes S ∧ (algOf a = .allReduce → fc.val ≤ S.val) ∧
      k0 = initialKey a fc src snk p t := by
  unfold scenario.compile.admission.key at h
  cases ht : t.termination with
  | DurationNs d => simp [ht] at h
  | Bytes S =>
    simp only [ht] at h
    refine ⟨S, rfl, ?_⟩
    cases a <;> simp [algOf] at h ⊢
    · split at h
      · simp at h
      · next hlt => simp at h; exact ⟨by scalar_tac, h.symm⟩
    all_goals exact h.symm

/-- The declared policy, as the spec names it. -/
def declaredOf : scenario.compile.admission.DeclaredChunk → Declared
  | .EqualRemainderLast => .equalRemainderLast
  | .UniformFloor => .uniformFloor
  | .Other => .other

theorem too_few_eq (a : days_executor.image.CollectiveAlgorithm) (S n : U64) (b : Bool) :
    scenario.compile.admission.too_few a (S, n) b =
      ok (decide (S.val < n.val) && !(decide (algOf a = .allToAll) && b)) := by
  unfold scenario.compile.admission.too_few
  by_cases hlt : S < n
  · have : S.val < n.val := hlt
    cases a <;> cases b <;> simp [hlt, this, algOf]
  · have : ¬ S.val < n.val := hlt
    cases a <;> simp [hlt, this]

theorem policy_inv (a : days_executor.image.CollectiveAlgorithm)
    (c : Option scenario.compile.admission.DeclaredChunk) (p : days_executor.image.CollectiveChunkPolicy)
    (h : scenario.compile.admission.policy a c = ok (.Ok p)) :
    chunkOf p = (match c.map declaredOf with
      | some .uniformFloor => .uniformFloor
      | some _ => .equalRemainderLast
      | none => if algOf a = .allToAll then .uniformFloor else .equalRemainderLast) ∧
    (c.map declaredOf = some .equalRemainderLast → (algOf a).ring) ∧
    (c.map declaredOf = some .uniformFloor → algOf a ≠ .sendRecv) ∧
    c.map declaredOf ≠ some .other := by
  unfold scenario.compile.admission.policy at h
  rw [is_ring_eq, bind_ok] at h
  cases c with
  | none => cases a <;> simp at h <;> subst h <;> simp [chunkOf, algOf]
  | some c =>
    cases c <;> cases a <;> simp [algOf, Algorithm.ring, Algorithm.phases] at h <;>
      (try subst h) <;> simp_all [chunkOf, algOf, declaredOf, Algorithm.ring, Algorithm.phases]

theorem same_loop_inv (a b : Slice U64) (hlen : a.val.length = b.val.length) :
    ∀ (index : Usize), scenario.compile.admission.same_loop a b index = ok true →
      ∀ i (hi : i < a.val.length), index.val ≤ i → a.val[i] = b.val[i]'(by omega) := by
  intro index h i hi hle
  rw [scenario.compile.admission.same_loop.eq_def] at h
  by_cases hl : index < Slice.len a
  · simp only [hl, ite_true] at h
    have hl' : index.val < a.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec a index hl')
    obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec b index (by simp [Slice.length]; omega))
    simp only [hx, hy, bind_ok] at h
    split at h
    · simp at h
    · next ne =>
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := a.property; scalar_tac))
      simp only [hi2, bind_ok] at h
      by_cases e : i = index.val
      · subst e
        have : x = y := UScalar.eq_of_val_eq (by simpa using ne)
        rw [← xv, this, yv]
      · exact same_loop_inv a b hlen i2 h i hi (by simp at i2v; omega)
  · have : ¬ index.val < a.val.length := by simpa [Slice.len] using hl
    omega
termination_by index => a.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem same_inv (a b : Slice U64) (h : scenario.compile.admission.same a b = ok true) :
    a.val = b.val := by
  unfold scenario.compile.admission.same at h
  dsimp only at h
  split at h
  · simp at h
  · next ne =>
    have hlen : a.val.length = b.val.length := by simpa [Slice.len] using ne
    apply List.ext_getElem hlen
    intro i h1 h2
    exact same_loop_inv a b hlen 0#usize h i h1 (by simp)

theorem rank_of_loop_spec (src : Slice U64) (host : U64) (hm : host ∈ src.val) :
    ∀ (rank : Usize), rank.val ≤ src.val.idxOf host →
      ∃ r, scenario.compile.admission.rank_of_loop src host rank = ok r ∧
        r.val = src.val.idxOf host := by
  intro rank hle
  have hlt : src.val.idxOf host < src.val.length := List.idxOf_lt_length_of_mem hm
  rw [scenario.compile.admission.rank_of_loop.eq_def]
  have rl : rank < Slice.len src := by
    have : rank.val < (Slice.len src).val := by simp [Slice.len]; omega
    scalar_tac
  obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec src rank (by simp [Slice.length]; omega))
  simp only [massert, rl, decide_true, ite_true, hx, bind_ok]
  by_cases e : x = host
  · refine ⟨rank, by simp [e], ?_⟩
    have : ¬ rank.val < src.val.idxOf host := fun hc => by
      have := List.not_of_lt_findIdx (p := (· == host)) hc
      simp only [beq_eq_false_iff_ne, ne_eq] at this
      exact this (xv.symm.trans e)
    omega
  · have ne : rank.val ≠ src.val.idxOf host := by
      intro eq
      apply e; rw [xv]; simp only [eq]
      exact List.getElem_idxOf hlt
    obtain ⟨r1, hr1, r1v⟩ := success (Usize.add_spec (x := rank) (y := 1#usize) (by
      have := src.property; scalar_tac))
    obtain ⟨r, hr, rv⟩ := rank_of_loop_spec src host hm r1 (by simp at r1v; omega)
    exact ⟨r, by simp [e, hr1, hr], rv⟩
termination_by rank => src.val.length - rank.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem idxOf_ulist (l : List U64) (x : U64) : (ulist l).idxOf x.val = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [ulist, List.map_cons, List.idxOf_cons] at *
    by_cases e : y = x
    · subst e; simp
    · have : ¬ y.val = x.val := fun h => e (UScalar.eq_of_val_eq h)
      simp [e, this, ih]

private theorem u32max_usize : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  · simp [core.num.U32.MAX]; decide
  · cases System.Platform.numBits_eq <;> simp_all [core.num.U32.MAX, UScalar.max] <;> decide

theorem rank_order_loop_spec (src ring : Slice U64) (hm : ∀ h ∈ ring.val, h ∈ src.val)
    (hs : src.val.length ≤ 2 ^ 31) :
    ∀ (index : Usize) (acc : alloc.vec.Vec U32), index.val ≤ ring.val.length →
      acc.val.length + (ring.val.length - index.val) ≤ Usize.max →
      ∃ out, scenario.compile.admission.rank_order_loop src ring acc index = ok out ∧
        out.val.map (·.val) = acc.val.map (·.val) ++
          (ring.val.drop index.val).map (fun h => (ulist src.val).idxOf h.val) := by
  intro index acc hle room
  rw [scenario.compile.admission.rank_order_loop.eq_def]
  by_cases hl : index < Slice.len ring
  · have hl' : index.val < ring.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec ring index hl')
    have xm : x ∈ src.val := hm x (by rw [xv]; simp)
    obtain ⟨r, hr, rv⟩ := rank_of_loop_spec src x xm 0#usize (by simp)
    have rlt : r.val < src.val.length := by rw [rv]; exact List.idxOf_lt_length_of_mem xm
    have rle : r ≤ UScalar.cast .Usize core.num.U32.MAX := by
      have := u32max_usize; scalar_tac
    have rcast : (UScalar.cast .U32 r).val = r.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
    obtain ⟨acc1, hp, pv⟩ := success (alloc.vec.Vec.push_spec acc (UScalar.cast .U32 r) (by
      scalar_tac))
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := ring.property; scalar_tac))
    have i1v' : i1.val = index.val + 1 := by rw [i1v]; rfl
    have rmax : r.val ≤ U32.rMax := by simp [U32.rMax]; omega
    obtain ⟨out, ho, ov⟩ := rank_order_loop_spec src ring hm hs i1 acc1 (by omega) (by
      rw [pv]; simp; omega)
    refine ⟨out, ?_, ?_⟩
    · simp [hl, hx, scenario.compile.admission.rank_of, hr, lift, massert, rmax, hp, hi1, ho]
    · rw [ov, pv, i1v', List.drop_eq_getElem_cons hl']
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append, rcast, rv, ← xv, idxOf_ulist]
  · have : index.val = ring.val.length := by
      have : ¬ index.val < ring.val.length := by simpa [Slice.len] using hl
      omega
    refine ⟨acc, by simp [hl], by simp [this]⟩
termination_by index => ring.val.length - index.val
decreasing_by all_goals (simp_wf; omega)

theorem rank_order_spec (src ring : Slice U64) (hm : ∀ h ∈ ring.val, h ∈ src.val)
    (hs : src.val.length ≤ 2 ^ 31) :
    ∃ out, scenario.compile.admission.rank_order src ring = ok out ∧
      ranksOf out = rankOrder (ulist src.val) (ulist ring.val) := by
  obtain ⟨out, h, ov⟩ := rank_order_loop_spec src ring hm hs 0#usize
    (alloc.vec.Vec.with_capacity U32 (Slice.len ring)) (by simp) (by
      have := ring.property; simp [alloc.vec.Vec.with_capacity])
  refine ⟨out, by simp [scenario.compile.admission.rank_order, h], ?_⟩
  simp only [ranksOf, ov, alloc.vec.Vec.with_capacity, rankOrder, ulist]
  simp [alloc.vec.Vec.new]

theorem mem_of_ulist_perm {a b : List U64} (h : (ulist a).Perm (ulist b)) :
    ∀ x ∈ a, x ∈ b := by
  intro x hx
  have : x.val ∈ ulist b := h.mem_iff.mp (by simp [ulist]; exact ⟨x, hx, rfl⟩)
  simp only [ulist, List.mem_map] at this
  obtain ⟨y, hy, e⟩ := this
  rw [← UScalar.eq_of_val_eq e]; exact hy

theorem push_inv {α : Type} (v : alloc.vec.Vec α) (x : α) (w : alloc.vec.Vec α)
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h; simp
  · simp at h

theorem rank_orders_loop_inv {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsOk TI tools H) (src : Slice U64)
    (cs : Slice (alloc.vec.Vec U64)) (sorted : alloc.vec.Vec U64)
    (hsorted : (ulist sorted.val).Perm (ulist src.val)) (hs : src.val.length ≤ 2 ^ 31) :
    ∀ (ch : Usize) (rings out : alloc.vec.Vec (alloc.vec.Vec U32)),
      scenario.compile.admission.rank_orders_loop TI src cs tools sorted rings ch =
        ok (.Ok out) →
      (∀ i (hi : i < cs.val.length), ch.val ≤ i → (ulist (cs.val[i]'hi).val).Perm (ulist src.val)) ∧
      out.val.map ranksOf = rings.val.map ranksOf ++
        (cs.val.drop ch.val).map (fun c => rankOrder (ulist src.val) (ulist c.val)) := by
  intro ch rings out h
  rw [scenario.compile.admission.rank_orders_loop.eq_def] at h
  by_cases hl : ch < Slice.len cs
  · simp only [hl, ite_true] at h
    have hl' : ch.val < cs.val.length := by simpa [Slice.len] using hl
    obtain ⟨ring, hr, rv⟩ := success (Slice.index_usize_spec cs ch hl')
    simp only [hr, bind_ok] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have vperm := hT.sorted _ v hv
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    split at h
    · next bt =>
      rw [bt] at hb
      have same := same_inv _ _ hb
      simp only [deref_val] at same vperm
      have h1 : (ulist v.val).Perm (ulist src.val) := by rw [same]; exact hsorted
      have rperm : (ulist ring.val).Perm (ulist src.val) := vperm.symm.trans h1
      obtain ⟨o, ho, ov⟩ := rank_order_spec src (alloc.vec.Vec.deref ring)
        (by simpa using mem_of_ulist_perm rperm) hs
      rw [ho, bind_ok] at h
      obtain ⟨rings1, hp, h⟩ := bind_eq_ok h
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
      have pv : rings1.val = rings.val ++ [o] := push_inv rings o rings1 hp
      have c1v : c1.val = ch.val + 1 := by
        obtain ⟨c2, hc2, c2v⟩ := success (Usize.add_spec (x := ch) (y := 1#usize) (by
          have := cs.property; scalar_tac))
        rw [hc1] at hc2; simp only [Result.ok.injEq] at hc2; subst hc2; rw [c2v]; rfl
      obtain ⟨perms, outv⟩ := rank_orders_loop_inv TI tools H hT src cs sorted hsorted hs c1 rings1 out h
      refine ⟨fun i hi hle => ?_, ?_⟩
      · by_cases e : i = ch.val
        · subst e; rw [← rv]; exact rperm
        · exact perms i hi (by omega)
      · rw [outv, pv, c1v, List.drop_eq_getElem_cons hl', ← rv]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append]
        rw [ov]; simp
    · simp at h
  · have : ¬ ch.val < cs.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_false, Result.ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    refine ⟨fun i hi hle => by omega, by simp [List.drop_eq_nil_of_le (by omega : cs.val.length ≤ ch.val)]⟩
termination_by ch => cs.val.length - ch.val
decreasing_by all_goals (simp_wf; omega)

theorem rank_orders_inv {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsOk TI tools H) (src : Slice U64)
    (cs : Slice (alloc.vec.Vec U64)) (hs : src.val.length ≤ 2 ^ 31)
    (out : alloc.vec.Vec (alloc.vec.Vec U32))
    (h : scenario.compile.admission.rank_orders TI src cs tools = ok (.Ok out)) :
    (∀ c ∈ cs.val, (ulist c.val).Perm (ulist src.val)) ∧
    out.val.map ranksOf = cs.val.map (fun c => rankOrder (ulist src.val) (ulist c.val)) := by
  unfold scenario.compile.admission.rank_orders at h
  obtain ⟨sorted, hsd, h⟩ := bind_eq_ok h
  have hsorted := hT.sorted src sorted hsd
  obtain ⟨perms, ov⟩ := rank_orders_loop_inv TI tools H hT src cs sorted hsorted hs 0#usize _ out h
  refine ⟨fun c hc => ?_, by rw [ov]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact perms i hi (by simp)

/-- What `attach_channels` establishes for a key without a shape. -/
theorem attach_channels_inv {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsOk TI tools H) (key k1 : scenario.compile.CollectiveKey)
    (cs : alloc.vec.Vec (alloc.vec.Vec U64)) (hshape : key.shape = none)
    (hs : key.sources.val.length ≤ 2 ^ 31)
    (h : scenario.compile.admission.attach_channels TI key cs tools = ok (.Ok (), k1)) :
    (algOf key.algorithm).ring ∧ key.sinks.val = [] ∧ key.sources.val ≠ [] ∧ cs.val ≠ [] ∧
    (∀ c ∈ cs.val, (ulist c.val).Perm (ulist key.sources.val)) ∧
    (1 < cs.val.length → key.chunk = .UniformFloor) ∧
    ∃ rings, k1 = { key with shape := some (.Rings rings) } ∧
      rings.val.map ranksOf = cs.val.map (fun c => rankOrder (ulist key.sources.val) (ulist c.val)) := by
  unfold scenario.compile.admission.attach_channels at h
  rw [is_ring_eq, bind_ok] at h
  split at h
  · next hr =>
    simp only [alloc.vec.Vec.is_empty, bind_ok] at h
    split at h
    · next hk =>
      split at h
      · simp at h
      · next hsrc =>
        split at h
        · simp at h
        · next hcs =>
          obtain ⟨r, hro, h⟩ := bind_eq_ok h
          rcases r with rings | e <;> peel h
          · obtain ⟨perms, rv⟩ := rank_orders_inv TI tools H hT _ _ (by simpa using hs) rings hro
            simp only [deref_val] at perms rv
            have hk' : key.sinks.val = [] := by simpa [alloc.vec.Vec.length] using hk
            have hsrc' : key.sources.val ≠ [] := by simpa [alloc.vec.Vec.length] using hsrc
            have hcs' : cs.val ≠ [] := by simpa [alloc.vec.Vec.length] using hcs
            have rlen : rings.val.length = cs.val.length := by
              have := congrArg List.length rv; simpa using this
            refine ⟨hr, hk', hsrc', hcs', perms, ?_⟩
            split at h
            · next hgt =>
              have hgt' : 1 < rings.val.length := by simpa [alloc.vec.Vec.len] using hgt
              cases hc : key.chunk <;> simp [hc, hshape] at h
              refine ⟨fun _ => rfl, rings, ?_, rv⟩
              rw [← h, ← hc]
            · next hle =>
              have hle' : ¬ 1 < rings.val.length := by simpa [alloc.vec.Vec.len] using hle
              simp at h
              refine ⟨fun hc => absurd (by omega) hle', rings, h.symm, rv⟩
    · simp at h
  · simp at h

/-- What `attach_seeded` establishes: an all-to-all whose table the Seeded row admits. -/
theorem attach_seeded_inv {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsOk TI tools H) (key k1 : scenario.compile.CollectiveKey)
    (sd : days_executor.seeded_matrix.SeededAllToAll) (S : U64)
    (hS : key.traffic.termination = .Bytes S)
    (h : scenario.compile.admission.attach_seeded TI key sd tools = ok (.Ok (), k1)) :
    algOf key.algorithm = .allToAll ∧
    SeededSpec.admission (paramsOf sd) key.flow_count.val S.val = none ∧
    (key.shape = none →
      k1 = { key with shape := some (.Seeded sd), chunk := .Seeded }) := by
  unfold scenario.compile.admission.attach_seeded at h
  cases ha : key.algorithm <;> simp only [ha, bind_ok, ite_false, Bool.false_eq_true] at h
  all_goals try (simp at h)
  · -- AllToAll
    try simp only [ite_true] at h
    rw [show ({ key with algorithm := days_executor.image.CollectiveAlgorithm.AllToAll } :
      scenario.compile.CollectiveKey) = key by rw [← ha]] at h
    rw [total_bytes_eq key S hS, bind_ok] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | Err e => simp at h
    | Ok u =>
      refine ⟨by simp [algOf], hT.seeded sd key.flow_count S hr, fun hn => ?_⟩
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2, ← ha]

theorem message_eq (key : scenario.compile.CollectiveKey) (S : U64)
    (hn : 1 ≤ key.flow_count.val) :
    ∃ m, scenario.compile.admission.message key S = ok m ∧
      m.val = CollectiveSpec.message (specOf key S.val []) := by
  have hn0 : key.flow_count.val ≠ 0 := by omega
  obtain ⟨q, hq, qv⟩ := success (U64.div_spec S (y := key.flow_count) hn0)
  have cc : ∃ c, scenario.compile.admission.channel_count key = ok c ∧
      c.val = (specOf key S.val []).c ∧ c.val ≠ 0 := by
    obtain ⟨sl, hsl, hv⟩ := channels_view key
    unfold scenario.compile.admission.channel_count
    rw [hsl, bind_ok]
    by_cases e : sl.val = []
    · refine ⟨1#u64, by simp [Slice.len, e], ?_, by simp⟩
      simp [specOf, Collective.c, Collective.rings, ← hv, e]
    · have hl : sl.val.length ≠ 0 := by simpa using e
      refine ⟨UScalar.cast .U64 (Slice.len sl), ?_, ?_, ?_⟩
      · simp [Slice.len, hl]
      · rw [usize_cast_u64]; simp [specOf, Collective.c, Collective.rings, ← hv, e, Slice.len]
      · rw [usize_cast_u64]; simp [Slice.len, hl]
  obtain ⟨c, hc, cv, c0⟩ := cc
  obtain ⟨q2, hq2, q2v⟩ := success (U64.div_spec q (y := c) c0)
  unfold scenario.compile.admission.message
  cases ha : key.algorithm <;> cases hk : key.chunk <;>
    simp [ha, hk, hq, hc, hq2, CollectiveSpec.message, specOf, algOf, chunkOf, uniform, qv, q2v, cv]

/-- A key after shaping: the chunk policy `p`, then either channel rings or a seeded table. -/
def shaped (key : scenario.compile.CollectiveKey) (p : days_executor.image.CollectiveChunkPolicy)
    (rings : Option (alloc.vec.Vec (alloc.vec.Vec U32)))
    (seeded : Option days_executor.seeded_matrix.SeededAllToAll) : scenario.compile.CollectiveKey :=
  match rings, seeded with
  | some rs, _ => { key with chunk := p, shape := some (.Rings rs) }
  | none, some sd => { key with chunk := .Seeded, shape := some (.Seeded sd) }
  | none, none => { key with chunk := p }

/-- What `shape` establishes for a key without a shape that declares `S` bytes. -/
theorem shape_inv {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsOk TI tools H) (key k1 : scenario.compile.CollectiveKey)
    (channels : Option (alloc.vec.Vec (alloc.vec.Vec U64)))
    (chunk : Option scenario.compile.admission.DeclaredChunk)
    (seeded : Option days_executor.seeded_matrix.SeededAllToAll) (S : U64)
    (hshape : key.shape = none) (hS : key.traffic.termination = .Bytes S)
    (hn : 1 ≤ key.flow_count.val) (hs : key.sources.val.length ≤ 2 ^ 31)
    (h : scenario.compile.admission.shape TI key channels chunk seeded tools = ok (.Ok (), k1)) :
    (seeded.isSome ∨ key.flow_count.val ≤ S.val) ∧
    ∃ p rings, scenario.compile.admission.policy key.algorithm chunk = ok (.Ok p) ∧
      k1 = shaped key p rings seeded ∧ (rings.isSome = channels.isSome) ∧
      (∀ cs, channels = some cs → (algOf key.algorithm).ring ∧ key.sinks.val = [] ∧
        key.sources.val ≠ [] ∧ cs.val ≠ [] ∧
        (∀ c ∈ cs.val, (ulist c.val).Perm (ulist key.sources.val)) ∧
        (1 < cs.val.length → p = .UniformFloor) ∧
        ∀ rs, rings = some rs → rs.val.map ranksOf =
          cs.val.map (fun c => rankOrder (ulist key.sources.val) (ulist c.val))) ∧
      (∀ sd, seeded = some sd → algOf key.algorithm = .allToAll ∧
        SeededSpec.admission (paramsOf sd) key.flow_count.val S.val = none) ∧
      (1 < key.flow_count.val → 0 < CollectiveSpec.message (specOf k1 S.val [])) := by
  unfold scenario.compile.admission.shape at h
  rw [total_bytes_eq key S hS, bind_ok] at h
  dsimp only at h
  rw [too_few_eq, bind_ok] at h
  split at h
  · simp at h
  · next few =>
    have size : seeded.isSome ∨ key.flow_count.val ≤ S.val := by
      by_cases hlt : S.val < key.flow_count.val
      · cases hsd : seeded <;> simp_all [Option.isSome]
      · right; omega
    refine ⟨size, ?_⟩
    obtain ⟨r, hp, h⟩ := bind_eq_ok h
    rcases r with p | e <;> peel h
    -- The message check, for any shaped key with the key's algorithm and count.
    have msg : ∀ k2 : scenario.compile.CollectiveKey, k2.flow_count = key.flow_count →
        (if 1 < key.flow_count.val then do
          let i ← scenario.compile.admission.message k2 S
          if i = 0#u64 then ok (core.result.Result.Err scenario.compile.admission.Rejection.EmptyMessage, k2)
          else ok (core.result.Result.Ok (), k2)
        else ok (core.result.Result.Ok (), k2)) = ok (.Ok (), k1) →
        k1 = k2 ∧ (1 < key.flow_count.val → 0 < CollectiveSpec.message (specOf k2 S.val [])) := by
      intro k2 hf hm
      obtain ⟨m, hm2, mv⟩ := message_eq k2 S (by rw [hf]; exact hn)
      split at hm
      · next hgt =>
        rw [hm2, bind_ok] at hm
        split at hm
        · simp at hm
        · next hne =>
          simp only [Result.ok.injEq, Prod.mk.injEq] at hm
          refine ⟨hm.2.symm, fun _ => ?_⟩
          rw [← mv]; have : m ≠ 0#u64 := hne; scalar_tac
      · next hle =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at hm
        refine ⟨hm.2.symm, fun h1 => ?_⟩
        exfalso; exact hle h1
    cases hc : channels with
    | none =>
      cases hsd : seeded with
      | none =>
        simp only [hc, hsd] at h
        simp at h
        obtain ⟨e1, m1⟩ := msg { key with chunk := p } rfl h
        refine ⟨p, none, hp, e1, by simp, fun cs hcs => by simp at hcs, fun sd h' => by simp at h',
          ?_⟩
        rw [e1]; exact m1
      | some sd =>
        simp only [hc, hsd] at h
        obtain ⟨⟨r1, key1⟩, ha, h⟩ := bind_eq_ok h
        rcases r1 with u | e <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
        obtain ⟨hall, hadm, hk⟩ := attach_seeded_inv TI tools H hT { key with chunk := p } key1 sd S
          hS ha
        have hk' := hk hshape
        obtain ⟨e1, m1⟩ := msg key1 (by rw [hk']) h
        refine ⟨p, none, hp, by rw [e1, hk']; rfl, by simp, fun cs hcs => by simp at hcs,
          fun sd' h' => by simp at h'; subst h'; exact ⟨hall, hadm⟩, ?_⟩
        rw [e1]; exact m1
    | some cs =>
      cases hsd : seeded with
      | none =>
        simp only [hc, hsd] at h
        obtain ⟨⟨r1, key1⟩, ha, h⟩ := bind_eq_ok h
        rcases r1 with u | e <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
        obtain ⟨hr, hk, hsrc, hcs, perms, several, rings, hk1, rv⟩ :=
          attach_channels_inv TI tools H hT { key with chunk := p } key1 cs hshape hs ha
        obtain ⟨e1, m1⟩ := msg key1 (by rw [hk1]) h
        refine ⟨p, some rings, hp, by rw [e1, hk1]; rfl, by simp,
          fun cs' hcs' => ?_, fun sd h' => by simp at h', ?_⟩
        · simp at hcs'; subst hcs'
          exact ⟨hr, hk, hsrc, hcs, perms, several, fun rs hrs => by simp at hrs; subst hrs; exact rv⟩
        · rw [e1]; exact m1
      | some sd =>
        simp only [hc, hsd] at h
        obtain ⟨⟨r1, key1⟩, ha, h⟩ := bind_eq_ok h
        rcases r1 with u | e <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
        obtain ⟨hr, -, -, -, -, -, rings, hk1, -⟩ :=
          attach_channels_inv TI tools H hT { key with chunk := p } key1 cs hshape hs ha
        obtain ⟨⟨r2, key2⟩, ha2, h⟩ := bind_eq_ok h
        rcases r2 with u | e <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
        obtain ⟨hall, -, -⟩ := attach_seeded_inv TI tools H hT key1 key2 sd S
          (by rw [hk1]; exact hS) ha2
        rw [hk1] at hall
        simp [hall, Algorithm.ring, Algorithm.phases] at hr

/-! ## Admission, composed -/

/-- A traffic key's byte total, `none` when it stops after a duration. -/
def totalOf (t : scenario.compile.TrafficKey) : Option Nat :=
  match t.termination with
  | .Bytes b => some b.val
  | .DurationNs _ => none

/-- The declaration the admission inputs make. -/
def declOf (a : days_executor.image.CollectiveAlgorithm) (fc : U64) (t : scenario.compile.TrafficKey)
    (sources sinks : Option (Slice U64)) (channels : Option (alloc.vec.Vec (alloc.vec.Vec U64)))
    (chunk : Option scenario.compile.admission.DeclaredChunk)
    (seeded : Option days_executor.seeded_matrix.SeededAllToAll) : Declaration :=
  ⟨algOf a, fc.val, totalOf t, listOf sources, listOf sinks,
    channels.map (fun cs => cs.val.map fun c => ulist c.val), chunk.map declaredOf,
    seeded.map paramsOf⟩

theorem channelsOf_shaped (key : scenario.compile.CollectiveKey) (hshape : key.shape = none)
    (p : days_executor.image.CollectiveChunkPolicy) (rings) (seeded) :
    channelsOf (shaped key p rings seeded) = match rings with
      | some rs => rs.val.map ranksOf
      | none => [] := by
  cases rings <;> cases seeded <;> simp [shaped, channelsOf, hshape, ranksOf]

/-- **Admission.** For every declaration that `endpoints`, `key`, `shape` and `participants`
accept, over configured hosts `H` that the library boundary answers for (shaping may use another
instance of the boundary, which reads only `sorted` and `seeded`): the declaration is
admissible by the documented rules; the key's ranks are the declared sources or every configured
host, its sinks the ring-next hosts of a ring without channels, and its spec collective, for any
pair sizes, is the one the declaration denotes; and, within the documented limits, the key is
`Admitted`, so the lowering theorems apply to it. `k0` is renamed and ordered by the glue
(`issue_order`, `name`, `after`) before it is shaped. -/
theorem admission_refines {T : Type} (TI : scenario.compile.admission.Tools T) (shaping tools : T)
    (H' H : List Nat) (hT' : ToolsOk TI shaping H') (hT : ToolsOk TI tools H)
    (a : days_executor.image.CollectiveAlgorithm) (fc : U64)
    (sources sinks : Option (Slice U64)) (vsrc vsnk : alloc.vec.Vec U64)
    (hvs : vsrc.val = (sources.map (·.val)).getD []) (hvk : vsnk.val = (sinks.map (·.val)).getD [])
    (p : U8) (t : scenario.compile.TrafficKey)
    (channels : Option (alloc.vec.Vec (alloc.vec.Vec U64)))
    (chunk : Option scenario.compile.admission.DeclaredChunk)
    (seeded : Option days_executor.seeded_matrix.SeededAllToAll)
    (io : U32) (nm : Option String) (af : Option scenario.compile.AfterGroups)
    (k0 k1 k2 : scenario.compile.CollectiveKey) (hsmall : fc.val ≤ 2 ^ 31)
    (hE : scenario.compile.admission.endpoints a fc sources sinks channels.isSome = ok (.Ok ()))
    (hK : scenario.compile.admission.key (a, fc) (vsrc, vsnk) p t = ok (.Ok k0))
    (hS : scenario.compile.admission.shape TI { k0 with issue_order := io, «name» := nm, after := af }
      channels chunk seeded shaping = ok (.Ok (), k1))
    (hP : scenario.compile.admission.participants TI k1 tools = ok (.Ok (), k2)) :
    let d := declOf a fc t sources sinks channels chunk seeded
    ∃ S, t.termination = .Bytes S ∧ d.Admissible H ∧
      k2.algorithm = a ∧ k2.flow_count = fc ∧ k2.traffic = t ∧ k2.priority = p ∧
      k2.issue_order = io ∧ k2.name = nm ∧ k2.after = af ∧
      ulist k2.sources.val = d.ranks H ∧ ulist k2.sinks.val = d.sinksOf H ∧
      (∀ pairs, specOf k2 S.val pairs = d.collective H pairs) ∧
      ((channelsOf k2).length ≤ 2 ^ 31 → fc.val * fc.val ≤ Usize.max → Admitted k2 S) := by
  intro d
  have E := endpoints_inv a fc sources sinks channels.isSome hsmall hE
  obtain ⟨S, hS0, hAR, rfl⟩ := key_inv a fc vsrc vsnk p t k0 hK
  have hn := E.count.1
  -- The declared lists against the vectors the glue passes.
  have hsrcv : (listOf sources).getD [] = ulist vsrc.val := by
    cases sources <;> simp_all [listOf, ulist]
  have hsnkv : (listOf sinks).getD [] = ulist vsnk.val := by
    cases sinks <;> simp_all [listOf, ulist]
  have hnone : listOf sources = none ↔ vsrc.val = [] := by
    have := E.nonempty.1
    cases hl : listOf sources <;> simp_all [ulist]
  have hnone' : listOf sinks = none ↔ vsnk.val = [] := by
    have := E.nonempty.2
    cases hl : listOf sinks <;> simp_all [ulist]
  have slen : ∀ s, listOf sources = some s → s.length = fc.val := by
    intro s hs
    cases hr : (algOf a).ring
    · exact (E.other hr).2.2 s hs
    · cases hc : channels.isSome
      · exact ((E.rings hr hc).2 s hs).1
      · have := (E.channels hr hc).1; rw [hs] at this; exact this
  have src_len : vsrc.val.length ≤ 2 ^ 31 := by
    cases hl : listOf sources with
    | none => rw [hnone.mp hl]; simp
    | some s =>
      have := slen s hl
      have e : (listOf sources).getD [] = s := by rw [hl]; rfl
      rw [hsrcv] at e
      have : (ulist vsrc.val).length = fc.val := by rw [e]; exact slen s hl
      simp [ulist] at this; omega
  -- Shaping the renamed key.
  obtain ⟨size, pol, rings, hpol, hk1, hrs, chan, seed, msg⟩ := shape_inv TI shaping H' hT' _ k1
    channels chunk seeded S rfl hS0 hn src_len hS
  obtain ⟨cp, cr1, cr2, cr3⟩ := policy_inv a chunk pol hpol
  have k1f : k1.sources = vsrc ∧ k1.sinks = vsnk ∧ k1.flow_count = fc ∧ k1.algorithm = a ∧
      k1.traffic = t ∧ k1.priority = p ∧ k1.issue_order = io ∧ k1.name = nm ∧ k1.after = af := by
    rw [hk1]; cases rings <;> cases seeded <;> simp [shaped]
  obtain ⟨k1s, k1k, k1n, k1a, k1t, k1p, k1i, k1nm, k1af⟩ := k1f
  have P := participants_inv TI tools H hT k1 k2 (by rw [k1n]; exact hn) hP
  rw [k1s, k1k, k1n, k1a] at P
  -- No collective both has channels and seeded sizes.
  have exclusive : channels.isSome → seeded = none := by
    intro hc
    cases hcs : channels with
    | none => simp [hcs] at hc
    | some cs =>
      cases hsd : seeded with
      | none => rfl
      | some sd =>
        have r := (chan cs hcs).1
        have q := (seed sd hsd).1
        simp [q, Algorithm.ring, Algorithm.phases] at r
  -- The key after `participants`, its ranks and its sinks.
  have k2f : k2.algorithm = a ∧ k2.flow_count = fc ∧ k2.traffic = t ∧ k2.priority = p ∧
      k2.issue_order = io ∧ k2.name = nm ∧ k2.after = af ∧ k2.chunk = k1.chunk ∧
      k2.shape = k1.shape ∧ ulist k2.sources.val = d.ranks H ∧ ulist k2.sinks.val = d.sinksOf H := by
    have dr : d.ranks H = (listOf sources).getD H := rfl
    have ds : d.sinksOf H = if (algOf a).ring ∧ channels = none then ringNext (d.ranks H) else [] := by
      simp [d, Declaration.sinksOf, declOf, Algorithm.ring]
    by_cases he : vsrc.val = []
    · obtain ⟨hH, v, w, rfl, vv, wr, wn⟩ := P.1 he
      have sn : listOf sources = none := hnone.mpr he
      refine ⟨rfl, rfl, k1t, k1p, k1i, k1nm, k1af, rfl, rfl, by rw [vv, dr, sn]; rfl, ?_⟩
      rw [ds, dr, sn]
      cases hr : (algOf a).ring
      · have := (E.other hr).1
        rw [wn hr, ← hsnkv, this]; simp
      · have hcn : channels = none := by
          cases hc : channels with
          | none => rfl
          | some cs =>
            have := (E.channels hr (by simp [hc])).1
            rw [sn] at this; simp at this; omega
        simp only [hcn, and_self, ite_true, Option.getD_none]
        exact wr hr
    · obtain ⟨rfl, -, -, -⟩ := P.2 he
      obtain ⟨s0, hs0⟩ : ∃ s0, listOf sources = some s0 := by
        cases hl : listOf sources with
        | none => exact absurd (hnone.mp hl) he
        | some s0 => exact ⟨s0, rfl⟩
      have us : ulist vsrc.val = s0 := by rw [← hsrcv, hs0]; rfl
      refine ⟨k1a, k1n, k1t, k1p, k1i, k1nm, k1af, rfl, rfl, by rw [k1s, us, dr, hs0]; rfl, ?_⟩
      rw [k1k, ds, dr, hs0]
      simp only [Option.getD_some]
      cases hr : (algOf a).ring
      · have := (E.other hr).1
        rw [← hsnkv, this]; simp
      · cases hc : channels with
        | none =>
          have := ((E.rings hr (by simp [hc])).2 s0 hs0).2
          rw [← hsnkv, this]; simp
        | some cs =>
          have := (E.channels hr (by simp [hc])).2
          rw [← hsnkv, this]; simp
  obtain ⟨k2a, k2n, k2t, k2p, k2i, k2nm, k2af, k2c, k2sh, k2src, k2snk⟩ := k2f
  have dr : d.ranks H = (listOf sources).getD H := rfl
  -- With channels, the sources are declared.
  have chanRanks : ∀ cs, channels = some cs → d.ranks H = ulist vsrc.val := by
    intro cs hcs
    have hne := (chan cs hcs).2.2.1
    have hne' : vsrc.val ≠ [] := by simpa using hne
    obtain ⟨s0, hs0⟩ : ∃ s0, listOf sources = some s0 := by
      cases hl : listOf sources with
      | none => exact absurd (hnone.mp hl) hne'
      | some s0 => exact ⟨s0, rfl⟩
    rw [dr, hs0]; rw [← hsrcv, hs0]; rfl
  have chans : channelsOf k2 = (d.channels.getD []).map (rankOrder (d.ranks H)) := by
    have : channelsOf k2 = channelsOf k1 := by simp [channelsOf, k2sh]
    rw [this, hk1, channelsOf_shaped _ (by rfl)]
    cases hcs : channels with
    | none =>
      have : rings = none := by cases rings <;> simp_all
      simp [this, d, declOf, hcs]
    | some cs =>
      obtain ⟨rs, hrs'⟩ : ∃ rs, rings = some rs := by
        cases rings with
        | none => simp [hcs] at hrs
        | some rs => exact ⟨rs, rfl⟩
      rw [hrs']; dsimp only
      rw [(chan cs hcs).2.2.2.2.2.2 rs hrs', chanRanks cs hcs]
      simp [d, declOf, hcs, List.map_map, Function.comp_def]
  have chunkEq : chunkOf k2.chunk = d.policy := by
    rw [k2c, hk1]
    cases hsd : seeded with
    | some sd =>
      have hcn : channels = none := by
        cases hc : channels with
        | none => rfl
        | some cs => have := exclusive (by simp [hc]); rw [hsd] at this; simp at this
      have : rings = none := by cases rings <;> simp_all
      simp [this, shaped, chunkOf, d, declOf, Declaration.policy, hsd]
    | none =>
      have e : ∀ kk, chunkOf (shaped kk pol rings none).chunk = chunkOf pol := by
        intro kk; cases rings <;> simp [shaped]
      rw [e, cp]
      simp only [d, declOf, Declaration.policy, hsd, Option.map_none]
      cases chunk with
      | none => simp
      | some c => cases c <;> simp [declaredOf]
  have spec_eq : ∀ pairs, specOf k2 S.val pairs = d.collective H pairs := by
    intro pairs
    simp only [specOf, Declaration.collective, k2a, k2n, chunkEq, chans]
    simp [d, declOf, totalOf, hS0]
  have dch : ∀ cs, d.channels = some cs ↔ ∃ c, channels = some c ∧ cs = c.val.map fun x => ulist x.val := by
    intro cs; simp [d, declOf]; constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  have dchn : d.channels = none ↔ channels = none := by simp [d, declOf]
  -- The ranks.
  have ranks : (d.ranks H).length = fc.val ∧ (d.ranks H).Nodup ∧ ∀ h ∈ d.ranks H, h ∈ H := by
    by_cases he : vsrc.val = []
    · obtain ⟨hH, -⟩ := P.1 he
      rw [dr, hnone.mpr he]
      exact ⟨hH, hT.nodup, fun h hh => hh⟩
    · obtain ⟨-, fs, -, nd⟩ := P.2 he
      obtain ⟨s0, hs0⟩ : ∃ s0, listOf sources = some s0 := by
        cases hl : listOf sources with
        | none => exact absurd (hnone.mp hl) he
        | some s0 => exact ⟨s0, rfl⟩
      have us : ulist vsrc.val = s0 := by rw [← hsrcv, hs0]; rfl
      rw [dr, hs0]
      exact ⟨slen s0 hs0, by rw [← us]; exact nd, by rw [← us]; exact fs⟩
  have adm : d.Admissible H := by
    refine ⟨by show totalOf t ≠ none; simp [totalOf, hS0], E.count, E.nonempty, ranks, ?_, ?_, ?_,
      ?_, ?_,
      ⟨cr1, cr2, cr3⟩, ?_, ?_, ?_⟩
    · -- sendRecv
      intro hsr
      have hsr' : algOf a = .sendRecv := hsr
      have hr : (algOf a).ring = false := by simp [hsr', Algorithm.ring, Algorithm.phases]
      have := (E.other hr).2.1 hsr'
      intro hn0
      have hn1 : listOf sources = none := hn0
      rw [hn1] at this; simp at this
    · -- sinks
      cases hr : (algOf a).ring
      · exact Or.inl (E.other hr).1
      · cases hc : channels.isSome
        · obtain ⟨iff, sv⟩ := E.rings hr hc
          cases hs : listOf sources with
          | none => exact Or.inl (iff.mp hs)
          | some s0 =>
            right
            have hcn : channels = none := by simpa using hc
            refine ⟨hr, dchn.mpr hcn, by simp [d, declOf, hs], ?_⟩
            show listOf sinks = _
            rw [(sv s0 hs).2]
            simp [Declaration.sinksOf, d, declOf, hr, hcn, Declaration.ranks, hs]
        · exact Or.inl (E.channels hr hc).2
    · -- both
      intro hr hcn
      exact (E.rings hr (by simpa [dchn] using hcn)).1
    · -- channels
      intro cs hcs
      obtain ⟨c, hc, rfl⟩ := (dch cs).mp hcs
      obtain ⟨cr, -, hsrc, hne, perms, -, -⟩ := chan c hc
      refine ⟨cr, ?_, by simpa using hne, ?_⟩
      · intro hn0
        have : vsrc.val = [] := hnone.mp (by simpa [d, declOf] using hn0)
        exact hsrc (by simpa using this)
      · intro ring hring
        simp only [List.mem_map] at hring
        obtain ⟨x, hx, rfl⟩ := hring
        rw [chanRanks c hc]; exact perms x hx
    · -- several
      intro h1
      obtain ⟨c, hc, hcs⟩ : ∃ c, channels = some c ∧ d.channels = some (c.val.map fun x => ulist x.val) := by
        cases hcc : channels with
        | none => simp [d, declOf, hcc] at h1
        | some c => exact ⟨c, rfl, (dch _).mpr ⟨c, hcc, rfl⟩⟩
      rw [hcs] at h1; simp at h1
      obtain ⟨cr, -, -, -, -, sev, -⟩ := chan c hc
      have puf := sev h1
      rw [puf] at cp
      simp only [d, declOf]
      cases hch : chunk with
      | none =>
        simp [hch, chunkOf] at cp
        simp [cp, Algorithm.ring, Algorithm.phases] at cr
      | some cc => cases cc <;> simp_all [declaredOf, chunkOf]
    · -- seeded
      intro q hq
      simp only [d, declOf, Option.map_eq_some_iff] at hq
      obtain ⟨sd, hsd, rfl⟩ := hq
      have := seed sd hsd
      simp [d, declOf, totalOf, hS0]; exact this
    · -- size
      cases hsd : seeded with
      | none => simp [hsd] at size; right; simpa [d, declOf, totalOf, hS0] using size
      | some sd => left; simp [d, declOf, hsd]
    · -- message
      intro h1
      have := msg (by simpa [d, declOf] using h1)
      have e : specOf k1 S.val [] = specOf k2 S.val [] := by
        simp only [specOf, k2a, k2n, k2c, channelsOf, k2sh, k1a, k1n]
      rw [e, spec_eq] at this; exact this
  refine ⟨S, hS0, adm, k2a, k2n, k2t, k2p, k2i, k2nm, k2af, k2src, k2snk, spec_eq, ?_⟩
  intro hnarrow hsq
  refine ⟨by rw [k2t]; exact hS0, by rw [k2n]; exact hsmall, ?_, ?_, ?_, hnarrow, ?_, ?_, by rw [k2n]; exact hsq⟩
  · have := congrArg List.length k2src
    simp [ulist] at this
    show k2.sources.val.length = _
    rw [this, ranks.1, k2n]
  · intro ring hring
    rw [chans] at hring
    simp only [List.mem_map] at hring
    obtain ⟨r, hr, rfl⟩ := hring
    obtain ⟨cs, hcs⟩ : ∃ cs, d.channels = some cs := by
      cases hdc : d.channels with
      | none => simp [hdc] at hr
      | some cs => exact ⟨cs, rfl⟩
    rw [hcs] at hr
    have := (adm.channels cs hcs).2.2.2 r hr
    rw [k2n, ← ranks.1]
    exact rankOrder_orders _ _ ranks.2.1 this
  · intro hne
    have hc : d.channels ≠ none := by
      intro hn0; apply hne; rw [chans, hn0]; rfl
    obtain ⟨cs, hcs⟩ : ∃ cs, d.channels = some cs := by
      cases hdc : d.channels with
      | none => exact absurd hdc hc
      | some cs => exact ⟨cs, rfl⟩
    have := (adm.channels cs hcs).1
    rw [k2a]; simpa [d, declOf, Algorithm.ring] using this
  · intro _ h1
    rw [spec_eq]; exact adm.message (by simpa [d, declOf, k2n] using h1)
  · intro hsr
    rw [k2n]; rw [k2a] at hsr
    exact (adm.count.2.2 (by show algOf a = .sendRecv; rw [hsr]; rfl))

end CollectiveProof
