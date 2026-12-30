import Proof.Collective.FlowSpec
import Proof.Collective.Plan

/-! The canonical-order check (`identities::unordered`), stage predecessors as flow identities
(`identities::resolve`) and the collective stage record (`identities::record`), against
`FlowSpec.Canonical` and `FlowSpec.Stored`. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints

private theorem u32max_usize' : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  · simp [core.num.U32.MAX]; decide
  · cases System.Platform.numBits_eq <;> simp_all [core.num.U32.MAX, UScalar.max] <;> decide

/-! ## The canonical order -/

theorem unordered_loop_spec {O κ : Type} (OI : scenario.compile.identities.Order O) (o : O)
    (keys : List κ) (klt : κ → κ → Bool)
    (hcount : ∃ c : Usize, OI.count o = ok c ∧ c.val = keys.length)
    (hbelow : ∀ (a b : Usize) (ha : a.val < keys.length) (hb : b.val < keys.length),
      OI.below o a b = ok (klt keys[a.val] keys[b.val])) :
    ∀ index : Usize, 1 ≤ index.val →
      (∀ i (h : i + 1 < index.val) (h' : i + 1 < keys.length), klt keys[i] keys[i + 1] = true) →
      ∃ r, scenario.compile.identities.unordered_loop OI o index = ok r ∧
        (r = none ↔ FlowSpec.Canonical (fun x y => klt x y = true) keys) := by
  intro index h1 hpre
  rw [scenario.compile.identities.unordered_loop.eq_def]
  obtain ⟨c, hc, cv⟩ := hcount
  simp only [hc, bind_ok]
  by_cases hl : index < c
  · have hl' : index.val < keys.length := by rw [← cv]; scalar_tac
    simp only [hl, ite_true]
    obtain ⟨p, hp, pv⟩ := success (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
    have pe : p.val = index.val - 1 := by simp at pv; exact pv.1
    simp only [hp, bind_ok, hbelow p index (by omega) hl']
    by_cases hb : klt keys[p.val] keys[index.val] = true
    · obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := c.hmax; scalar_tac))
      simp only [hb, ite_true, hi1, bind_ok]
      apply unordered_loop_spec OI o keys klt ⟨c, hc, cv⟩ hbelow i1 (by simp at i1v; omega)
      intro i h h'
      have i1e : i1.val = index.val + 1 := by simpa using i1v
      rcases Nat.lt_or_ge (i + 1) index.val with hlt | hge
      · exact hpre i hlt h'
      · have hi : i = p.val := by omega
        subst hi
        have : p.val + 1 = index.val := by omega
        simp only [this]; exact hb
    · have hbf : klt keys[p.val] keys[index.val] = false := by simpa using hb
      simp only [hbf, Bool.false_eq_true, ite_false]
      refine ⟨_, rfl, ?_⟩
      constructor
      · intro e; cases e
      · intro hc'
        have := hc' p.val (by omega)
        have e : p.val + 1 = index.val := by omega
        simp only [e] at this
        rw [this] at hbf; cases hbf
  · simp only [hl, ite_false]
    refine ⟨_, rfl, ?_⟩
    have hend : keys.length ≤ index.val := by rw [← cv]; scalar_tac
    simp only [true_iff]
    intro i h
    exact hpre i (by omega) h
termination_by index => keys.length - index.val
decreasing_by all_goals (simp_wf; simp at i1v; omega)

/-- **The canonical order.** `unordered` finds no flow out of order exactly when every key is
below the next (`FlowSpec.Canonical`), so that flow `i` has identity `i`. -/
theorem unordered_spec {O κ : Type} (OI : scenario.compile.identities.Order O) (o : O)
    (keys : List κ) (klt : κ → κ → Bool)
    (hcount : ∃ c : Usize, OI.count o = ok c ∧ c.val = keys.length)
    (hbelow : ∀ (a b : Usize) (ha : a.val < keys.length) (hb : b.val < keys.length),
      OI.below o a b = ok (klt keys[a.val] keys[b.val])) :
    ∃ r, scenario.compile.identities.unordered OI o = ok r ∧
      (r = none ↔ FlowSpec.Canonical (fun x y => klt x y = true) keys) := by
  unfold scenario.compile.identities.unordered
  exact unordered_loop_spec OI o keys klt hcount hbelow 1#usize (by simp)
    (fun i h => absurd h (by simp))

/-! ## Stage joins -/

/-- The flow identities' contract (`binary_search_by`, `sort_unstable` with `dedup`,
`Vec::extend`): `id` returns the model identity of every key it is asked for (`known`, the
lowered flows' keys), `ascending` the distinct identities in ascending order, `append` the
concatenation when its length fits the address space. -/
structure IdsOk {T : Type} (II : scenario.compile.identities.Ids T) (ids : T)
    (known : scenario.compile.StageKey → Prop) (idf : scenario.compile.StageKey → Nat) : Prop where
  id : ∀ k, known k → ∃ f : U64, II.id ids k = ok f ∧ f.val = idf k
  ascending : ∀ v : alloc.vec.Vec days_executor.event.FlowId, ∃ w, II.ascending ids v = ok w ∧
    FlowSpec.Ascending (v.val.map (·.val)) (w.val.map (·.val))
  append : ∀ joins run : alloc.vec.Vec days_executor.event.FlowId,
    joins.val.length + run.val.length ≤ Usize.max → ∃ j',
    II.append ids joins run = ok j' ∧ j'.val = joins.val ++ run.val

/-- The keys a stage's predecessors of one kind name. -/
def predKeys : scenario.compile.PredecessorKeys → List scenario.compile.StageKey
  | .None => []
  | .One k => [k]
  | .Many ks => ks.val

/-- The image form as the specification states it. -/
def predOf : days_executor.image.StagePredecessors → FlowSpec.Pred
  | .None => .none
  | .One f => .one f.val
  | .Join first count => .join first.val count.val

/-- Identities of a vector of flow identities. -/
def fvals (v : List days_executor.event.FlowId) : List Nat := v.map (fun f : U64 => f.val)

theorem vec_index_any {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]'h) := by
  simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize, alloc.vec.Vec.val,
    List.getElem?_eq_getElem (show i.val < v.slice.val.length from h)]

theorem resolve_loop_spec {T : Type} (II : scenario.compile.identities.Ids T) (ids : T)
    {known : scenario.compile.StageKey → Prop} {idf : scenario.compile.StageKey → Nat}
    (hI : IdsOk II ids known idf) (keys : alloc.vec.Vec scenario.compile.StageKey)
    (hk : ∀ k ∈ keys.val, known k) :
    ∀ (index : Usize) (flows : alloc.vec.Vec days_executor.event.FlowId),
      index.val ≤ keys.val.length → fvals flows.val = (keys.val.take index.val).map idf →
      ∃ out, scenario.compile.identities.resolve_loop II ids keys flows index = ok out ∧
        fvals out.val = keys.val.map idf := by
  intro index flows hle hf
  rw [scenario.compile.identities.resolve_loop.eq_def]
  by_cases hl : index < alloc.vec.Vec.len keys
  · have hl' : index.val < keys.val.length := by simpa using hl
    simp only [hl, ite_true, vec_index_any keys index hl', bind_ok]
    obtain ⟨f, hfx, fv⟩ := hI.id _ (hk _ (List.getElem_mem hl'))
    have flen : flows.val.length = index.val := by
      have := congrArg List.length hf; simp [fvals] at this; omega
    obtain ⟨fl1, hp, pv⟩ := success (alloc.vec.Vec.push_spec flows f (by
      have := keys.property; scalar_tac))
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := keys.property; scalar_tac))
    simp only [hfx, hp, hi1, bind_ok]
    apply resolve_loop_spec II ids hI keys hk i1 fl1 (by simp at i1v; omega)
    rw [pv, show i1.val = index.val + 1 by simpa using i1v, List.take_add_one,
      List.getElem?_eq_getElem hl']
    simp only [fvals] at hf ⊢
    rw [List.map_append, List.map_append, hf]; simp [fv]
  · have : keys.val.length ≤ index.val := by simp at hl; omega
    simp only [hl, ite_false]
    refine ⟨flows, rfl, ?_⟩
    rw [hf, List.take_of_length_le this]
termination_by index => keys.val.length - index.val
decreasing_by all_goals (simp_wf; simp at i1v; omega)

/-- **Stage joins.** `resolve` stores a stage's predecessors of one kind as the specification
says (`FlowSpec.Stored`): nothing, the one distinct flow, or the distinct flows ascending,
appended to the join table as one run. It refuses only a join table or a join of more than
`u32::MAX` entries. -/
theorem resolve_spec {T : Type} (II : scenario.compile.identities.Ids T) (ids : T)
    {known : scenario.compile.StageKey → Prop} {idf : scenario.compile.StageKey → Nat}
    (hI : IdsOk II ids known idf) (keys : scenario.compile.PredecessorKeys)
    (hk : ∀ k ∈ predKeys keys, known k) (hmany : ∀ ks, keys = .Many ks → ks.val ≠ [])
    (joins : alloc.vec.Vec days_executor.event.FlowId)
    (room : joins.val.length + (predKeys keys).length ≤ Usize.max) :
    ∃ r joins', scenario.compile.identities.resolve II ids keys joins = ok (r, joins') ∧
      (∀ p, r = .Ok p →
        FlowSpec.Stored ((predKeys keys).map idf) (fvals joins.val) (predOf p) (fvals joins'.val)) ∧
      (joins.val.length ≤ U32.max → (predKeys keys).length ≤ U32.max → ∃ p, r = .Ok p) := by
  unfold scenario.compile.identities.resolve
  cases keys with
  | None =>
    refine ⟨_, _, rfl, ?_, fun _ _ => ⟨_, rfl⟩⟩
    intro p hp; cases hp
    exact ⟨[], ⟨by simp, by simp [predKeys]⟩, rfl, rfl⟩
  | One k =>
    obtain ⟨f, hfx, fv⟩ := hI.id k (hk k (by simp [predKeys]))
    simp only [hfx, bind_ok]
    refine ⟨_, _, rfl, ?_, fun _ _ => ⟨_, rfl⟩⟩
    intro p hp; cases hp
    exact ⟨[f.val], ⟨by simp, by simp [predKeys, fv]⟩, rfl, rfl⟩
  | Many ks =>
    have hne := hmany ks rfl
    obtain ⟨fl, hfl, flv⟩ := resolve_loop_spec II ids hI ks (fun k h => hk k (by simpa [predKeys]))
      0#usize (alloc.vec.Vec.with_capacity _ (alloc.vec.Vec.len ks)) (by simp)
      (by simp [fvals, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
    obtain ⟨w, hw, wv⟩ := hI.ascending fl
    simp only [hfl, hw, bind_ok, lift, u32max_usize']
    have flv' : fl.val.map (fun f : U64 => f.val) = ks.val.map idf := flv
    rw [flv'] at wv
    have wle : w.val.length ≤ ks.val.length := by
      have nd : (w.val.map (·.val)).Nodup := wv.1.imp (fun h => Nat.ne_of_lt h)
      have sub : (w.val.map (·.val)) ⊆ ks.val.map idf := fun x hx => (wv.2 x).mp hx
      simpa using nd.length_le_of_subset sub
    have wne : w.val ≠ [] := by
      intro e
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ks.val hne
      have := (wv.2 (idf x)).mpr (List.mem_map_of_mem hx)
      simp [e] at this
    by_cases ht : alloc.vec.Vec.len joins > UScalar.cast .Usize core.num.U32.MAX
    · simp only [ht, ite_true]
      refine ⟨_, _, rfl, fun p hp => by simp at hp, fun h1 _ => ?_⟩
      exfalso
      have : (alloc.vec.Vec.len joins).val > 4294967295 := by
        have := u32max_usize'; scalar_tac
      simp at this; rw [U32.max_eq] at h1; omega
    · simp only [ht, ite_false]
      have jl : joins.val.length ≤ 4294967295 := by
        have := u32max_usize'; simp at ht; scalar_tac
      by_cases hj : alloc.vec.Vec.len w > UScalar.cast .Usize core.num.U32.MAX
      · simp only [hj, ite_true]
        refine ⟨_, _, rfl, fun p hp => by simp at hp, fun _ h2 => ?_⟩
        exfalso
        have wl : w.val.length > 4294967295 := by
          have := u32max_usize'; scalar_tac
        simp only [predKeys] at h2; rw [U32.max_eq] at h2; omega
      · simp only [hj, ite_false]
        have wl : w.val.length ≤ 4294967295 := by
          have := u32max_usize'; simp at hj; scalar_tac
        have c1 : (UScalar.cast .U32 (alloc.vec.Vec.len joins)).val = joins.val.length := by
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp <;> scalar_tac
        have c2 : (UScalar.cast .U32 (alloc.vec.Vec.len w)).val = w.val.length := by
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp <;> scalar_tac
        by_cases h1 : UScalar.cast .U32 (alloc.vec.Vec.len w) = 1#u32
        · have wlen : w.val.length = 1 := by rw [← c2, h1]; rfl
          simp only [h1, ite_true, vec_index_any w 0#usize (by simp; omega), bind_ok]
          refine ⟨_, _, rfl, ?_, fun _ _ => ⟨_, rfl⟩⟩
          intro p hp
          simp only [core.result.Result.Ok.injEq] at hp
          subst hp
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp wlen
          refine ⟨[x.val], by simpa [predKeys, hx] using wv, ?_, rfl⟩
          simp [predOf, hx]
        · simp only [h1, ite_false]
          obtain ⟨j', hj', jv⟩ := hI.append joins w
            (by simp only [predKeys] at room; omega)
          simp only [hj', bind_ok]
          refine ⟨_, _, rfl, ?_, fun _ _ => ⟨_, rfl⟩⟩
          intro p hp
          simp only [core.result.Result.Ok.injEq] at hp
          subst hp
          have w2 : 2 ≤ w.val.length := by
            have : w.val.length ≠ 1 := fun e => h1 (by
              apply UScalar.eq_of_val_eq; rw [c2, e]; rfl)
            have : w.val.length ≠ 0 := fun e => wne (List.eq_nil_of_length_eq_zero e)
            omega
          have asc : FlowSpec.Ascending ((predKeys (.Many ks)).map idf) (fvals w.val) := by
            simpa [fvals, predKeys] using wv
          refine ⟨fvals w.val, asc, ?_⟩
          obtain ⟨a, b, rest, hw2⟩ : ∃ a b rest, fvals w.val = a :: b :: rest := by
            match h : fvals w.val with
            | [] =>
              have h3 := congrArg List.length h
              simp only [fvals, List.length_map, List.length_nil] at h3; omega
            | [_] =>
              have h3 := congrArg List.length h
              simp only [fvals, List.length_map, List.length_singleton] at h3; omega
            | a :: b :: rest => exact ⟨a, b, rest, rfl⟩
          rw [hw2]
          have wlen2 : (fvals w.val).length = w.val.length := by simp [fvals]
          refine ⟨?_, ?_⟩
          · simp only [predOf]
            refine congrArg₂ FlowSpec.Pred.join ?_ ?_
            · rw [c1]; simp [fvals]
            · rw [c2, ← wlen2, hw2]
          · rw [jv, ← hw2]; simp [fvals]

/-- Deduplication and the inline representations can only reduce storage. -/
theorem stored_length {xs a b : List Nat} {p : FlowSpec.Pred} (h : FlowSpec.Stored xs a p b) :
    b.length ≤ a.length + xs.length := by
  obtain ⟨ys, ⟨ord, same⟩, hp⟩ := h
  have nd : ys.Nodup := ord.imp (fun h => Nat.ne_of_lt h)
  have le := nd.length_le_of_subset
    (show ys ⊆ xs from fun x hx => (same x).mp hx)
  match ys with
  | [] => rw [hp.2]; omega
  | [_] => rw [hp.2]; omega
  | _ :: _ :: _ => rw [hp.2, List.length_append]; omega

/-- **The collective stage record.** `record` copies a stage's identity fields and resolves its
local, then its inbound predecessors (`resolve_spec`), threading the join table. -/
theorem record_spec {T : Type} (II : scenario.compile.identities.Ids T) (ids : T)
    {known : scenario.compile.StageKey → Prop} {idf : scenario.compile.StageKey → Nat}
    (hI : IdsOk II ids known idf) (stage : scenario.compile.CollectiveStageInput)
    (task : Option days_executor.image.RendezvousStage)
    (hk : ∀ k ∈ predKeys stage.local ++ predKeys stage.inbound, known k)
    (hmany : ∀ ks, stage.local = .Many ks ∨ stage.inbound = .Many ks → ks.val ≠ [])
    (joins : alloc.vec.Vec days_executor.event.FlowId)
    (room : joins.val.length + (predKeys stage.local).length + (predKeys stage.inbound).length ≤
      Usize.max) :
    ∃ r joins', scenario.compile.identities.record II ids stage task joins = ok (r, joins') ∧
      ∀ ident deps, r = .Ok (ident, deps) →
        ident.rendezvous = task ∧
        ident.collective_id = stage.collective_id ∧ ident.algorithm = stage.algorithm ∧
        ident.channel = stage.position.channel ∧ ident.group_size = stage.group_size ∧
        ident.declared_total_bytes = stage.declared_total_bytes ∧
        ident.rank = stage.position.rank ∧ ident.phase = stage.position.phase ∧
        ident.step = stage.position.step ∧ ident.chunk_policy = stage.chunk_policy ∧
        ident.channel_policy = stage.channel_policy ∧
        ident.chunk_offset_bytes = stage.chunk_offset_bytes ∧ ident.chunk_bytes = stage.chunk_bytes ∧
        deps.inbound_predecessor_bytes = stage.inbound_predecessor_bytes ∧
        deps.inbound_bytes_received.val = 0 ∧ deps.local_completed.val = 0 ∧
        ∃ mid, FlowSpec.Stored ((predKeys stage.local).map idf) (fvals joins.val)
            (predOf deps.local) mid ∧
          FlowSpec.Stored ((predKeys stage.inbound).map idf) mid (predOf deps.inbound)
            (fvals joins'.val) := by
  unfold scenario.compile.identities.record
  obtain ⟨r1, j1, h1, v1, -⟩ := resolve_spec II ids hI stage.local
    (fun k h => hk k (List.mem_append_left _ h)) (fun ks e => hmany ks (Or.inl e)) joins (by omega)
  simp only [h1, bind_ok, uncurry_apply_pair]
  cases r1 with
  | Err u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from]
    refine ⟨.Err u, j1, by simp, ?_⟩
    intro ident deps h; simp at h
  | Ok p1 =>
    have len := stored_length (v1 p1 rfl)
    simp only [fvals, List.length_map] at len
    obtain ⟨r2, j2, h2, v2, -⟩ := resolve_spec II ids hI stage.inbound
      (fun k h => hk k (List.mem_append_right _ h)) (fun ks e => hmany ks (Or.inr e)) j1 (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, h2, uncurry_apply_pair]
    cases r2 with
    | Err u =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from]
      refine ⟨.Err u, j2, by simp, ?_⟩
      intro ident deps h; simp at h
    | Ok p2 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      refine ⟨_, _, rfl, ?_⟩
      intro ident deps h
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fvals j1.val, v1 p1 rfl, v2 p2 rfl⟩

end CollectiveProof
