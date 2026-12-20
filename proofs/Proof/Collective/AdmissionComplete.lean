import Proof.Collective.Admission

/-! The converse of `admission_refines`: admission accepts every declaration that meets the
documented rules, given library calls that answer. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec AdmissionSpec

/-- What admission's library calls answer, for the converse: each call returns; sorting returns
the ascending permutation; the seeded wrapper accepts what the Seeded row's admission accepts; the
host queries answer for the configured hosts `H`. -/
structure ToolsAnswer {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) : Prop where
  sorted : ∀ s, ∃ v, TI.sorted tools s = ok v ∧ (ulist v.val).Perm (ulist s.val) ∧
    (ulist v.val).Pairwise (· ≤ ·)
  seeded : ∀ sd n t, SeededSpec.admission (paramsOf sd) n.val t.val = none →
    TI.seeded tools sd n t = ok (.Ok ())
  host_count : ∃ c, TI.host_count tools = ok c ∧ c.val = H.length
  hosts : ∃ v, TI.hosts tools = ok v ∧ ulist v.val = H
  is_host : ∀ h, ∃ b, TI.is_host tools h = ok b ∧ (b = true ↔ h.val ∈ H)
  distinct : ∀ s, ∃ b, TI.distinct tools s = ok b ∧ (b = true ↔ (ulist s.val).Nodup)

theorem u64_rmax (x : U64) : x.val ≤ U64.rMax := by
  have := x.hBounds; simp [U64.rMax, UScalarTy.numBits] at *; omega

theorem count_ok (a : days_executor.image.CollectiveAlgorithm) (fc : U64) (h1 : 1 ≤ fc.val)
    (h2 : algOf a = .allReduce → 2 ≤ fc.val) (h3 : algOf a = .sendRecv → fc.val = 2) :
    scenario.compile.admission.count a fc = ok (.Ok ()) := by
  unfold scenario.compile.admission.count
  have := u64_rmax fc
  cases a <;> simp [algOf] at h2 h3 <;> simp <;> split <;> simp_all <;> scalar_tac

theorem listed_ok (o : Option (Slice U64)) (h : listOf o ≠ some []) :
    ∃ v, scenario.compile.admission.listed o = ok (.Ok v) ∧ v.val = (o.map (·.val)).getD [] := by
  unfold scenario.compile.admission.listed
  cases o with
  | none => exact ⟨Array.to_slice (Std.Array.empty U64), by simp [lift],
      by simp [Array.to_slice, Std.Array.empty]⟩
  | some s =>
    have : ¬ s.val = [] := by intro e; apply h; simp [listOf, e, ulist]
    refine ⟨s, ?_, rfl⟩
    simp [core.slice.Slice.is_empty, Slice.length, this]

theorem lists_ok (a : days_executor.image.CollectiveAlgorithm) (fc : U64) (src snk : Slice U64)
    (hc : Bool) (hsmall : fc.val ≤ 2 ^ 31)
    (lo : (algOf a).ring = false → snk.val = [] ∧ (algOf a = .sendRecv → src.val.length = 2) ∧
      (src.val ≠ [] → src.val.length = fc.val))
    (lc : (algOf a).ring = true → hc = true → src.val.length = fc.val ∧ snk.val = [])
    (lr : (algOf a).ring = true → hc = false → (src.val = [] ↔ snk.val = []) ∧
      (src.val ≠ [] → src.val.length = fc.val ∧ snk.val.length = fc.val)) :
    scenario.compile.admission.lists a fc (src, snk) hc = ok (.Ok ()) := by
  have cast := usize_of_small fc hsmall
  unfold scenario.compile.admission.lists
  simp only [lift, bind_tc_ok, is_ring_eq, core.slice.Slice.is_empty]
  cases a <;> simp only [algOf, Algorithm.ring, Algorithm.phases, List.isEmpty_cons,
    List.isEmpty_nil, Bool.not_false, Bool.not_true] at lo lc lr ⊢
  all_goals (cases hc <;> simp_all [Slice.len] <;> (try split_ifs) <;> (try simp_all) <;>
    (try (intro hne; have := lo.2.2 hne; omega)) <;> omega)

theorem ring_order_loop_ok (src snk : Slice U64) (h0 : 0 < src.val.length)
    (hlen : snk.val.length = src.val.length)
    (h : ∀ r (hr : r < src.val.length),
      snk.val[r]'(by omega) = src.val[(r + 1) % src.val.length]'(Nat.mod_lt _ h0)) :
    ∀ (rank : Usize), rank.val ≤ src.val.length →
      scenario.compile.admission.ring_order_loop src snk rank = ok (.Ok ()) := by
  intro rank hle
  rw [scenario.compile.admission.ring_order_loop.eq_def]
  by_cases hl : rank < Slice.len src
  · have hl' : rank.val < src.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec snk rank (by simp [Slice.length]; omega))
    obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := rank) (y := 1#usize) (by
      have := src.property; scalar_tac))
    have i2v' : i2.val = rank.val + 1 := by rw [i2v]; rfl
    obtain ⟨m, hm, mv⟩ := success (Usize.rem_spec (y := Slice.len src) i2 (by
      simp [Slice.len]; exact List.ne_nil_of_length_pos h0))
    have mv' : m.val = (rank.val + 1) % src.val.length := by rw [mv, i2v']; simp [Slice.len]
    have mlt : m.val < src.val.length := by rw [mv']; exact Nat.mod_lt _ h0
    obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec src m mlt)
    have eq : x = y := by
      rw [xv, yv]; have := h rank.val hl'; simp only [mv']; exact this
    have rest := ring_order_loop_ok src snk h0 hlen h i2 (by omega)
    simp [hl, hx, hi2, hm, hy, eq, rest]
  · simp [hl]
termination_by rank => src.val.length - rank.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem endpoints_ok (a : days_executor.image.CollectiveAlgorithm) (fc : U64)
    (sources sinks : Option (Slice U64)) (hc : Bool) (hsmall : fc.val ≤ 2 ^ 31)
    (E : EndpointFacts a fc (listOf sources) (listOf sinks) hc) :
    scenario.compile.admission.endpoints a fc sources sinks hc = ok (.Ok ()) := by
  obtain ⟨sv, hsv, svv⟩ := listed_ok sources E.nonempty.1
  obtain ⟨kv, hkv, kvv⟩ := listed_ok sinks E.nonempty.2
  have ne1 := E.nonempty.1
  have ne2 := E.nonempty.2
  have es : listOf sources = (if sv.val = [] then none else some (ulist sv.val)) := by
    cases sources <;> simp_all [listOf, ulist]
  have ek : listOf sinks = (if kv.val = [] then none else some (ulist kv.val)) := by
    cases sinks <;> simp_all [listOf, ulist]
  have lsv : ∀ s, listOf sources = some s → sv.val ≠ [] ∧ ulist sv.val = s := by
    intro s hs; rw [es] at hs; split at hs <;> simp_all
  have hlists : scenario.compile.admission.lists a fc (sv, kv) hc = ok (.Ok ()) := by
    apply lists_ok a fc sv kv hc hsmall
    · intro hr
      obtain ⟨k0, s2, sn⟩ := E.other hr
      refine ⟨by rw [ek] at k0; split at k0 <;> simp_all, fun hsr => ?_, fun hne => ?_⟩
      · have := s2 hsr; rw [es] at this; split at this <;> simp_all [ulist]
      · have := sn (ulist sv.val) (by rw [es]; simp [hne]); simpa [ulist] using this
    · intro hr hct
      obtain ⟨l1, k0⟩ := E.channels hr hct
      refine ⟨?_, by rw [ek] at k0; split at k0 <;> simp_all⟩
      have := E.count.1
      rw [es] at l1; split at l1
      · simp at l1; omega
      · simpa [ulist] using l1
    · intro hr hcf
      obtain ⟨iff, lens⟩ := E.rings hr hcf
      refine ⟨by rw [es, ek] at iff; split at iff <;> split at iff <;> simp_all, fun hne => ?_⟩
      obtain ⟨l1, l2⟩ := lens (ulist sv.val) (by rw [es]; simp [hne])
      refine ⟨by simpa [ulist] using l1, ?_⟩
      rw [ek] at l2; split at l2
      · simp at l2
      · simp at l2; have := congrArg List.length l2
        simp [ulist, ringNext] at this l1 ⊢; omega
  have hn := E.count.1
  have hring : (algOf a).ring = true → hc = false → sv.val ≠ [] →
      scenario.compile.admission.ring_order sv kv = ok (.Ok ()) := by
    intro hr hcf hne
    obtain ⟨-, lens⟩ := E.rings hr hcf
    obtain ⟨l1, l2⟩ := lens (ulist sv.val) (by rw [es]; simp [hne])
    have h0 : 0 < sv.val.length := List.length_pos_of_ne_nil hne
    rw [ek] at l2
    have hk : ulist kv.val = ringNext (ulist sv.val) := by split at l2 <;> simp_all
    have hlen : kv.val.length = sv.val.length := by
      have := congrArg List.length hk; simp [ulist, ringNext] at this; omega
    apply ring_order_loop_ok sv kv h0 hlen ?_ 0#usize (by simp)
    intro r hr
    have := congrArg (fun l => l[r]?) hk
    rw [List.getElem?_eq_getElem (by simp [ulist]; omega),
      List.getElem?_eq_getElem (by simp [ringNext, ulist]; omega)] at this
    simp only [Option.some.injEq] at this
    rw [ringNext_getElem (ulist sv.val) r (by simp [ulist]; omega) (by simp [ulist]; omega)] at this
    simp [ulist] at this
    exact UScalar.eq_of_val_eq this
  unfold scenario.compile.admission.endpoints
  simp only [count_ok a fc hn E.count.2.1 E.count.2.2, hsv, hkv, hlists,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, is_ring_eq, core.slice.Slice.is_empty]
  cases hr : (algOf a).ring <;> cases hc <;> simp
  by_cases hne : sv.val = []
  · simp [Slice.length, hne]
  · have : ¬ sv.length = 0 := by simpa [Slice.length] using hne
    simp [this, hring hr rfl hne]

theorem key_ok (a : days_executor.image.CollectiveAlgorithm) (fc : U64)
    (src snk : alloc.vec.Vec U64) (p : U8) (t : scenario.compile.TrafficKey) (S : U64)
    (hS : t.termination = .Bytes S) (hAR : algOf a = .allReduce → fc.val ≤ S.val) :
    scenario.compile.admission.key (a, fc) (src, snk) p t =
      ok (.Ok ⟨0#u32, a, fc, src, snk, p, t, none, none, none, .EqualRemainderLast⟩) := by
  unfold scenario.compile.admission.key
  cases a <;> simp [hS, algOf] at hAR ⊢
  exact hAR

theorem policy_ok (a : days_executor.image.CollectiveAlgorithm)
    (c : Option scenario.compile.admission.DeclaredChunk)
    (h1 : c.map declaredOf = some .equalRemainderLast → (algOf a).ring)
    (h2 : c.map declaredOf = some .uniformFloor → algOf a ≠ .sendRecv)
    (h3 : c.map declaredOf ≠ some .other) :
    ∃ p, scenario.compile.admission.policy a c = ok (.Ok p) ∧
      chunkOf p = (match c.map declaredOf with
        | some .uniformFloor => .uniformFloor
        | some _ => .equalRemainderLast
        | none => if algOf a = .allToAll then .uniformFloor else .equalRemainderLast) := by
  unfold scenario.compile.admission.policy
  rw [is_ring_eq, bind_ok]
  cases c with
  | none => cases a <;> simp [chunkOf, algOf]
  | some c =>
    cases c <;> cases a <;> simp_all [algOf, declaredOf, chunkOf, Algorithm.ring, Algorithm.phases]

theorem same_loop_ok (a b : Slice U64) (h : a.val = b.val) :
    ∀ (index : Usize), index.val ≤ a.val.length →
      scenario.compile.admission.same_loop a b index = ok true := by
  intro index hle
  rw [scenario.compile.admission.same_loop.eq_def]
  by_cases hl : index < Slice.len a
  · have hl' : index.val < a.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec a index hl')
    obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec b index (by
      simp [Slice.length, ← h]; omega))
    have e : x = y := by rw [xv, yv]; simp [h]
    obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := a.property; scalar_tac))
    have i2v' : i2.val = index.val + 1 := by rw [i2v]; rfl
    have rest := same_loop_ok a b h i2 (by omega)
    simp only [hl, ite_true, hx, hy, e, hi2, rest, bind_ok]
    simp
  · simp only [hl, ite_false]
termination_by index => a.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem same_ok (a b : Slice U64) (h : a.val = b.val) :
    scenario.compile.admission.same a b = ok true := by
  unfold scenario.compile.admission.same
  have : Slice.len a = Slice.len b := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, h]
  simp [this, same_loop_ok a b h 0#usize (by simp)]

theorem ulist_inj {a b : List U64} (h : ulist a = ulist b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [ulist]
  | cons x xs ih =>
    cases b with
    | nil => simp [ulist] at h
    | cons y ys =>
      simp only [ulist, List.map_cons, List.cons.injEq] at h
      rw [UScalar.eq_of_val_eq h.1, ih h.2]

/-- Two ascending permutations of the same hosts are the same list. -/
theorem sorted_eq {u v a b : List U64} (hu : (ulist u).Perm (ulist a)) (hv : (ulist v).Perm (ulist b))
    (su : (ulist u).Pairwise (· ≤ ·)) (sv : (ulist v).Pairwise (· ≤ ·))
    (hab : (ulist a).Perm (ulist b)) : u = v := by
  apply ulist_inj
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2) su sv
    (hu.trans (hab.trans hv.symm))

theorem rank_orders_loop_ok {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsAnswer TI tools H) (src : Slice U64)
    (cs : Slice (alloc.vec.Vec U64)) (sorted : alloc.vec.Vec U64)
    (hsorted : (ulist sorted.val).Perm (ulist src.val)) (ssorted : (ulist sorted.val).Pairwise (· ≤ ·))
    (hs : src.val.length ≤ 2 ^ 31) (perms : ∀ c ∈ cs.val, (ulist c.val).Perm (ulist src.val)) :
    ∀ (ch : Usize) (rings : alloc.vec.Vec (alloc.vec.Vec U32)), ch.val ≤ cs.val.length →
      rings.val.length = ch.val →
      ∃ out, scenario.compile.admission.rank_orders_loop TI src cs tools sorted rings ch =
        ok (.Ok out) ∧ out.val.map ranksOf = rings.val.map ranksOf ++
          (cs.val.drop ch.val).map (fun c => rankOrder (ulist src.val) (ulist c.val)) := by
  intro ch rings hle hlen
  rw [scenario.compile.admission.rank_orders_loop.eq_def]
  by_cases hl : ch < Slice.len cs
  · have hl' : ch.val < cs.val.length := by simpa [Slice.len] using hl
    obtain ⟨ring, hr, rv⟩ := success (Slice.index_usize_spec cs ch hl')
    have rperm : (ulist ring.val).Perm (ulist src.val) := perms ring (by rw [rv]; simp)
    obtain ⟨v, hv, vperm, vsorted⟩ := hT.sorted (alloc.vec.Vec.deref ring)
    simp only [deref_val] at vperm
    have same_vals : (alloc.vec.Vec.deref v).val = (alloc.vec.Vec.deref sorted).val := by
      simp only [deref_val]
      exact sorted_eq vperm hsorted vsorted ssorted rperm
    obtain ⟨o, ho, ov⟩ := rank_order_spec src (alloc.vec.Vec.deref ring)
      (by simpa using mem_of_ulist_perm rperm) hs
    have room : rings.val.length < Usize.max := by
      have hcs : cs.val.length ≤ Usize.max := cs.property; omega
    obtain ⟨rings1, hp, pv⟩ := success (alloc.vec.Vec.push_spec rings o room)
    obtain ⟨c1, hc1, c1v⟩ := success (Usize.add_spec (x := ch) (y := 1#usize) (by
      have := cs.property; scalar_tac))
    have c1v' : c1.val = ch.val + 1 := by rw [c1v]; rfl
    obtain ⟨out, hout, outv⟩ := rank_orders_loop_ok TI tools H hT src cs sorted hsorted ssorted hs
      perms c1 rings1 (by omega) (by rw [pv]; simp; omega)
    refine ⟨out, ?_, ?_⟩
    · simp only [hl, ite_true, hr, hv, same_ok _ _ same_vals, ho, hp, hc1, hout, bind_ok]
    · rw [outv, pv, c1v', List.drop_eq_getElem_cons hl', ← rv]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append]
      rw [ov]; simp
  · have : ¬ ch.val < cs.val.length := by simpa [Slice.len] using hl
    refine ⟨rings, by simp [hl], by simp [List.drop_eq_nil_of_le (by omega : cs.val.length ≤ ch.val)]⟩
termination_by ch => cs.val.length - ch.val
decreasing_by all_goals (simp_wf; omega)

theorem attach_channels_ok {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsAnswer TI tools H) (key : scenario.compile.CollectiveKey)
    (cs : alloc.vec.Vec (alloc.vec.Vec U64)) (hshape : key.shape = none)
    (hs : key.sources.val.length ≤ 2 ^ 31) (hr : (algOf key.algorithm).ring = true)
    (hk : key.sinks.val = []) (hsrc : key.sources.val ≠ []) (hcs : cs.val ≠ [])
    (perms : ∀ c ∈ cs.val, (ulist c.val).Perm (ulist key.sources.val))
    (several : 1 < cs.val.length → key.chunk = .UniformFloor) :
    ∃ rings, scenario.compile.admission.attach_channels TI key cs tools =
        ok (.Ok (), { key with shape := some ⟨rings, none⟩ }) ∧
      rings.val.map ranksOf = cs.val.map (fun c => rankOrder (ulist key.sources.val) (ulist c.val)) := by
  obtain ⟨sorted, hsd, sperm, ssorted⟩ := hT.sorted (alloc.vec.Vec.deref key.sources)
  simp only [deref_val] at sperm
  obtain ⟨out, hout, outv⟩ := rank_orders_loop_ok TI tools H hT (alloc.vec.Vec.deref key.sources)
    (alloc.vec.Vec.deref cs) sorted (by simpa using sperm) ssorted (by simpa using hs)
    (by simpa using perms) 0#usize (alloc.vec.Vec.with_capacity _ (Slice.len (alloc.vec.Vec.deref cs)))
    (by simp) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  have hro : scenario.compile.admission.rank_orders TI (alloc.vec.Vec.deref key.sources)
      (alloc.vec.Vec.deref cs) tools = ok (.Ok out) := by
    simp [scenario.compile.admission.rank_orders, hsd, hout]
  have outlen : out.val.length = cs.val.length := by
    have := congrArg List.length outv; simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] using this
  refine ⟨out, ?_, by rw [outv]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]⟩
  have hk' : key.sinks.length = 0 := by simp [alloc.vec.Vec.length, hk]
  have hsrc' : ¬ key.sources.length = 0 := by simpa [alloc.vec.Vec.length] using hsrc
  have hcs' : ¬ cs.length = 0 := by simpa [alloc.vec.Vec.length] using hcs
  unfold scenario.compile.admission.attach_channels
  simp only [is_ring_eq, hr, bind_ok, ite_true, alloc.vec.Vec.is_empty, hk', decide_true, hsrc',
    decide_false, Bool.false_eq_true, ite_false, hcs', hro, core.result.Result.Insts.CoreOpsTry.branch]
  by_cases hgt : 1 < cs.val.length
  · have hgt' : alloc.vec.Vec.len out > 1#usize := by
      have : (alloc.vec.Vec.len out).val = cs.val.length := by simp [alloc.vec.Vec.len, outlen]
      scalar_tac
    have huf := several hgt
    simp [hgt', huf, hshape]
  · have hgt' : ¬ alloc.vec.Vec.len out > 1#usize := by
      have : (alloc.vec.Vec.len out).val = cs.val.length := by simp [alloc.vec.Vec.len, outlen]
      scalar_tac
    simp [hgt', hshape]

theorem attach_seeded_ok {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsAnswer TI tools H) (key : scenario.compile.CollectiveKey)
    (sd : days_executor.seeded_matrix.SeededAllToAll) (S : U64) (hshape : key.shape = none)
    (hS : key.traffic.termination = .Bytes S) (ha : algOf key.algorithm = .allToAll)
    (hadm : SeededSpec.admission (paramsOf sd) key.flow_count.val S.val = none) :
    scenario.compile.admission.attach_seeded TI key sd tools =
      ok (.Ok (), { key with shape := some ⟨alloc.vec.Vec.new _, some sd⟩, chunk := .Seeded }) := by
  have hs := hT.seeded sd key.flow_count S hadm
  have ha' : key.algorithm = .AllToAll := by cases h : key.algorithm <;> simp_all [algOf]
  unfold scenario.compile.admission.attach_seeded
  simp [ha', scenario.compile.stages.total_bytes, hS, hs, hshape]

theorem foreign_loop_ok {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsAnswer TI tools H) (hosts : Slice U64)
    (hin : ∀ x ∈ hosts.val, x.val ∈ H) :
    ∀ (index : Usize), index.val ≤ hosts.val.length →
      scenario.compile.admission.foreign_loop TI hosts tools index = ok none := by
  intro index hle
  rw [scenario.compile.admission.foreign_loop.eq_def]
  by_cases hl : index < Slice.len hosts
  · have hl' : index.val < hosts.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec hosts index hl')
    obtain ⟨b, hb, bv⟩ := hT.is_host x
    have bt : b = true := bv.mpr (hin x (by rw [xv]; simp))
    obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := hosts.property; scalar_tac))
    have i2v' : i2.val = index.val + 1 := by rw [i2v]; rfl
    have rest := foreign_loop_ok TI tools H hT hosts hin i2 (by omega)
    simp [hl, hx, hb, bt, hi2, rest]
  · simp [hl]
termination_by index => hosts.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem ascending_loop_total (hosts : Slice U64) :
    ∀ (index : Usize), 1 ≤ index.val →
      ∃ b, scenario.compile.admission.ascending_loop hosts index = ok b := by
  intro index h1
  rw [scenario.compile.admission.ascending_loop.eq_def]
  by_cases hl : index < Slice.len hosts
  · have hl' : index.val < hosts.val.length := by simpa [Slice.len] using hl
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.sub_spec (x := index) (y := 1#usize) (by simp; omega))
    obtain ⟨a, ha, av⟩ := success (Slice.index_usize_spec hosts i1 (by scalar_tac))
    obtain ⟨b, hb, bv⟩ := success (Slice.index_usize_spec hosts index hl')
    obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := hosts.property; scalar_tac))
    have i2v' : i2.val = index.val + 1 := by rw [i2v]; rfl
    obtain ⟨r, hr⟩ := ascending_loop_total hosts i2 (by omega)
    by_cases c : b.val ≤ a.val
    · exact ⟨false, by simp [hl, hi1, ha, hb, c, show ¬ a.val < b.val by omega]⟩
    · exact ⟨r, by simp [hl, hi1, ha, hb, show a.val < b.val by omega, hi2, hr]⟩
  · exact ⟨true, by simp [hl]⟩
termination_by index => hosts.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem participants_ok {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsAnswer TI tools H) (k : scenario.compile.CollectiveKey)
    (hempty : k.sources.val = [] → H.length = k.flow_count.val ∧ H ≠ [])
    (hdecl : k.sources.val ≠ [] → (∀ x ∈ k.sources.val, x.val ∈ H) ∧
      (∀ x ∈ k.sinks.val, x.val ∈ H) ∧ (ulist k.sources.val).Nodup) :
    ∃ k2, scenario.compile.admission.participants TI k tools = ok (.Ok (), k2) := by
  unfold scenario.compile.admission.participants
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  by_cases he : k.sources.val = []
  · have hl : k.sources.length = 0 := by simp [alloc.vec.Vec.length, he]
    obtain ⟨hH, hne⟩ := hempty he
    obtain ⟨c, hc, cv⟩ := hT.host_count
    have ceq : c = k.flow_count := UScalar.eq_of_val_eq (by rw [cv, hH])
    obtain ⟨v, hv, vv⟩ := hT.hosts
    simp only [hl, decide_true, ite_true, hc, bind_ok, ceq, bne_self_eq_false, Bool.false_eq_true,
      ite_false, hv, is_ring_eq]
    have h0 : 0 < (alloc.vec.Vec.deref v).val.length := by
      have : (ulist v.val).length = H.length := by rw [vv]
      simp [ulist] at this; simp; have := List.length_pos_of_ne_nil hne; omega
    obtain ⟨w, hw, -⟩ := ring_next_spec (alloc.vec.Vec.deref v) h0
    cases (algOf k.algorithm).ring <;> simp [hw]
  · have hl : ¬ k.sources.length = 0 := by simpa [alloc.vec.Vec.length] using he
    obtain ⟨fs, fk, nd⟩ := hdecl he
    simp only [hl, decide_false, Bool.false_eq_true, ite_false]
    have f1 := foreign_loop_ok TI tools H hT (alloc.vec.Vec.deref k.sources) (by simpa using fs)
      0#usize (by simp)
    have f2 := foreign_loop_ok TI tools H hT (alloc.vec.Vec.deref k.sinks) (by simpa using fk)
      0#usize (by simp)
    obtain ⟨b1, hb1⟩ := ascending_loop_total (alloc.vec.Vec.deref k.sources) 1#usize (by simp)
    obtain ⟨b2, hb2, b2v⟩ := hT.distinct (alloc.vec.Vec.deref k.sources)
    have b2t : b2 = true := b2v.mpr (by simpa using nd)
    cases b1 <;> simp [scenario.compile.admission.foreign, f1, f2,
      scenario.compile.admission.ascending, hb1, hb2, b2t]

/-- The policy the converse expects: seeded sizes, the declared one, or the default. -/
def declPolicy (a : days_executor.image.CollectiveAlgorithm)
    (chunk : Option scenario.compile.admission.DeclaredChunk) (seeded : Bool) : Chunk :=
  if seeded then .seeded else
  match chunk.map declaredOf with
  | some .uniformFloor => .uniformFloor
  | some _ => .equalRemainderLast
  | none => if algOf a = .allToAll then .uniformFloor else .equalRemainderLast

theorem chunkOf_uf {p : days_executor.image.CollectiveChunkPolicy} (h : chunkOf p = .uniformFloor) :
    p = .UniformFloor := by cases p <;> simp_all [chunkOf]

theorem msg_ok (k : scenario.compile.CollectiveKey) (S : U64) (hn : 1 ≤ k.flow_count.val)
    (hm : 1 < k.flow_count.val → 0 < CollectiveSpec.message (specOf k S.val [])) :
    (if 1 < k.flow_count.val then do
      let i ← scenario.compile.admission.message k S
      if i = 0#u64 then ok (core.result.Result.Err scenario.compile.admission.Rejection.EmptyMessage, k)
      else ok (core.result.Result.Ok (), k)
     else ok (core.result.Result.Ok (), k)) = ok (.Ok (), k) := by
  obtain ⟨m, hm2, mv⟩ := message_eq k S hn
  split
  · next hgt =>
    have : 1 < k.flow_count.val := hgt
    have pos := hm this
    have : m ≠ 0#u64 := by intro e; rw [e] at mv; simp at mv; omega
    simp [hm2, this]
  · rfl

theorem shape_ok {T : Type} (TI : scenario.compile.admission.Tools T) (tools : T)
    (H : List Nat) (hT : ToolsAnswer TI tools H) (key : scenario.compile.CollectiveKey)
    (channels : Option (alloc.vec.Vec (alloc.vec.Vec U64)))
    (chunk : Option scenario.compile.admission.DeclaredChunk)
    (seeded : Option days_executor.seeded_matrix.SeededAllToAll) (S : U64)
    (hshape : key.shape = none) (hS : key.traffic.termination = .Bytes S)
    (hn : 1 ≤ key.flow_count.val) (hs : key.sources.val.length ≤ 2 ^ 31)
    (size : seeded.isSome ∨ key.flow_count.val ≤ S.val)
    (h1 : chunk.map declaredOf = some .equalRemainderLast → (algOf key.algorithm).ring)
    (h2 : chunk.map declaredOf = some .uniformFloor → algOf key.algorithm ≠ .sendRecv)
    (h3 : chunk.map declaredOf ≠ some .other)
    (chan : ∀ cs, channels = some cs → (algOf key.algorithm).ring ∧ key.sinks.val = [] ∧
      key.sources.val ≠ [] ∧ cs.val ≠ [] ∧
      (∀ c ∈ cs.val, (ulist c.val).Perm (ulist key.sources.val)) ∧
      (1 < cs.val.length → chunk.map declaredOf = some .uniformFloor))
    (seed : ∀ sd, seeded = some sd → algOf key.algorithm = .allToAll ∧
      SeededSpec.admission (paramsOf sd) key.flow_count.val S.val = none)
    (msg : 1 < key.flow_count.val → 0 < CollectiveSpec.message
      ⟨algOf key.algorithm, key.flow_count.val, S.val, declPolicy key.algorithm chunk seeded.isSome,
        (channels.map fun cs => cs.val.map fun c => rankOrder (ulist key.sources.val) (ulist c.val)).getD [],
        []⟩) :
    ∃ k1, scenario.compile.admission.shape TI key channels chunk seeded tools = ok (.Ok (), k1) ∧
      k1.sources = key.sources ∧ k1.sinks = key.sinks ∧ k1.flow_count = key.flow_count := by
  obtain ⟨p, hp, cp⟩ := policy_ok key.algorithm chunk h1 h2 h3
  have nofew : scenario.compile.admission.too_few key.algorithm (S, key.flow_count)
      (core.option.Option.is_some seeded) = ok false := by
    rw [too_few_eq]; congr 1
    simp only [core.option.Option.is_some]
    rcases size with h | h
    · cases hsd : seeded with
      | none => simp [hsd] at h
      | some sd =>
        have := (seed sd hsd).1
        simp [this]
    · have : ¬ S.val < key.flow_count.val := by omega
      simp [this]
  unfold scenario.compile.admission.shape
  rw [total_bytes_eq key S hS, bind_ok]
  dsimp only
  rw [nofew, bind_ok]
  simp only [Bool.false_eq_true, ite_false, hp, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases hc : channels with
  | none =>
    cases hsd : seeded with
    | none =>
      let k1 : scenario.compile.CollectiveKey := { key with chunk := p }
      have spec : specOf k1 S.val [] = ⟨algOf key.algorithm, key.flow_count.val, S.val,
          declPolicy key.algorithm chunk seeded.isSome,
          (channels.map fun cs => cs.val.map fun c => rankOrder (ulist key.sources.val)
            (ulist c.val)).getD [], []⟩ := by
        simp [k1, specOf, channelsOf, hshape, declPolicy, hsd, hc, cp]
      have done := msg_ok k1 S hn (fun hgt => by rw [spec]; exact msg hgt)
      exact ⟨k1, by simpa [k1] using done, rfl, rfl, rfl⟩
    | some sd =>
      obtain ⟨ha, hadm⟩ := seed sd hsd
      have hk := attach_seeded_ok TI tools H hT { key with chunk := p } sd S hshape hS ha hadm
      let k1 : scenario.compile.CollectiveKey := { key with
        shape := some ⟨alloc.vec.Vec.new _, some sd⟩, chunk := .Seeded }
      have spec : specOf k1 S.val [] = ⟨algOf key.algorithm, key.flow_count.val, S.val,
          declPolicy key.algorithm chunk seeded.isSome,
          (channels.map fun cs => cs.val.map fun c => rankOrder (ulist key.sources.val)
            (ulist c.val)).getD [], []⟩ := by
        simp [k1, specOf, channelsOf, declPolicy, hsd, hc, chunkOf, alloc.vec.Vec.new]
      have done := msg_ok k1 S hn (fun hgt => by rw [spec]; exact msg hgt)
      exact ⟨k1, by simpa [k1, hk] using done, rfl, rfl, rfl⟩
  | some cs =>
    obtain ⟨hr, hk, hsrc, hcs, perms, sev⟩ := chan cs hc
    have hsd : seeded = none := by
      cases h : seeded with
      | none => rfl
      | some sd => have := (seed sd h).1; simp [this, Algorithm.ring, Algorithm.phases] at hr
    obtain ⟨rings, hatt, rv⟩ := attach_channels_ok TI tools H hT { key with chunk := p } cs hshape hs
      hr hk hsrc hcs perms (fun hgt => by
        have := sev hgt; rw [this] at cp; exact chunkOf_uf (by simpa using cp))
    let k1 : scenario.compile.CollectiveKey := { key with chunk := p, shape := some ⟨rings, none⟩ }
    have spec : specOf k1 S.val [] = ⟨algOf key.algorithm, key.flow_count.val, S.val,
        declPolicy key.algorithm chunk seeded.isSome,
        (channels.map fun cs => cs.val.map fun c => rankOrder (ulist key.sources.val)
          (ulist c.val)).getD [], []⟩ := by
      have rv' : rings.val.map (fun ring => ring.val.map (·.val)) =
          cs.val.map (fun c => rankOrder (ulist key.sources.val) (ulist c.val)) := rv
      simp [k1, specOf, channelsOf, declPolicy, hsd, hc, cp, rv']
    have done := msg_ok k1 S hn (fun hgt => by rw [spec]; exact msg hgt)
    exact ⟨k1, by simpa [k1, hatt, hsd] using done, rfl, rfl, rfl⟩

theorem mem_ringNext {l : List Nat} {x : Nat} (h : x ∈ ringNext l) : x ∈ l := by
  simp only [ringNext, List.mem_append] at h
  rcases h with h | h
  · exact List.mem_of_mem_drop h
  · exact List.mem_of_mem_take h

/-- **Admission, converse.** Every declaration that meets the documented rules over the
configured hosts `H` is accepted: `endpoints`, `key`, `shape` and `participants` all succeed,
given library calls that answer (`ToolsAnswer`) and the documented `2^31` rank limit. Together
with `admission_refines`, admission accepts exactly the admissible declarations. -/
theorem admission_complete {T : Type} (TI : scenario.compile.admission.Tools T) (shaping tools : T)
    (H' H : List Nat) (hT' : ToolsAnswer TI shaping H') (hT : ToolsAnswer TI tools H)
    (a : days_executor.image.CollectiveAlgorithm) (fc : U64)
    (sources sinks : Option (Slice U64)) (vsrc vsnk : alloc.vec.Vec U64)
    (hvs : vsrc.val = (sources.map (·.val)).getD []) (hvk : vsnk.val = (sinks.map (·.val)).getD [])
    (p : U8) (t : scenario.compile.TrafficKey)
    (channels : Option (alloc.vec.Vec (alloc.vec.Vec U64)))
    (chunk : Option scenario.compile.admission.DeclaredChunk)
    (seeded : Option days_executor.seeded_matrix.SeededAllToAll)
    (io : U32) (nm : Option String) (af : Option scenario.compile.AfterGroups)
    (hsmall : fc.val ≤ 2 ^ 31)
    (hadm : (declOf a fc t sources sinks channels chunk seeded).Admissible H) :
    scenario.compile.admission.endpoints a fc sources sinks channels.isSome = ok (.Ok ()) ∧
    ∃ k0, scenario.compile.admission.key (a, fc) (vsrc, vsnk) p t = ok (.Ok k0) ∧
    ∃ k1, scenario.compile.admission.shape TI { k0 with issue_order := io, «name» := nm, after := af }
        channels chunk seeded shaping = ok (.Ok (), k1) ∧
    ∃ k2, scenario.compile.admission.participants TI k1 tools = ok (.Ok (), k2) := by
  set d := declOf a fc t sources sinks channels chunk seeded with hd
  have hn : 1 ≤ fc.val := hadm.count.1
  have dr : d.ranks H = (listOf sources).getD H := rfl
  have hsrcv : (listOf sources).getD [] = ulist vsrc.val := by
    cases sources <;> simp_all [listOf, ulist]
  have hsnkv : (listOf sinks).getD [] = ulist vsnk.val := by
    cases sinks <;> simp_all [listOf, ulist]
  have dsrc : d.sources = listOf sources := rfl
  have dsnk : d.sinks = listOf sinks := rfl
  have dch : d.channels = channels.map (fun cs => cs.val.map fun c => ulist c.val) := rfl
  have dalg : d.algorithm = algOf a := rfl
  have dn : d.n = fc.val := rfl
  have dchunk : d.chunk = chunk.map declaredOf := rfl
  -- The ranks' length.
  have slen : ∀ s, listOf sources = some s → s.length = fc.val := by
    intro s hs; have := hadm.ranks.1; rw [dr, hs] at this; exact this
  -- Sinks: omitted unless a ring without channels declares sources.
  have sinksNone : ((algOf a).ring = false ∨ channels.isSome = true) → listOf sinks = none := by
    intro h
    rcases hadm.sinks with hs | ⟨hr, hcn, -, -⟩
    · exact hs
    · rcases h with h | h
      · rw [← dalg] at h; simp_all
      · rw [dch] at hcn; simp at hcn; simp [hcn] at h
  have ringSinks : (algOf a).ring = true → channels.isSome = false → ∀ s, listOf sources = some s →
      listOf sinks = some (ringNext s) := by
    intro hr hc s hs
    have hcn : channels = none := by simpa using hc
    have both := hadm.both (by rw [dalg]; exact hr) (by rw [dch, hcn]; rfl)
    rcases hadm.sinks with hn0 | ⟨-, -, -, hk⟩
    · rw [dsrc, dsnk] at both; rw [hs] at both; simp_all
    · rw [dsnk] at hk; rw [hk]
      simp [Declaration.sinksOf, dalg, hr, dch, hcn, dr, hs]
  -- Endpoints.
  have E : EndpointFacts a fc (listOf sources) (listOf sinks) channels.isSome := by
    refine ⟨hadm.count, hadm.nonempty, fun hr => ⟨sinksNone (Or.inl hr), fun hsr => ?_, slen⟩,
      fun hr hc => ⟨?_, sinksNone (Or.inr hc)⟩, fun hr hc => ⟨?_, fun s hs => ⟨slen s hs,
        ringSinks hr hc s hs⟩⟩⟩
    · have hne := hadm.sendRecv (by rw [dalg]; exact hsr)
      rw [dsrc] at hne
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
      rw [hs]; simp; rw [slen s hs]; exact hadm.count.2.2 (by rw [dalg]; exact hsr)
    · obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hc
      have := (hadm.channels _ (by rw [dch, hcs]; rfl)).2.1
      rw [dsrc] at this
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp this
      rw [hs]; exact slen s hs
    · have hcn : channels = none := by simpa using hc
      have := hadm.both (by rw [dalg]; exact hr) (by rw [dch, hcn]; rfl)
      rw [dsrc, dsnk] at this; exact this
  have hE := endpoints_ok a fc sources sinks channels.isSome hsmall E
  -- The key.
  obtain ⟨S, hS⟩ : ∃ S, t.termination = .Bytes S := by
    have := hadm.bytes
    simp only [hd, declOf, totalOf] at this
    cases h : t.termination with
    | Bytes S => exact ⟨S, rfl⟩
    | DurationNs _ => simp [h] at this
  have htot : d.total = some S.val := by simp [hd, declOf, totalOf, hS]
  have seedAll : ∀ sd, seeded = some sd → algOf a = .allToAll ∧
      SeededSpec.admission (paramsOf sd) fc.val S.val = none := by
    intro sd hsd
    have := hadm.seeded (paramsOf sd) (by simp [hd, declOf, hsd])
    rw [htot] at this; exact this
  have hAR : algOf a = .allReduce → fc.val ≤ S.val := by
    intro har
    rcases hadm.size with h | h
    · cases hsd : seeded with
      | none => simp [hd, declOf, hsd] at h
      | some sd => have := (seedAll sd hsd).1; rw [har] at this; cases this
    · rw [htot] at h; exact h
  have hK := key_ok a fc vsrc vsnk p t S hS hAR
  refine ⟨hE, _, hK, ?_⟩
  -- Shaping.
  set k0 : scenario.compile.CollectiveKey :=
    { (⟨0#u32, a, fc, vsrc, vsnk, p, t, none, none, none, .EqualRemainderLast⟩ :
      scenario.compile.CollectiveKey) with issue_order := io, «name» := nm, after := af } with hk0
  have vlen : vsrc.val.length ≤ 2 ^ 31 := by
    cases hl : listOf sources with
    | none =>
      have : ulist vsrc.val = [] := by rw [← hsrcv, hl]; rfl
      simp [ulist] at this; simp [this]
    | some s =>
      have : ulist vsrc.val = s := by rw [← hsrcv, hl]; rfl
      have := congrArg List.length this; simp [ulist] at this; rw [this, slen s hl]; exact hsmall
  have chanFacts : ∀ cs, channels = some cs → (algOf k0.algorithm).ring ∧ k0.sinks.val = [] ∧
      k0.sources.val ≠ [] ∧ cs.val ≠ [] ∧
      (∀ c ∈ cs.val, (ulist c.val).Perm (ulist k0.sources.val)) ∧
      (1 < cs.val.length → chunk.map declaredOf = some .uniformFloor) := by
    intro cs hcs
    obtain ⟨hr, hsn, hcne, hperm⟩ := hadm.channels _ (by rw [dch, hcs]; rfl)
    rw [dsrc] at hsn
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hsn
    have us : ulist vsrc.val = s := by rw [← hsrcv, hs]; rfl
    have ranksEq : d.ranks H = ulist vsrc.val := by rw [dr, hs, us]; rfl
    refine ⟨by rw [dalg] at hr; simpa [hk0] using hr, ?_, ?_, by simpa using hcne,
      fun c hc => ?_, fun h1 => ?_⟩
    · have := sinksNone (Or.inr (by simp [hcs]))
      have : ulist vsnk.val = [] := by rw [← hsnkv, this]; rfl
      simpa [hk0, ulist] using this
    · have : s ≠ [] := by
        intro e; have := slen s hs; rw [e] at this; simp at this; omega
      simp [hk0]; intro e; apply this; rw [← us, e]; rfl
    · have := hperm (ulist c.val) (by simp; exact ⟨c, hc, rfl⟩)
      rw [ranksEq] at this; simpa [hk0] using this
    · apply hadm.several; rw [dch, hcs]; simpa using h1
  have ranksOfChan : ∀ cs, channels = some cs → d.ranks H = ulist vsrc.val := by
    intro cs hcs
    have hsn := (hadm.channels _ (by rw [dch, hcs]; rfl)).2.1
    rw [dsrc] at hsn
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hsn
    rw [dr, hs, ← hsrcv, hs]; rfl
  have hpol : declPolicy a chunk seeded.isSome = d.policy := by
    simp only [declPolicy, Declaration.policy, hd, declOf]
    cases seeded <;> cases chunk <;> simp
    rename_i c; cases c <;> simp [declaredOf]
  have hchans : (channels.map fun cs => cs.val.map fun c => rankOrder (ulist vsrc.val)
      (ulist c.val)).getD [] = (d.channels.getD []).map (rankOrder (d.ranks H)) := by
    cases hcs : channels with
    | none => simp [dch, hcs]
    | some cs => rw [ranksOfChan cs hcs]; simp [dch, hcs, List.map_map, Function.comp_def]
  have msgFact : 1 < k0.flow_count.val → 0 < CollectiveSpec.message
      ⟨algOf k0.algorithm, k0.flow_count.val, S.val, declPolicy k0.algorithm chunk seeded.isSome,
        (channels.map fun cs => cs.val.map fun c => rankOrder (ulist k0.sources.val)
          (ulist c.val)).getD [], []⟩ := by
    intro h1
    have := hadm.message (by show 1 < fc.val; simpa [hk0] using h1)
    have e : d.collective H [] = ⟨algOf k0.algorithm, k0.flow_count.val, S.val,
        declPolicy k0.algorithm chunk seeded.isSome,
        (channels.map fun cs => cs.val.map fun c => rankOrder (ulist k0.sources.val)
          (ulist c.val)).getD [], []⟩ := by
      have : k0.algorithm = a ∧ k0.flow_count = fc ∧ k0.sources = vsrc := by simp [hk0]
      rw [this.1, this.2.1, this.2.2, hpol, hchans]
      simp [Declaration.collective, htot]; exact ⟨rfl, rfl⟩
    rw [← e]; exact this
  have sizeFact : seeded.isSome ∨ k0.flow_count.val ≤ S.val := by
    rcases hadm.size with h | h
    · left; cases hsd : seeded with
      | none => simp [hd, declOf, hsd] at h
      | some _ => rfl
    · right; rw [htot, dn] at h; simpa [hk0] using h
  obtain ⟨k1, hS1, k1s, k1k, k1n⟩ := shape_ok TI shaping H' hT' k0 channels chunk seeded S
    (by simp [hk0]) (by simp [hk0, hS]) (by simpa [hk0] using hn) (by simpa [hk0] using vlen)
    sizeFact (fun h => by
      have := hadm.chunk.1 (by rw [dchunk]; exact h); rw [dalg] at this; simpa [hk0] using this)
    (fun h => by
      have := hadm.chunk.2.1 (by rw [dchunk]; exact h); rw [dalg] at this; simpa [hk0] using this)
    hadm.chunk.2.2 chanFacts (fun sd hsd => by simpa [hk0] using seedAll sd hsd) msgFact
  refine ⟨k1, hS1, ?_⟩
  -- Participants.
  apply participants_ok TI tools H hT k1
  · intro he
    rw [k1s] at he
    have hv : vsrc.val = [] := by simpa [hk0] using he
    have hl : listOf sources = none := by
      cases h : listOf sources with
      | none => rfl
      | some s =>
        have : ulist vsrc.val = s := by rw [← hsrcv, h]; rfl
        rw [hv] at this; simp [ulist] at this; subst this
        exact absurd h hadm.nonempty.1
    have hH := hadm.ranks.1
    rw [dr, hl, dn] at hH
    refine ⟨by rw [k1n]; simpa [hk0] using hH, fun e => ?_⟩
    rw [e] at hH; simp at hH; omega
  · intro hne
    rw [k1s] at hne; rw [k1s, k1k]
    have hne' : vsrc.val ≠ [] := by simpa [hk0] using hne
    obtain ⟨s, hs⟩ : ∃ s, listOf sources = some s := by
      cases hl : listOf sources with
      | none =>
        have : ulist vsrc.val = [] := by rw [← hsrcv, hl]; rfl
        simp [ulist] at this; exact absurd this hne'
      | some s => exact ⟨s, rfl⟩
    have us : ulist vsrc.val = s := by rw [← hsrcv, hs]; rfl
    obtain ⟨-, nd, inH⟩ := hadm.ranks
    rw [dr, hs] at nd inH
    simp only [Option.getD_some] at nd inH
    have srcIn : ∀ x ∈ vsrc.val, x.val ∈ H := fun x hx =>
      inH x.val (by rw [← us]; simp [ulist]; exact ⟨x, hx, rfl⟩)
    refine ⟨by simpa [hk0] using srcIn, ?_, by simpa [hk0, us] using nd⟩
    -- The sinks are omitted, or the ring-next hosts of the sources.
    intro x hx
    simp [hk0] at hx
    have hsnk : ulist vsnk.val = [] ∨ ulist vsnk.val = ringNext s := by
      cases hr : (algOf a).ring
      · left; rw [← hsnkv, sinksNone (Or.inl hr)]; rfl
      · cases hc : channels.isSome
        · right; rw [← hsnkv, ringSinks hr hc s hs]; rfl
        · left; rw [← hsnkv, sinksNone (Or.inr hc)]; rfl
    have xm : x.val ∈ ulist vsnk.val := by simp [ulist]; exact ⟨x, hx, rfl⟩
    rcases hsnk with h | h
    · rw [h] at xm; simp at xm
    · rw [h] at xm; exact inH _ (mem_ringNext xm)

end CollectiveProof
