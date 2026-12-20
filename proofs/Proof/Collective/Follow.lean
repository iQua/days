import Proof.Collective.Ranks
import Proof.Collective.Resolution

/-! The walk over an `after` list (`entries::follow`, `follow_one`, `completion`) against a
list model of it, by induction on a fuel above the acyclic depth of the group being walked. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints DependencySpec

/-- The names an `after` field lists. -/
def afterNamesOf : Option scenario.compile.AfterGroups → List String
  | none => []
  | some (.One s) => [s]
  | some (.Many sl) => sl.val

/-- The walk's state: local keys, inbound keys with their bytes. -/
abbrev St := List DKey × List (DKey × Nat)

open Classical in
/-- The list model of the walk over `X`'s list at host `h`: skip the names in `skip`; take each
listed group that runs at `h`: a compute group's stage, or a collective's own completion keys
and, at an all-to-all rank that sends nothing, its own walk without the names in `direct`. -/
noncomputable def mFollow (P : Plan) : Nat → List String → List String → Bool → Group → Nat →
    St → St
  | 0, _, _, _, _, _, st => st
  | fuel + 1, skip, direct, d, X, h, st =>
    X.after.foldl (fun st nm =>
      if nm ∈ skip then st else
      match find P nm with
      | none => st
      | some q =>
        match rankIn q.hosts h with
        | none => st
        | some r =>
          match q.kind with
          | .compute => (insL d st.1 (.compute q.name r), st.2)
          | .collective C =>
            if C.algorithm = .allToAll ∧ SeededSpec.sends C.pairs C.n r = [] then
              mFollow P fuel direct direct true q h
                (foldL d st.1 (sentAt q.name C r), foldI d st.2 (receivedAt q.name C r))
            else (foldL d st.1 (sentAt q.name C r), foldI d st.2 (receivedAt q.name C r))) st

/-! ## Growth: the model only appends -/

theorem insL_prefix (d : Bool) (L : List DKey) (k : DKey) : L <+: insL d L k := by
  unfold insL; split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem foldL_prefix (d : Bool) : ∀ (K L : List DKey), L <+: foldL d L K
  | [], L => by simp [foldL]
  | k :: K, L => by rw [foldL]; exact (insL_prefix d L k).trans (foldL_prefix d K _)

theorem insI_prefix (d : Bool) (I : List (DKey × Nat)) (m : DKey × Nat) : I <+: insI d I m := by
  unfold insI; split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem foldI_prefix (d : Bool) : ∀ (K I : List (DKey × Nat)), I <+: foldI d I K
  | [], I => by simp [foldI]
  | m :: K, I => by rw [foldI]; exact (insI_prefix d I m).trans (foldI_prefix d K _)

/-- One state extends another: both lists are prefixes. -/
def Ext (a b : St) : Prop := a.1 <+: b.1 ∧ a.2 <+: b.2

theorem Ext.refl (a : St) : Ext a a := ⟨List.prefix_refl _, List.prefix_refl _⟩

theorem Ext.trans {a b c : St} (h1 : Ext a b) (h2 : Ext b c) : Ext a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem foldl_ext (f : St → String → St) (hf : ∀ st nm, Ext st (f st nm)) :
    ∀ (names : List String) (st : St), Ext st (names.foldl f st)
  | [], st => Ext.refl st
  | nm :: rest, st => (hf st nm).trans (foldl_ext f hf rest (f st nm))

theorem mFollow_ext (P : Plan) : ∀ (fuel : Nat) (skip direct : List String) (d : Bool) (X : Group)
    (h : Nat) (st : St), Ext st (mFollow P fuel skip direct d X h st)
  | 0, _, _, _, _, _, st => by simp [mFollow]; exact Ext.refl st
  | fuel + 1, skip, direct, d, X, h, st => by
    rw [mFollow]
    apply foldl_ext
    intro st nm
    split
    · exact Ext.refl _
    · split
      · exact Ext.refl _
      · split
        · exact Ext.refl _
        · split
          · exact ⟨insL_prefix _ _ _, List.prefix_refl _⟩
          · split
            · exact Ext.trans (b := (foldL d st.1 _, foldI d st.2 _))
                ⟨foldL_prefix _ _ _, foldI_prefix _ _ _⟩ (mFollow_ext P fuel _ _ _ _ _ _)
            · exact ⟨foldL_prefix _ _ _, foldI_prefix _ _ _⟩

theorem isum_prefix {I J : List (DKey × Nat)} (h : I <+: J) : isum I ≤ isum J := by
  obtain ⟨t, rfl⟩ := h; simp [isum]

/-! ## The boundary and the plan -/

/-- A state's Rust form. -/
def Rel (ordOf : String → U64) (st : St) (w : Waits) : Prop :=
  keysOf w.1 = st.1.map (toR ordOf) ∧ keysOf w.2.1 = (st.2.map Prod.fst).map (toR ordOf) ∧
    w.2.2.val = isum st.2

/-- The Rust result of a walk whose model ends in `st`: the state, or the refusal when its
inbound bytes exceed `u64`. -/
def Out (ordOf : String → U64) (st : St) (res : core.result.Result Waits Unit) : Prop :=
  (isum st.2 ≤ U64.max → ∃ w, res = .Ok w ∧ Rel ordOf st w) ∧
  (U64.max < isum st.2 → res = .Err ())

/-- The hosts of the group named `nm`. -/
noncomputable def hostsOf (P : Plan) (nm : String) : List Nat :=
  match find P nm with
  | some q => q.hosts
  | none => []

/-- What the boundary returns for a collective `q`: its key and layout, as admitted. -/
structure CollOk (q : Group) (C : CollectiveSpec.Collective) (key : Key) (layout : Layout)
    (S : U64) : Prop where
  admitted : Admitted key S
  spec : C = specOf key S.val C.pairs
  agrees : Agrees layout C
  hosts : ulist key.sources.val = q.hosts
  after : afterNamesOf key.after = q.after
  pairs : C.algorithm = .allToAll → AllToAllProof.vals (alloc.vec.Vec.deref layout.pair_bytes) = C.pairs
  square : C.algorithm = .allToAll → C.pairs.length = C.n * C.n

/-- The groups boundary's contract: names and membership answer by value, the rank tables'
hosts are the plan's, a name gives its group's ordinal in its table (distinct within a kind),
and a collective's ordinal gives its admitted key and layout. -/
structure GroupsOk {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G) (P : Plan)
    (ordOf : String → U64) : Prop where
  names : ∀ a, ∃ sl : Slice String, GI.names groups a = ok sl ∧ sl.val = afterNamesOf a
  lists : ∀ (sl : Slice String) (nm : String), ∃ b, GI.lists groups sl nm = ok b ∧
    (b = true ↔ nm ∈ sl.val)
  tables : TablesOk GI groups (fun nm => ∃ q ∈ P, q.name = nm) (hostsOf P)
  group : ∀ q ∈ P, GI.group groups q.name =
    ok (if q.isCompute then .Compute (ordOf q.name) else .Collective (ordOf q.name))
  ordInj : ∀ q ∈ P, ∀ q' ∈ P, q.isCompute = q'.isCompute → ordOf q.name = ordOf q'.name →
    q.name = q'.name
  coll : ∀ q ∈ P, ∀ C, q.kind = .collective C → ∃ key layout S,
    GI.collective groups (ordOf q.name) = ok (key, layout) ∧ CollOk q C key layout S

/-- The plan's facts the walk uses: unique names, every listed name known, listed collectives
with two ranks, distinct hosts within the limits, and a depth that decreases along `after`. -/
structure PlanOk (P : Plan) (depth : String → Nat) : Prop where
  unique : (P.map (·.name)).Nodup
  known : ∀ g ∈ P, ∀ nm ∈ g.after, ∃ q, find P nm = some q
  two : ∀ g ∈ P, ∀ nm ∈ g.after, ∀ q, find P nm = some q → ∀ n, q.ranks = some n → 2 ≤ n
  nodup : ∀ q ∈ P, q.hosts.Nodup
  small : ∀ q ∈ P, q.hosts.length ≤ 2 ^ 31
  down : ∀ g ∈ P, ∀ nm ∈ g.after, depth nm < depth g.name

theorem find_mem {P : Plan} {nm : String} {q : Group} (h : find P nm = some q) :
    q ∈ P ∧ q.name = nm := by
  unfold find at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A key of a group of the plan, of the group's kind, within the Rust words. -/
def KeyOk (P : Plan) (k : DKey) : Prop :=
  ∃ q ∈ P, keyGroup k = q.name ∧ Fits k ∧
    (match k with
     | .compute _ _ => q.isCompute = true
     | .stage _ _ => q.isCompute = false)

theorem keyOk_inj {P : Plan} {ordOf : String → U64}
    (ordInj : ∀ q ∈ P, ∀ q' ∈ P, q.isCompute = q'.isCompute → ordOf q.name = ordOf q'.name →
      q.name = q'.name) (hu : (P.map (·.name)).Nodup) : Inj ordOf (KeyOk P) := by
  intro k1 k2 v1 v2 h
  obtain ⟨q1, m1, g1, f1, c1⟩ := v1
  obtain ⟨q2, m2, g2, f2, c2⟩ := v2
  apply toR_inj ordOf k1 k2 f1 f2 _ h
  intro ho
  rw [g1, g2] at ho ⊢
  apply ordInj q1 m1 q2 m2 _ ho
  cases k1 <;> cases k2 <;> simp_all [toR]

/-! ## One completion -/

/-- Every key of the state is a key of the plan. -/
def StOk (P : Plan) (st : St) : Prop := (∀ k ∈ st.1, KeyOk P k) ∧ (∀ k ∈ st.2.map Prod.fst, KeyOk P k)

theorem out_ok {ordOf : String → U64} {st : St} {w : Waits} (h : Rel ordOf st w) :
    Out ordOf st (.Ok w) :=
  ⟨fun _ => ⟨w, rfl, h⟩, fun hgt => absurd (h.2.2 ▸ u64_le w.2.2) (by omega)⟩

/-- Inserting one inbound message (`send/recv` at its receiver). -/
theorem inbound_one {ordOf : String → U64} {P : Plan} (hinj : Inj ordOf (KeyOk P))
    (st : St) (w : Waits) (hrel : Rel ordOf st w) (hst : StOk P st) (k : DKey) (hk : KeyOk P k)
    (m : U64) (d : Bool) (room : st.2.length + 1 < Usize.max) :
    ∃ res, (do
        let (b, inbound1) ← scenario.compile.entries.insert w.2.1 (toR ordOf k) d
        if b then do
          let r ← scenario.compile.entries.add w.2.2 m
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (w.1, inbound1, val))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (PKeys × PKeys × U64) (core.convert.FromSame scenario.compile.entries.Overflow) residual
        else ok (core.result.Result.Ok (w.1, inbound1, w.2.2))) = ok res ∧
      Out ordOf (st.1, insI d st.2 (k, m.val)) res := by
  obtain ⟨f, pk, hi, hf, hv⟩ := insert_toR hinj w.2.1 (st.2.map Prod.fst) hrel.2.1 hst.2 k hk d
    (by simpa using room)
  simp only [hi, bind_ok, uncurry_apply_pair]
  by_cases hfr : f = true
  · have nd : ¬ (d = true ∧ (k, m.val).1 ∈ st.2.map Prod.fst) := hf.mp hfr
    rw [insI_fresh _ _ _ nd]
    have keys : keysOf pk = ((st.2 ++ [(k, m.val)]).map Prod.fst).map (toR ordOf) := by
      rw [hv]; unfold insL; rw [if_neg nd]; simp
    simp only [hfr, ite_true]
    obtain ⟨hle, hgt⟩ := add_spec w.2.2 m
    by_cases fits : w.2.2.val + m.val ≤ U64.max
    · obtain ⟨s1, hs1, s1v⟩ := hle fits
      simp only [hs1, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      refine ⟨_, rfl, out_ok ⟨hrel.1, keys, ?_⟩⟩
      simp only; rw [s1v, hrel.2.2]; simp [isum]
    · have hs := hgt (by omega)
      simp only [hs, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from]
      refine ⟨.Err (), by simp, fun h => ?_, fun _ => rfl⟩
      exfalso
      have e : isum (st.2 ++ [(k, m.val)]) = w.2.2.val + m.val := by
        rw [hrel.2.2]; simp [isum]
      rw [e] at h; exact fits h
  · have st' : d = true ∧ (k, m.val).1 ∈ st.2.map Prod.fst := by
      by_contra nd; exact hfr (hf.mpr nd)
    rw [insI_stale _ _ _ st']
    have hf' : f = false := by cases f <;> simp_all
    simp only [hf', Bool.false_eq_true, ite_false]
    have keys : keysOf pk = (st.2.map Prod.fst).map (toR ordOf) := by
      rw [hv]; unfold insL; rw [if_pos st']
    exact ⟨_, rfl, out_ok ⟨hrel.1, keys, hrel.2.2⟩⟩

theorem ringSent_zero (nm : String) (C : CollectiveSpec.Collective) (r : Nat)
    (h : C.algorithm.phases ≠ []) : ringSent nm C r 0 = sentAt nm C r := by
  unfold ringSent sentAt
  have : C.algorithm ≠ .allToAll ∧ C.algorithm ≠ .sendRecv := by
    constructor <;> intro e <;> rw [e] at h <;> simp [CollectiveSpec.Algorithm.phases] at h
  cases ha : C.algorithm <;> simp_all [List.range_eq_range']

theorem ringRecv_zero (nm : String) (C : CollectiveSpec.Collective) (r : Nat)
    (h : C.algorithm.phases ≠ []) : ringRecv nm C r 0 = receivedAt nm C r := by
  unfold ringRecv receivedAt
  have : C.algorithm ≠ .allToAll ∧ C.algorithm ≠ .sendRecv := by
    constructor <;> intro e <;> rw [e] at h <;> simp [CollectiveSpec.Algorithm.phases] at h
  cases ha : C.algorithm <;> simp_all [List.range_eq_range']

/-- **A ring's completion at a rank** is its final steps (local) and the final steps delivered
to it (inbound), on every channel. -/
theorem ring_completion_spec {ordOf : String → U64} {P : Plan} (hinj : Inj ordOf (KeyOk P))
    (q : Group) (C : CollectiveSpec.Collective) (key : Key) (layout : Layout) (S : U64)
    (hco : CollOk q C key layout S) (hring : (algOf key.algorithm).phases ≠ [])
    (hn2 : 2 ≤ C.n) (rank : U32) (hr : rank.val < C.n) (d : Bool)
    (hV : ∀ k < C.c,
      KeyOk P (.stage q.name ⟨lastPhase C, k, rank.val, C.n - 1⟩) ∧
      KeyOk P (.stage q.name ⟨lastPhase C, k, CollectiveSpec.prev (C.rings.getD k []) C.n rank.val,
        C.n - 1⟩))
    (st : St) (w : Waits) (hrel : Rel ordOf st w) (hst : StOk P st)
    (roomL : st.1.length + C.c < Usize.max) (roomI : st.2.length + C.c < Usize.max) :
    ∃ res, scenario.compile.entries.ring_completion (key, layout) (ordOf q.name) rank d w = ok res ∧
      Out ordOf (foldL d st.1 (sentAt q.name C rank.val), foldI d st.2 (receivedAt q.name C rank.val))
        res := by
  have hCn : C.n = key.flow_count.val := by rw [hco.spec]; rfl
  have hCa : C.algorithm = algOf key.algorithm := by rw [hco.spec]; rfl
  have hspec : C = specOf key S.val C.pairs := hco.spec
  unfold scenario.compile.entries.ring_completion
  obtain ⟨wl, wi, wb⟩ := w
  simp only [lift, bind_ok, uncurry_apply_pair]
  have nfits : key.flow_count.val ≤ 2 ^ 31 := hco.admitted.small
  have castn : (UScalar.cast .U32 key.flow_count).val = key.flow_count.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
  have hpc : ∃ pc : U32, scenario.compile.stages.phase_count key.algorithm = ok pc ∧
      pc.val = (algOf key.algorithm).phases.length ∧ 1 ≤ pc.val := by
    cases ha : key.algorithm <;> simp [ha, algOf, CollectiveSpec.Algorithm.phases] at hring ⊢ <;>
      simp [scenario.compile.stages.phase_count]
  obtain ⟨pc, hpc, pcv, pc1⟩ := hpc
  simp only [hpc, bind_ok]
  obtain ⟨i1, hi1, i1v⟩ := success (UScalar.sub_spec (x := pc) (y := 1#u32) (by simp; omega))
  simp only [hi1, bind_ok]
  have i1lt : i1.val < (algOf key.algorithm).phases.length := by simp at i1v; omega
  rw [ring_phase_spec key.algorithm i1 i1lt]
  simp only [bind_ok]
  have hlast : (algOf key.algorithm).phases.getD i1.val .allGather = lastPhase C := by
    unfold lastPhase; rw [hCa]; congr 1; simp at i1v; omega
  rw [hlast]
  obtain ⟨step, hstep, stepv⟩ := success (UScalar.sub_spec (x := UScalar.cast .U32 key.flow_count)
    (y := 1#u32) (by simp; omega))
  simp only [hstep, bind_ok]
  have hstepv : step.val = (UScalar.cast .U32 key.flow_count).val - 1 := by simp at stepv; omega
  obtain ⟨res, hres, hok, herr⟩ := ring_loop_spec hinj q.name (ordOf q.name) rfl key layout S
    C.pairs C hspec hco.admitted.bytes (hspec ▸ hco.agrees) nfits hring (by rw [← hCn]; exact hn2)
    (by have := hco.admitted.message; rw [hspec] at *; exact this (by omega))
    (by
      rw [hspec]
      simp only [CollectiveSpec.Collective.c, CollectiveSpec.Collective.rings, specOf]
      have hn := hco.admitted.narrow
      by_cases hc : channelsOf key = [] <;> simp [hc] <;> omega)
    (UScalar.cast .U32 key.flow_count) castn step hstepv rank (by rw [castn, ← hCn]; exact hr) d
    (by intro k hk; rw [castn, ← hCn]; exact hV k hk)
    0#usize st.1 st.2 wl wi wb (by simp) hrel.1 hrel.2.1 hrel.2.2 hst.1 hst.2
    (by simpa using roomL) (by simpa using roomI)
  have hph : C.algorithm.phases ≠ [] := by rw [hCa]; exact hring
  have z : (0#usize : Usize).val = 0 := rfl
  rw [z] at hok herr
  rw [ringSent_zero _ _ _ hph] at hok
  rw [ringRecv_zero _ _ _ hph] at hok herr
  refine ⟨res, hres, fun h => ?_, herr⟩
  obtain ⟨pkL', pkI', b', hr', hl, hi, hb⟩ := hok h
  exact ⟨(pkL', pkI', b'), hr', hl, hi, hb⟩

/-- The walk theorem for one group `X` at one fuel. -/
def FollowRef {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G) (P : Plan)
    (ordOf : String → U64) (fuel : Nat) (X : Group) : Prop :=
  ∀ (a : Option scenario.compile.AfterGroups), afterNamesOf a = X.after →
  ∀ (R : scenario.compile.entries.AfterRanks), RanksIs GI groups (hostsOf P) X.after X.hosts R →
  ∀ (rank : U32) (host : U64), rank.val < X.hosts.length → X.hosts[rank.val]! = host.val →
  ∀ (skip direct : Slice String) (d : Bool) (st : St) (w : Waits),
    Rel ordOf st w → StOk P st →
    (mFollow P fuel skip.val direct.val d X host.val st).1.length + 1 < Usize.max →
    (mFollow P fuel skip.val direct.val d X host.val st).2.length + 1 < Usize.max →
    ∃ res, scenario.compile.entries.follow GI groups (a, R, skip) (rank, host) (direct, d) w = ok res ∧
      Out ordOf (mFollow P fuel skip.val direct.val d X host.val st) res

/-- A collective's step of the model. -/
noncomputable def stepC (P : Plan) (fuel : Nat) (direct : List String) (d : Bool) (q : Group)
    (C : CollectiveSpec.Collective) (r h : Nat) (st : St) : St :=
  open Classical in
  if C.algorithm = .allToAll ∧ SeededSpec.sends C.pairs C.n r = [] then
    mFollow P fuel direct direct true q h (foldL d st.1 (sentAt q.name C r), foldI d st.2 (receivedAt q.name C r))
  else (foldL d st.1 (sentAt q.name C r), foldI d st.2 (receivedAt q.name C r))

theorem stepC_ext (P : Plan) (fuel : Nat) (direct : List String) (d : Bool) (q : Group)
    (C : CollectiveSpec.Collective) (r h : Nat) (st : St) :
    Ext (foldL d st.1 (sentAt q.name C r), foldI d st.2 (receivedAt q.name C r))
      (stepC P fuel direct d q C r h st) := by
  unfold stepC; split
  · exact mFollow_ext P fuel _ _ _ _ _ _
  · exact Ext.refl _

theorem pairKey_map (nm : String) (xs : List (U32 × U32 × U32 × U64)) :
    xs.map (pairKey nm) = (AllToAllProof.proj xs).map fun x => DependencySpec.Key.stage nm ⟨.allToAll, 0, x.1, x.2.1⟩ := by
  simp [AllToAllProof.proj, pairKey, Function.comp_def]

theorem pairMsg_map (nm : String) (xs : List (U32 × U32 × U32 × U64)) :
    xs.map (pairMsg nm) =
      (AllToAllProof.proj xs).map fun x => (DependencySpec.Key.stage nm ⟨.allToAll, 0, x.1, x.2.1⟩, x.2.2.2) := by
  simp [AllToAllProof.proj, pairMsg, pairKey, Function.comp_def]

theorem sentAt_a2a (nm : String) (C : CollectiveSpec.Collective) (r : Nat)
    (h : C.algorithm = .allToAll) :
    sentAt nm C r = (SeededSpec.sends C.pairs C.n r).map fun x =>
      DependencySpec.Key.stage nm ⟨.allToAll, 0, x.1, x.2.1⟩ := by
  unfold sentAt; rw [h]

theorem receivedAt_a2a (nm : String) (C : CollectiveSpec.Collective) (r : Nat)
    (h : C.algorithm = .allToAll) :
    receivedAt nm C r = (SeededSpec.receipts C.pairs C.n r).map fun x =>
      (DependencySpec.Key.stage nm ⟨.allToAll, 0, x.1, x.2.1⟩, x.2.2.2) := by
  unfold receivedAt; rw [h]

/-- **An all-to-all's completion at a rank**, before its release: the rank's sends (local) and
the messages to it (inbound); also whether the rank sends anything. -/
theorem a2a_own_spec {ordOf : String → U64} {P : Plan} (hinj : Inj ordOf (KeyOk P))
    (q : Group) (C : CollectiveSpec.Collective) (key : Key) (layout : Layout) (S : U64)
    (hco : CollOk q C key layout S) (ha : C.algorithm = .allToAll) (rank : U32)
    (hr : rank.val < C.n) (d : Bool)
    (hV : (∀ k ∈ sentAt q.name C rank.val, KeyOk P k) ∧
      ∀ k ∈ (receivedAt q.name C rank.val).map Prod.fst, KeyOk P k)
    (st : St) (w : Waits) (hrel : Rel ordOf st w) (hst : StOk P st)
    (roomL : st.1.length + C.n < Usize.max) (roomI : st.2.length + C.n < Usize.max) :
    ∃ any pkL, scenario.compile.all_to_all.sends
        scenario.compile.entries.Sends.Insts.DaysScenarioCompileAll_to_allStagesOverflow
        (alloc.vec.Vec.deref layout.pair_bytes) (UScalar.cast .U32 key.flow_count) rank
        { ordinal := ordOf q.name, dedup := d, keys := w.1 } =
          ok (.Ok any, { ordinal := ordOf q.name, dedup := d, keys := pkL }) ∧
      (any = true ↔ SeededSpec.sends C.pairs C.n rank.val ≠ []) ∧
      keysOf pkL = (foldL d st.1 (sentAt q.name C rank.val)).map (toR ordOf) ∧
      ∃ res, scenario.compile.all_to_all.receipts
          scenario.compile.entries.Receipts.Insts.DaysScenarioCompileAll_to_allStagesOverflow
          (alloc.vec.Vec.deref layout.pair_bytes) (UScalar.cast .U32 key.flow_count) rank
          { ordinal := ordOf q.name, dedup := d, keys := w.2.1, bytes := w.2.2 } = ok res ∧
        (isum (foldI d st.2 (receivedAt q.name C rank.val)) ≤ U64.max →
          ∃ pkI b, res = (.Ok (), { ordinal := ordOf q.name, dedup := d, keys := pkI, bytes := b }) ∧
            keysOf pkI = ((foldI d st.2 (receivedAt q.name C rank.val)).map Prod.fst).map (toR ordOf) ∧
            b.val = isum (foldI d st.2 (receivedAt q.name C rank.val))) ∧
        (U64.max < isum (foldI d st.2 (receivedAt q.name C rank.val)) → res.1 = .Err ()) := by
  have hCn : C.n = key.flow_count.val := by rw [hco.spec]; rfl
  have nfits : key.flow_count.val ≤ 2 ^ 31 := hco.admitted.small
  have castn : (UScalar.cast .U32 key.flow_count).val = key.flow_count.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
  have hp := hco.pairs ha
  have hlen : (alloc.vec.Vec.deref layout.pair_bytes).length =
      (UScalar.cast .U32 key.flow_count).val * (UScalar.cast .U32 key.flow_count).val := by
    have e := congrArg List.length hp
    simp only [AllToAllProof.vals, List.length_map] at e
    rw [castn, ← hCn, ← hco.square ha, ← e]
  have hrc : rank.val < (UScalar.cast .U32 key.flow_count).val := by rw [castn, ← hCn]; exact hr
  have hn31 : (UScalar.cast .U32 key.flow_count).val ≤ 2 ^ 31 := by rw [castn]; exact nfits
  obtain ⟨xs, hxs, hsends⟩ := AllToAllProof.sends_refines
    scenario.compile.entries.Sends.Insts.DaysScenarioCompileAll_to_allStagesOverflow
    (alloc.vec.Vec.deref layout.pair_bytes) _ rank hlen hrc hn31
  rw [hp, castn, ← hCn] at hxs
  have sentEq : xs.map (pairKey q.name) = sentAt q.name C rank.val := by
    rw [pairKey_map, hxs, sentAt_a2a _ _ _ ha]
  have xslen : xs.length ≤ C.n := by
    have := congrArg List.length hxs
    simp [AllToAllProof.proj] at this
    rw [this]
    unfold SeededSpec.sends
    exact (List.length_filterMap_le _ _).trans (by simp)
  obtain ⟨pk, hrun, pkv⟩ := sends_run hinj q.name (ordOf q.name) rfl d xs st.1 w.1 hrel.1 hst.1
    (fun x hx => hV.1 _ (by rw [← sentEq]; exact List.mem_map_of_mem hx)) (by omega)
  refine ⟨!xs.isEmpty, pk, by rw [hsends]; simp [hrun, AllToAllProof.flag], ?_, by
    rw [pkv, sentEq], ?_⟩
  · rw [← hxs]; simp [AllToAllProof.proj]
  · obtain ⟨ys, hys, hrec⟩ := AllToAllProof.receipts_refines
      scenario.compile.entries.Receipts.Insts.DaysScenarioCompileAll_to_allStagesOverflow
      (alloc.vec.Vec.deref layout.pair_bytes) _ rank hlen hrc hn31
    rw [hp, castn, ← hCn] at hys
    have recvEq : ys.map (pairMsg q.name) = receivedAt q.name C rank.val := by
      rw [pairMsg_map, hys, receivedAt_a2a _ _ _ ha]
    have yslen : ys.length ≤ C.n := by
      have := congrArg List.length hys
      simp [AllToAllProof.proj] at this
      rw [this]
      unfold SeededSpec.receipts
      exact (List.length_filterMap_le _ _).trans (by simp)
    obtain ⟨res, hres, hok, herr⟩ := receipts_run hinj q.name (ordOf q.name) rfl d ys st.2 w.2.1
      w.2.2 hrel.2.1 hst.2 (fun y hy => by
        have := hV.2 (pairKey q.name y) (by
          rw [← recvEq, List.map_map]
          exact List.mem_map.mpr ⟨y, hy, rfl⟩)
        exact this) hrel.2.2 (by omega)
    rw [recvEq] at hok herr
    exact ⟨res, by rw [hrec]; exact hres, hok, herr⟩

/-- The keys one collective inserts at a rank are keys of the plan. -/
def OwnOk (P : Plan) (q : Group) (C : CollectiveSpec.Collective) (r : Nat) : Prop :=
  (∀ k ∈ sentAt q.name C r, KeyOk P k) ∧ (∀ k ∈ (receivedAt q.name C r).map Prod.fst, KeyOk P k)

theorem foldL_ok {P : Plan} (d : Bool) : ∀ (K L : List DKey), (∀ k ∈ L, KeyOk P k) →
    (∀ k ∈ K, KeyOk P k) → ∀ k ∈ foldL d L K, KeyOk P k := by
  intro K L hL hK k hk
  rcases (mem_foldL d K L k).mp hk with h | h
  · exact hL k h
  · exact hK k h

theorem foldI_ok {P : Plan} (d : Bool) (K I : List (DKey × Nat)) (hI : ∀ k ∈ I.map Prod.fst, KeyOk P k)
    (hK : ∀ k ∈ K.map Prod.fst, KeyOk P k) : ∀ k ∈ (foldI d I K).map Prod.fst, KeyOk P k := by
  rw [foldI_keys]; exact foldL_ok d _ _ hI hK

theorem foldL_len (d : Bool) (K L : List DKey) : (foldL d L K).length ≤ L.length + K.length :=
  foldL_length d K L

/-- **One collective's completion at a rank**, with its release at a rank that sends nothing
(given the walk theorem for the collective's own list). -/
theorem completion_spec {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} (hG : GroupsOk GI groups P ordOf)
    (hinj : Inj ordOf (KeyOk P)) (fuel : Nat) (q : Group) (hq : q ∈ P)
    (C : CollectiveSpec.Collective) (hk : q.kind = .collective C) (key : Key) (layout : Layout)
    (S : U64) (hcoll : GI.collective groups (ordOf q.name) = ok (key, layout))
    (hco : CollOk q C key layout S) (hn2 : 2 ≤ C.n)
    (hknown : ∀ nm ∈ q.after, ∃ q' ∈ P, q'.name = nm)
    (IH : FollowRef GI groups P ordOf fuel q)
    (rank : U32) (hr : rank.val < C.n) (host : U64) (hh : q.hosts[rank.val]! = host.val)
    (hown : OwnOk P q C rank.val) (direct : Slice String) (d : Bool) (st : St) (w : Waits)
    (hrel : Rel ordOf st w) (hst : StOk P st)
    (roomL : (stepC P fuel direct.val d q C rank.val host.val st).1.length + C.n + C.c + 1 < Usize.max)
    (roomI : (stepC P fuel direct.val d q C rank.val host.val st).2.length + C.n + C.c + 1 < Usize.max) :
    ∃ res, scenario.compile.entries.completion GI groups (ordOf q.name) rank (direct, d) w = ok res ∧
      Out ordOf (stepC P fuel direct.val d q C rank.val host.val st) res := by
  have hCn : C.n = key.flow_count.val := by rw [hco.spec]; rfl
  have hCa : C.algorithm = algOf key.algorithm := by rw [hco.spec]; rfl
  have ext := stepC_ext P fuel direct.val d q C rank.val host.val st
  have own_len1 := foldL_len d (sentAt q.name C rank.val) st.1
  have st1le : st.1.length ≤ (stepC P fuel direct.val d q C rank.val host.val st).1.length :=
    ((foldL_prefix d _ _).trans ext.1).length_le
  have st2le : st.2.length ≤ (stepC P fuel direct.val d q C rank.val host.val st).2.length :=
    ((foldI_prefix d _ _).trans ext.2).length_le
  rw [scenario.compile.entries.completion.eq_def]
  simp only [hcoll, bind_ok, uncurry_apply_pair, lift]
  -- The step is the own keys unless the rank of an all-to-all sends nothing.
  have notA' : ∀ (h : C.algorithm = .allToAll → SeededSpec.sends C.pairs C.n rank.val ≠ []),
      stepC P fuel direct.val d q C rank.val host.val st =
        (foldL d st.1 (sentAt q.name C rank.val), foldI d st.2 (receivedAt q.name C rank.val)) := by
    intro h; unfold stepC; rw [if_neg (fun e => h e.1 e.2)]
  have notA : C.algorithm ≠ .allToAll → stepC P fuel direct.val d q C rank.val host.val st =
      (foldL d st.1 (sentAt q.name C rank.val), foldI d st.2 (receivedAt q.name C rank.val)) := by
    intro h; unfold stepC; rw [if_neg (fun e => h e.1)]
  cases ha : key.algorithm with
  | SendRecv =>
    have hs : C.algorithm = .sendRecv := by rw [hCa, ha]; rfl
    rw [notA (by rw [hs]; decide)]
    have n2 : C.n = 2 := by rw [hCn]; exact hco.admitted.pair ha
    have msgk := final_key_eq ordOf q.name (ordOf q.name) rfl .sendRecv 0#u32 0#u32 1#u32
    simp only [phaseOf] at msgk
    rw [msgk]
    simp only [bind_ok]
    obtain ⟨wl, wi, wb⟩ := w
    simp only [uncurry_apply_pair]
    have sent : sentAt q.name C rank.val = if rank.val = 0 then
        [.stage q.name ⟨.sendRecv, 0, 0, 1⟩] else [] := by unfold sentAt; rw [hs]
    have recv : receivedAt q.name C rank.val = if rank.val = 1 then
        [(.stage q.name ⟨.sendRecv, 0, 0, 1⟩, C.total)] else [] := by unfold receivedAt; rw [hs]
    have hmk : KeyOk P (.stage q.name ⟨.sendRecv, (0#u32 : U32).val, (0#u32 : U32).val,
        (1#u32 : U32).val⟩) := by
      have := hown.1 (.stage q.name ⟨.sendRecv, 0, 0, 1⟩)
      by_cases r0 : rank.val = 0
      · exact this (by rw [sent, if_pos r0]; simp)
      · have r1 : rank.val = 1 := by omega
        exact hown.2 _ (by rw [recv, if_pos r1]; simp)
    by_cases r0 : rank = 0#u32
    · rw [if_pos r0]
      have r0' : rank.val = 0 := by rw [r0]; rfl
      rw [sent, recv, if_pos r0', if_neg (by omega)]
      obtain ⟨f, pk, hi, -, hv⟩ := insert_toR hinj wl st.1 hrel.1 hst.1 _ hmk d (by omega)
      simp only [hi, bind_ok, uncurry_apply_pair]
      exact ⟨_, rfl, out_ok ⟨by rw [hv]; simp [foldL], by simpa [foldI] using hrel.2.1,
        by simpa [foldI] using hrel.2.2⟩⟩
    · rw [if_neg r0]
      have r1 : rank.val = 1 := by
        have : rank.val ≠ 0 := fun h => r0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      rw [sent, recv, if_neg (by omega), if_pos r1]
      have tb := total_bytes_eq key S hco.admitted.bytes
      simp only [tb, bind_ok]
      obtain ⟨res, hres, hout⟩ := inbound_one hinj st (wl, wi, wb) hrel hst _ hmk S d (by omega)
      refine ⟨res, hres, ?_⟩
      have tot : C.total = S.val := by rw [hco.spec]; rfl
      simp only [foldL, foldI]
      rw [tot]; exact hout
  | RingAllReduce | AllGather | ReduceScatter =>
    have hring : (algOf key.algorithm).phases ≠ [] := by
      rw [ha]; simp [algOf, CollectiveSpec.Algorithm.phases]
    rw [notA (by rw [hCa, ha]; decide)]
    simp only
    obtain ⟨res, hres, hout⟩ := ring_completion_spec hinj q C key layout S hco hring hn2 rank hr d
      (fun k hk => by
        refine ⟨hown.1 _ ?_, hown.2 _ ?_⟩
        · rw [← ringSent_zero _ _ _ (by rw [hCa]; exact hring)]
          unfold ringSent; simp; omega
        · rw [← ringRecv_zero _ _ _ (by rw [hCa]; exact hring)]
          unfold ringRecv; simp; omega)
      st w hrel hst (by
        have := (foldL_prefix d (sentAt q.name C rank.val) st.1).length_le
        rw [notA (by rw [hCa, ha]; decide)] at roomL; simp only at roomL; omega)
        (by
        have := (foldI_prefix d (receivedAt q.name C rank.val) st.2).length_le
        rw [notA (by rw [hCa, ha]; decide)] at roomI; simp only at roomI; omega)
    exact ⟨res, hres, hout⟩
  | AllToAll =>
    have ha' : C.algorithm = .allToAll := by rw [hCa, ha]; rfl
    obtain ⟨wl, wi, wb⟩ := w
    simp only [uncurry_apply_pair]
    have ownOk : StOk P (foldL d st.1 (sentAt q.name C rank.val),
        foldI d st.2 (receivedAt q.name C rank.val)) :=
      ⟨foldL_ok d _ _ hst.1 hown.1, foldI_ok d _ _ hst.2 hown.2⟩
    obtain ⟨any, pkL, hsends, hany, pkLv, res, hrec, hok, herr⟩ := a2a_own_spec hinj q C key layout
      S hco ha' rank hr d hown st (wl, wi, wb) hrel hst (by omega) (by omega)
    simp only [hsends, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hrec,
      uncurry_apply_pair]
    obtain ⟨r1, recs⟩ := res
    cases r1 with
    | Err e =>
      have hgt : U64.max < isum (foldI d st.2 (receivedAt q.name C rank.val)) := by
        by_contra hle
        obtain ⟨pkI, b, hres, -⟩ := hok (by omega)
        cases hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from]
      refine ⟨.Err (), by simp, fun h => ?_, fun _ => rfl⟩
      exact absurd h (Nat.not_le.mpr (Nat.lt_of_lt_of_le hgt (isum_prefix ext.2)))
    | Ok u =>
      obtain ⟨pkI, b, hres, pkIv, bv⟩ := hok (by
        by_contra hgt
        have := herr (by omega)
        simp at this)
      cases hres
      try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair]
      have relOwn : Rel ordOf (foldL d st.1 (sentAt q.name C rank.val),
          foldI d st.2 (receivedAt q.name C rank.val)) (pkL, pkI, b) := ⟨pkLv, pkIv, bv⟩
      by_cases hav : any = true
      · simp only [hav, ite_true]
        rw [notA' (fun _ => (hany.mp hav))]
        exact ⟨_, rfl, out_ok relOwn⟩
      · have hav' : any = false := by cases any <;> simp_all
        simp only [hav', Bool.false_eq_true, ite_false]
        have nos : SeededSpec.sends C.pairs C.n rank.val = [] := by
          by_contra hne; exact hav (hany.mpr hne)
        have zs : stepC P fuel direct.val d q C rank.val host.val st =
            mFollow P fuel direct.val direct.val true q host.val
              (foldL d st.1 (sentAt q.name C rank.val), foldI d st.2 (receivedAt q.name C rank.val)) := by
          unfold stepC; rw [if_pos ⟨ha', nos⟩]
        rw [zs] at roomL roomI ⊢
        obtain ⟨R, hR, hRv⟩ := after_ranks_spec GI groups (fun nm => ∃ q ∈ P, q.name = nm)
          (hostsOf P) hG.tables afterNamesOf hG.names key.after
          (by rw [hco.after]; exact hknown) (alloc.vec.Vec.deref key.sources)
        simp only [hR, bind_ok, lift]
        have hrs : rank.val < key.sources.val.length := by
          have h1 : key.sources.val.length = key.flow_count.val := by
            simpa using hco.admitted.sources
          rw [h1, ← hCn]; exact hr
        have castr : (UScalar.cast .Usize rank).val = rank.val := by
          rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; scalar_tac
        obtain ⟨hst', hhs, hsv⟩ := success (alloc.vec.Vec.index_usize_spec key.sources
          (UScalar.cast .Usize rank) (by rw [castr]; exact hrs))
        simp only [alloc.vec.Vec.index_slice_index, hhs, bind_ok]
        have hhost : hst' = host := by
          apply UScalar.eq_of_val_eq
          have e1 : hst'.val = (ulist key.sources.val)[rank.val]! := by
            rw [hsv]; simp [ulist, List.getElem!_eq_getElem?_getD, castr, List.getElem?_eq_getElem hrs]
          rw [e1, hco.hosts, hh]
        rw [hhost]
        rw [hco.after] at hRv
        have hqh : ulist (alloc.vec.Vec.deref key.sources).val = q.hosts := by
          simpa using hco.hosts
        rw [hqh] at hRv
        exact IH key.after hco.after R hRv rank host (by
            rw [← hqh]; simpa [ulist] using hrs) hh direct direct true _ (pkL, pkI, b) relOwn ownOk
          (by omega) (by omega)

end CollectiveProof
