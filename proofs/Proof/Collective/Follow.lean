import Proof.Collective.Ranks
import Proof.Collective.Resolution
import Proof.Recursive.Volume
import Proof.Hierarchy.Volume
import Proof.Broadcast.Volume
import Proof.Nvls.Volume

/-! The walk over an `after` list (`entries::follow`, `follow_one`, `completion`) against a
list model, by induction on a fuel above the depths of the listed parents. Only parents
need names, so the initial walk also applies to an unnamed dependent. -/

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

/-- A key of a group of the plan, of the group's kind, within the Rust words. -/
def KeyOk (P : Plan) (k : DKey) : Prop :=
  ∃ q ∈ P, keyGroup k = q.name ∧ Fits k ∧
    (match k with
     | .compute _ _ => q.isCompute = true
     | .stage _ _ => q.isCompute = false)

/-- Every key of the state is a key of the plan. -/
def StOk (P : Plan) (st : St) : Prop := (∀ k ∈ st.1, KeyOk P k) ∧ (∀ k ∈ st.2.map Prod.fst, KeyOk P k)

/-- The keys one collective inserts at a rank are keys of the plan. -/
def OwnOk (P : Plan) (q : Group) (C : CollectiveSpec.Collective) (r : Nat) : Prop :=
  (∀ k ∈ sentAt q.name C r, KeyOk P k) ∧ (∀ k ∈ (receivedAt q.name C r).map Prod.fst, KeyOk P k)

/-- Interface to the tree refinement. The separate tree proof supplies the
parent and channel bounds and the result of the actual completion function,
including ordered deduplication and byte overflow. -/
structure TreeCompletion (q : Group) (C : CollectiveSpec.Collective) (key : Key) : Prop where
  channels_lt : (treeProfile C).channels < 2 ^ 32
  parent_lt : ∀ k < (treeProfile C).channels, ∀ r < C.n,
    TreeSpec.parent (treeProfile C) k r < C.n
  run : ∀ {ordOf : String → U64} {P : Plan}, Inj ordOf (KeyOk P) →
    ∀ rank : U32, rank.val < C.n → OwnOk P q C rank.val →
    ∀ (d : Bool) (st : St) (w : Waits), Rel ordOf st w → StOk P st →
    (foldL d st.1 (treeSentAt q.name C rank.val)).length + 1 < Usize.max →
    (foldI d st.2 (treeReceivedAt q.name C rank.val)).length + 1 < Usize.max →
    ∃ res, scenario.compile.trees.completion key (ordOf q.name) rank d w = ok res ∧
      Out ordOf (foldL d st.1 (treeSentAt q.name C rank.val),
        foldI d st.2 (treeReceivedAt q.name C rank.val)) res

/-- A recursive predecessor contributes exactly its last exchange, with
the same deduplication and checked sum as every other predecessor. -/
structure RecursiveCompletion (q : Group) (C : CollectiveSpec.Collective) (key : Key)
    (op : RecursiveSpec.Op) : Prop where
  fits : (RecursiveSpec.Profile.mk op C.n C.total).fits = true
  run : 2 ≤ C.n → ∀ {ordOf : String → U64} {P : Plan}, Inj ordOf (KeyOk P) →
    ∀ rank : U32, rank.val < C.n → OwnOk P q C rank.val →
    ∀ (d : Bool) (st : St) (w : Waits), Rel ordOf st w → StOk P st →
    st.1.length + 1 < Usize.max → st.2.length + 1 < Usize.max →
    ∃ res, scenario.compile.recursive.completion key (ordOf q.name) rank d w = ok res ∧
      Out ordOf (foldL d st.1 (sentAt q.name C rank.val),
        foldI d st.2 (receivedAt q.name C rank.val)) res

/-- A hierarchical group also exits with two events. The final axis
depends on the dimensions, including when just one rail participates. -/
structure HierarchyCompletion (q : Group) (C : CollectiveSpec.Collective) (key : Key) : Prop where
  fits : (hierarchyProfile C).fits = true
  ranks : (hierarchyProfile C).ranks = C.n
  channel : (hierarchyProfile C).channel (hierarchyStride C) < 2^32
  run : 2 ≤ C.n → ∀ {ordOf : String → U64} {P : Plan}, Inj ordOf (KeyOk P) →
    ∀ rank : U32, rank.val < C.n → OwnOk P q C rank.val →
    ∀ (d : Bool) (st : St) (w : Waits), Rel ordOf st w → StOk P st →
    st.1.length + 1 < Usize.max → st.2.length + 1 < Usize.max →
    ∃ res, scenario.compile.hierarchy.completion key (ordOf q.name) rank d w = ok res ∧
      Out ordOf (foldL d st.1 (sentAt q.name C rank.val),
        foldI d st.2 (receivedAt q.name C rank.val)) res

/-- A broadcast exits at a rank after its actual sends and receipts.
A terminal waits for a receipt even if it has no sends. -/
structure BroadcastCompletion (q : Group) (C : CollectiveSpec.Collective) (key : Key) : Prop where
  valid : (broadcastProfile C).valid = true
  run : 2 ≤ C.n → ∀ {ordOf : String → U64} {P : Plan}, Inj ordOf (KeyOk P) →
    ∀ rank : U32, rank.val < C.n → OwnOk P q C rank.val →
    ∀ (d : Bool) (st : St) (w : Waits), Rel ordOf st w → StOk P st →
    (foldL d st.1 (sentAt q.name C rank.val)).length + 1 < Usize.max →
    (foldI d st.2 (receivedAt q.name C rank.val)).length + 1 < Usize.max →
    ∃ res, scenario.compile.broadcast.completion key (ordOf q.name) rank d w = ok res ∧
      Out ordOf (foldL d st.1 (sentAt q.name C rank.val),
        foldI d st.2 (receivedAt q.name C rank.val)) res

/-- NVLS completes at each rank after its multicast sends and receives. -/
structure NvlsCompletion (q : Group) (C : CollectiveSpec.Collective) (key : Key) : Prop where
  valid : (nvlsProfile C).valid = true
  channels : ∀ j < (nvlsProfile C).stripes, nvlsWidth C + j < 2^32
  run : 2 ≤ C.n → ∀ {ordOf : String → U64} {P : Plan}, Inj ordOf (KeyOk P) →
    ∀ rank : U32, rank.val < C.n → OwnOk P q C rank.val →
    ∀ (d : Bool) (st : St) (w : Waits), Rel ordOf st w → StOk P st →
    (foldL d st.1 (sentAt q.name C rank.val)).length + 1 < Usize.max →
    (foldI d st.2 (receivedAt q.name C rank.val)).length + 1 < Usize.max →
    ∃ res, scenario.compile.nvls.completion key (ordOf q.name) rank d w = ok res ∧
      Out ordOf (foldL d st.1 (sentAt q.name C rank.val),
        foldI d st.2 (receivedAt q.name C rank.val)) res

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
  tree : C.algorithm = .treeAllReduce → TreeCompletion q C key
  recursive : ∀ op, C.algorithm = .recursive op → RecursiveCompletion q C key op
  hierarchy : C.algorithm = .hierarchy → HierarchyCompletion q C key
  broadcast : C.algorithm = .broadcast → BroadcastCompletion q C key
  nvls : C.algorithm = .nvls → NvlsCompletion q C key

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
  known : ∀ g ∈ P, ∀ nm ∈ g.after, ∃ q, find P nm = some q ∧ ∀ n, q.ranks = some n → 2 ≤ n
  nodup : ∀ q ∈ P, q.hosts.Nodup
  small : ∀ q ∈ P, q.hosts.length ≤ 2 ^ 31
  down : ∀ g ∈ P, ∀ nm ∈ g.after, depth nm < depth g.name

/-- A bound from the parent list alone. No lookup of the dependent is needed. -/
def entryDepth (depth : String → Nat) : List String → Nat
  | [] => 0
  | x :: xs => max (depth x + 1) (entryDepth depth xs)

theorem entryDepth_le {depth : String → Nat} {xs : List String} {fuel : Nat} :
    entryDepth depth xs ≤ fuel ↔ ∀ nm ∈ xs, depth nm < fuel := by
  induction xs with
  | nil => simp [entryDepth]
  | cons x xs ih => simp [entryDepth, ih]

/-- Facts needed at a single walk. The initial group can be unnamed. After following an
edge, the named parent's facts come from the plan. -/
structure WalkOk (P : Plan) (depth : String → Nat) (X : Group) (fuel : Nat) : Prop where
  hosts : X.hosts.Nodup
  known : ∀ nm ∈ X.after, ∃ q, find P nm = some q ∧ ∀ n, q.ranks = some n → 2 ≤ n
  down : ∀ nm ∈ X.after, depth nm < fuel

theorem find_mem {P : Plan} {nm : String} {q : Group} (h : find P nm = some q) :
    q ∈ P ∧ q.name = nm := by
  unfold find at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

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
  cases ha : C.algorithm <;> simp_all [List.range_eq_range', CollectiveSpec.Algorithm.phases]

theorem ringRecv_zero (nm : String) (C : CollectiveSpec.Collective) (r : Nat)
    (h : C.algorithm.phases ≠ []) : ringRecv nm C r 0 = receivedAt nm C r := by
  unfold ringRecv receivedAt
  have : C.algorithm ≠ .allToAll ∧ C.algorithm ≠ .sendRecv := by
    constructor <;> intro e <;> rw [e] at h <;> simp [CollectiveSpec.Algorithm.phases] at h
  cases ha : C.algorithm <;> simp_all [List.range_eq_range', CollectiveSpec.Algorithm.phases]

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
    (by have := hco.admitted.message (CollectiveSpec.Algorithm.standard_of_ring hring); rw [hspec] at *; exact this (by omega))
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

/-- The walk theorem for one group `X` at one fuel. Each step inserts at most one key
per channel or per rank in each list. Both lists remain prefixes of their final values, so
the same bound suffices at every step, including in recursive walks. -/
def FollowRef {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G) (P : Plan)
    (ordOf : String → U64) (fuel : Nat) (X : Group) : Prop :=
  ∀ (a : Option scenario.compile.AfterGroups), afterNamesOf a = X.after →
  ∀ (R : scenario.compile.entries.AfterRanks), RanksIs GI groups (hostsOf P) X.after X.hosts R →
  ∀ (rank : U32) (host : U64), rank.val < X.hosts.length → X.hosts[rank.val]! = host.val →
  ∀ (skip direct : Slice String) (d : Bool) (st : St) (w : Waits),
    Rel ordOf st w → StOk P st →
    (mFollow P fuel skip.val direct.val d X host.val st).1.length + 2 ^ 31 < Usize.max →
    (mFollow P fuel skip.val direct.val d X host.val st).2.length + 2 ^ 31 < Usize.max →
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

theorem collOk_n {q : Group} {C : CollectiveSpec.Collective} {key : Key} {layout : Layout} {S : U64}
    (hco : CollOk q C key layout S) : C.n ≤ 2 ^ 31 := by
  rw [hco.spec]; exact hco.admitted.small

theorem collOk_c {q : Group} {C : CollectiveSpec.Collective} {key : Key} {layout : Layout} {S : U64}
    (hco : CollOk q C key layout S) : C.c ≤ 2 ^ 31 := by
  rw [hco.spec]
  simp only [CollectiveSpec.Collective.c, CollectiveSpec.Collective.rings, specOf]
  have hn := hco.admitted.narrow
  by_cases hc : channelsOf key = [] <;> simp [hc] <;> omega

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
    (roomL : (stepC P fuel direct.val d q C rank.val host.val st).1.length + 2 ^ 31 < Usize.max)
    (roomI : (stepC P fuel direct.val d q C rank.val host.val st).2.length + 2 ^ 31 < Usize.max) :
    ∃ res, scenario.compile.entries.completion GI groups (ordOf q.name) rank (direct, d) w = ok res ∧
      Out ordOf (stepC P fuel direct.val d q C rank.val host.val st) res := by
  have hCn : C.n = key.flow_count.val := by rw [hco.spec]; rfl
  have hCa : C.algorithm = algOf key.algorithm := by rw [hco.spec]; rfl
  have hn31 := collOk_n hco
  have hc31 := collOk_c hco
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
  | RecursiveAllReduce | RecursiveReduceScatter | RecursiveAllGather =>
    have ht : ∃ op, C.algorithm = .recursive op := by rw [hCa, ha]; exact ⟨_, rfl⟩
    obtain ⟨op, hop⟩ := ht
    rw [notA (by rw [hop]; simp)]
    exact (hco.recursive op hop).run hn2 hinj rank hr hown d st w hrel hst (by omega) (by omega)
  | NvlsAllReduce =>
    have ht : C.algorithm = .nvls := by rw [hCa, ha]; rfl
    rw [notA (by rw [ht]; decide)] at roomL roomI ⊢
    dsimp only at roomL roomI
    exact (hco.nvls ht).run hn2 hinj rank hr hown d st w hrel hst (by omega) (by omega)
  | Broadcast =>
    have ht : C.algorithm = .broadcast := by rw [hCa, ha]; rfl
    rw [notA (by rw [ht]; decide)] at roomL roomI ⊢
    dsimp only at roomL roomI
    exact (hco.broadcast ht).run hn2 hinj rank hr hown d st w hrel hst (by omega) (by omega)
  | HierarchicalAllReduce =>
    have ht : C.algorithm = .hierarchy := by rw [hCa, ha]; rfl
    rw [notA (by rw [ht]; decide)]
    exact (hco.hierarchy ht).run hn2 hinj rank hr hown d st w hrel hst (by omega) (by omega)
  | TreeAllReduce =>
    have ht : C.algorithm = .treeAllReduce := by rw [hCa, ha]; rfl
    rw [notA (by rw [ht]; decide)] at roomL roomI ⊢
    simp only [sentAt, receivedAt, ht] at roomL roomI ⊢
    exact (hco.tree ht).run hinj rank hr hown d st w hrel hst (by omega) (by omega)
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

/-- One name's step of the model. -/
noncomputable def mStep (P : Plan) (fuel : Nat) (skip direct : List String) (d : Bool) (h : Nat)
    (st : St) (nm : String) : St :=
  open Classical in
  if nm ∈ skip then st else
  match find P nm with
  | none => st
  | some q =>
    match rankIn q.hosts h with
    | none => st
    | some r =>
      match q.kind with
      | .compute => (insL d st.1 (.compute q.name r), st.2)
      | .collective C => stepC P fuel direct d q C r h st

theorem mFollow_succ (P : Plan) (fuel : Nat) (skip direct : List String) (d : Bool) (X : Group)
    (h : Nat) (st : St) :
    mFollow P (fuel + 1) skip direct d X h st = X.after.foldl (mStep P fuel skip direct d h) st :=
  rfl

theorem mStep_ext (P : Plan) (fuel : Nat) (skip direct : List String) (d : Bool) (h : Nat)
    (st : St) (nm : String) : Ext st (mStep P fuel skip direct d h st nm) := by
  unfold mStep; split
  · exact Ext.refl _
  · split
    · exact Ext.refl _
    · split
      · exact Ext.refl _
      · split
        · exact ⟨insL_prefix _ _ _, List.prefix_refl _⟩
        · exact Ext.trans (b := (foldL d st.1 _, foldI d st.2 _))
            ⟨foldL_prefix _ _ _, foldI_prefix _ _ _⟩ (stepC_ext _ _ _ _ _ _ _ _ _)

theorem stageOk {P : Plan} {q : Group} (hq : q ∈ P) (C : CollectiveSpec.Collective)
    (hk : q.kind = .collective C) (pos : CollectiveSpec.Position) (h1 : pos.channel < 2 ^ 32)
    (h2 : pos.rank < 2 ^ 32) (h3 : pos.step < 2 ^ 32) : KeyOk P (.stage q.name pos) :=
  ⟨q, hq, rfl, ⟨h1, h2, h3⟩, by simp [Group.isCompute, hk]⟩

private theorem treeStageOk {P : Plan} {q : Group} (hq : q ∈ P)
    {C : CollectiveSpec.Collective} (hk : q.kind = .collective C) {key : Key}
    (ht : TreeCompletion q C key) (hn : C.n ≤ 2 ^ 31) (e : TreeSpec.Edge)
    (hch : e.channel < (treeProfile C).channels) (hc : e.child < C.n) :
    KeyOk P (.stage q.name (treePosition (treeProfile C) e)) := by
  apply stageOk hq C hk
  · exact Nat.lt_trans hch ht.channels_lt
  · have hp := ht.parent_lt e.channel hch e.child hc
    simp only [treePosition, TreeSpec.Edge.source]
    split <;> omega
  · exact Nat.lt_trans (Nat.mod_lt _ (show 0 < C.n by omega)) (show C.n < 2 ^ 32 by omega)

private theorem recursiveStageOk {P : Plan} {q : Group} (hq : q ∈ P)
    {C : CollectiveSpec.Collective} (hk : q.kind = .collective C) {op : RecursiveSpec.Op}
    (hn : C.n ≤ 2 ^ 31) {e : RecursiveSpec.Edge}
    (he : e ∈ RecursiveSpec.edges ⟨op, C.n, C.total⟩) :
    KeyOk P (.stage q.name (recursivePosition e)) := by
  obtain ⟨_, hr, _, hs⟩ := RecursiveSpec.mem_edges.mp he
  change e.rank < C.n at hr
  change e.step ≤ C.n.log2 at hs
  have hlog := Nat.log2_le_self C.n
  exact stageOk hq C hk _ (by simp [recursivePosition]) (by simp only [recursivePosition]; omega)
    (by simp only [recursivePosition]; omega)

private theorem hierarchyStageOk {P : Plan} {q : Group} (hq : q ∈ P)
    {C : CollectiveSpec.Collective} (hk : q.kind = .collective C) {k : Key}
    (ht : HierarchyCompletion q C k) {e : HierarchySpec.Edge}
    (he : e ∈ HierarchySpec.edges (hierarchyProfile C)) :
    KeyOk P (.stage q.name (hierarchyPosition (hierarchyProfile C) (hierarchyStride C) e)) := by
  obtain ⟨hr, _, hs⟩ := HierarchySpec.mem_edges.mp he
  have hrank := HierarchySpec.rank_limit ht.fits
  have hstep := HierarchySpec.step_bound ht.fits
  exact stageOk hq C hk _ ht.channel (by simp only [hierarchyPosition]; omega)
    (by simp only [hierarchyPosition]; omega)

private theorem broadcastStageOk {P : Plan} {q : Group} (hq : q ∈ P)
    {C : CollectiveSpec.Collective} (hk : q.kind = .collective C) {k : Key}
    (ht : BroadcastCompletion q C k) {e : BroadcastSpec.Edge}
    (he : e ∈ BroadcastSpec.edges (broadcastProfile C)) :
    KeyOk P (.stage q.name (broadcastPosition e)) := by
  obtain ⟨hc,hr,_⟩ := BroadcastSpec.mem_edges.mp he
  have hs := (BroadcastSpec.step_bounds ht.valid he).2
  have hn := BroadcastSpec.rank_bound ht.valid
  exact stageOk hq C hk _ (lt_trans hc (BroadcastSpec.channel_bound ht.valid))
    (lt_trans hr hn) (lt_trans hs hn)

private theorem nvlsStageOk {P : Plan} {q : Group} (hq : q ∈ P)
    {C : CollectiveSpec.Collective} (hk : q.kind = .collective C) {k : Key}
    (ht : NvlsCompletion q C k) {j i : Nat} (hj : j < (nvlsProfile C).stripes)
    (hi : i < C.n) (ne : i ≠ (nvlsProfile C).head j) :
    KeyOk P (.stage q.name (nvlsPosition (nvlsProfile C) (nvlsWidth C) (.deliver j i))) := by
  have n := NvlsSpec.rank_bound ht.valid
  have h := NvlsSpec.head_lt ht.valid j
  exact stageOk hq C hk _ (ht.channels j hj) (h.trans n)
    ((NvlsSpec.step_bounds h hi ne).2.trans n)

/-- A collective's own completion keys at a rank are keys of the plan. -/
theorem ownOk_of {P : Plan} {q : Group} (hq : q ∈ P) {C : CollectiveSpec.Collective}
    (hk : q.kind = .collective C) {key : Key} {layout : Layout} {S : U64}
    (hco : CollOk q C key layout S) (r : Nat) (hr : r < C.n) : OwnOk P q C r := by
  have hn := collOk_n hco
  have hc := collOk_c hco
  constructor
  · intro k hm
    unfold sentAt at hm
    split at hm
    · obtain ⟨⟨a, st, t, b⟩, hx, rfl⟩ := List.mem_map.mp hm
      have := (AllToAllProof.mem_sends _ _ _ _ _ _ _).mp hx
      exact stageOk hq C hk _ (by simp) (by simp; omega) (by simp; omega)
    · split at hm
      · simp at hm; subst hm; exact stageOk hq C hk _ (by simp) (by simp) (by simp)
      · simp at hm
    · have ht := hco.tree (by assumption)
      simp only [treeSentAt, hr, ↓reduceIte] at hm
      obtain ⟨ch, hch, hmap⟩ := List.mem_flatMap.mp hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmap
      have hlt := List.mem_range.mp hch
      unfold treeSentOn at he
      rcases List.mem_append.mp he with hup | hdown
      · split at hup
        · simp at hup
        · obtain rfl := List.mem_singleton.mp hup
          exact treeStageOk hq hk ht hn _ hlt hr
      · obtain ⟨child, hc, rfl⟩ := List.mem_map.mp hdown
        exact treeStageOk hq hk ht hn _ hlt (List.mem_range.mp (List.mem_filter.mp hc).1)
    · rename_i op hop
      have hf := (hco.recursive op hop).fits
      unfold recursiveSentAt at hm
      by_cases h : (RecursiveSpec.Profile.mk op C.n C.total).depth = 0
      · simp [RecursiveSpec.last, h] at hm
      obtain ⟨a, b, hl, ha, _⟩ := RecursiveSpec.last_pair hf hr (Nat.pos_of_ne_zero h)
      simp [hl] at hm
      subst k
      exact recursiveStageOk hq hk hn ha
    · have ht := hco.hierarchy (by assumption)
      unfold hierarchySentAt at hm
      by_cases h : (hierarchyProfile C).steps = 0
      · simp [HierarchySpec.last, h] at hm
      obtain ⟨a, b, hl, ha, _⟩ := HierarchySpec.last_pair ht.fits
        (ht.ranks.symm ▸ hr : r < (hierarchyProfile C).ranks) (Nat.pos_of_ne_zero h)
      simp [hl] at hm
      subst k
      exact hierarchyStageOk hq hk ht ha
    · have ht := hco.broadcast (by assumption)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      exact broadcastStageOk hq hk ht ((BroadcastSpec.mem_sends (p := broadcastProfile C) hr).mp he).1
    · have ht := hco.nvls (by assumption)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      obtain ⟨j,hj,returns⟩ := List.mem_flatMap.mp he
      split at returns
      · obtain ⟨i,hi,ne,rfl⟩ := NvlsSpec.mem_returns.mp returns
        exact nvlsStageOk hq hk ht (List.mem_range.mp hj) hi ne
      · simp at returns
    · obtain ⟨kk, hkk, rfl⟩ := List.mem_map.mp hm
      simp at hkk
      exact stageOk hq C hk _ (by simp; omega) (by simp; omega) (by simp; omega)
  · intro k hm
    obtain ⟨m, hmm, rfl⟩ := List.mem_map.mp hm
    unfold receivedAt at hmm
    split at hmm
    · obtain ⟨⟨a, st, t, b⟩, hx, rfl⟩ := List.mem_map.mp hmm
      have := (AllToAllProof.mem_receipts _ _ _ _ _ _ _).mp hx
      have : a < C.n := by rw [this.2.2.2.1]; exact Nat.mod_lt _ (by omega)
      exact stageOk hq C hk _ (by simp) (by simp; omega) (by simp; omega)
    · split at hmm
      · simp at hmm; subst hmm; exact stageOk hq C hk _ (by simp) (by simp) (by simp)
      · simp at hmm
    · have ht := hco.tree (by assumption)
      simp only [treeReceivedAt, hr, ↓reduceIte] at hmm
      obtain ⟨ch, hch, hmap⟩ := List.mem_flatMap.mp hmm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmap
      unfold treeReceivedOn at he
      split at he
      · simp at he
      · obtain rfl := List.mem_singleton.mp he
        exact treeStageOk hq hk ht hn _ (List.mem_range.mp hch) hr
    · rename_i op hop
      have hf := (hco.recursive op hop).fits
      unfold recursiveReceivedAt at hmm
      by_cases h : (RecursiveSpec.Profile.mk op C.n C.total).depth = 0
      · simp [RecursiveSpec.last, h] at hmm
      obtain ⟨a, b, hl, _, hb, _⟩ := RecursiveSpec.last_pair hf hr (Nat.pos_of_ne_zero h)
      simp [hl] at hmm
      subst m
      exact recursiveStageOk hq hk hn hb
    · have ht := hco.hierarchy (by assumption)
      unfold hierarchyReceivedAt at hmm
      by_cases h : (hierarchyProfile C).steps = 0
      · simp [HierarchySpec.last, h] at hmm
      obtain ⟨a, b, hl, _, hb, _⟩ := HierarchySpec.last_pair ht.fits
        (ht.ranks.symm ▸ hr : r < (hierarchyProfile C).ranks) (Nat.pos_of_ne_zero h)
      simp [hl] at hmm
      subst m
      exact hierarchyStageOk hq hk ht hb
    · have ht := hco.broadcast (by assumption)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmm
      exact broadcastStageOk hq hk ht ((BroadcastSpec.mem_receipts ht.valid hr).mp he).1
    · have ht := hco.nvls (by assumption)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmm
      obtain ⟨j,hj,eq⟩ := List.mem_filterMap.mp he
      split at eq
      · contradiction
      · cases eq
        exact nvlsStageOk hq hk ht (List.mem_range.mp hj) hr (by assumption)
    · obtain ⟨kk, hkk, rfl⟩ := List.mem_map.mp hmm
      simp at hkk
      have hp : CollectiveSpec.prev (C.rings.getD kk []) C.n r < C.n :=
        CollectiveProof.prev_lt (hco.agrees.orders kk hkk) hr
      exact stageOk hq C hk _ (by simp only; omega) (by simp only; omega) (by simp only; omega)

theorem rankIn_some {hosts : List Nat} {h r : Nat} (e : rankIn hosts h = some r) :
    r < hosts.length ∧ hosts[r]! = h := by
  unfold rankIn at e
  split at e
  · next hm =>
    cases e
    refine ⟨List.idxOf_lt_length_of_mem hm, ?_⟩
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm)]
  · cases e

theorem collOk_len {q : Group} {C : CollectiveSpec.Collective} {key : Key} {layout : Layout}
    {S : U64} (hco : CollOk q C key layout S) : q.hosts.length = C.n := by
  have e : C.n = key.flow_count.val := by rw [hco.spec]; rfl
  rw [e, ← hco.hosts]; simpa [ulist] using hco.admitted.sources

/-- **One name of the walk.** -/
theorem follow_one_spec {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (fuel : Nat)
    (IH : ∀ q ∈ P, depth q.name < fuel → FollowRef GI groups P ordOf fuel q)
    (X : Group) (hX : WalkOk P depth X fuel)
    (names : Slice String) (hn : names.val = X.after)
    (R : scenario.compile.entries.AfterRanks) (hR : RanksIs GI groups (hostsOf P) X.after X.hosts R)
    (rank : U32) (host : U64) (hr : rank.val < X.hosts.length) (hh : X.hosts[rank.val]! = host.val)
    (skip direct : Slice String) (d : Bool) (index : Usize) (hi : index.val < names.val.length)
    (st : St) (w : Waits) (hrel : Rel ordOf st w) (hst : StOk P st)
    (roomL : (mStep P fuel skip.val direct.val d host.val st (names.val[index.val])).1.length + 2 ^ 31
      < Usize.max)
    (roomI : (mStep P fuel skip.val direct.val d host.val st (names.val[index.val])).2.length + 2 ^ 31
      < Usize.max) :
    ∃ res, scenario.compile.entries.follow_one GI groups (names, R, skip) index (rank, host)
        (direct, d) w = ok res ∧
      Out ordOf (mStep P fuel skip.val direct.val d host.val st (names.val[index.val])) res := by
  unfold scenario.compile.entries.follow_one
  simp only [uncurry_apply_pair]
  obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec names index (by simpa [Slice.length]))
  rw [← xv] at roomL roomI ⊢
  simp only [hx, bind_ok]
  have xmem : x ∈ X.after := by rw [← hn, xv]; exact List.getElem_mem _
  obtain ⟨b, hb, bv⟩ := hG.lists skip x
  simp only [hb, bind_ok]
  by_cases hs : x ∈ skip.val
  · have : b = true := bv.mpr hs
    simp only [this, ite_true]
    have e : mStep P fuel skip.val direct.val d host.val st x = st := by
      unfold mStep; rw [if_pos hs]
    rw [e]; exact ⟨_, rfl, out_ok hrel⟩
  · have : b = false := by cases b <;> simp_all
    simp only [this, Bool.false_eq_true, ite_false]
    obtain ⟨q, hfq, htwo⟩ := hX.known x xmem
    obtain ⟨hqP, hqn⟩ := find_mem hfq
    have hHx : hostsOf P x = q.hosts := by unfold hostsOf; rw [hfq]
    have hni : names.val[index.val] = x := by rw [xv]
    obtain ⟨o, ho, ov⟩ := rank_at_spec GI groups (hostsOf P) X.after X.hosts R hR index
      (by rw [← hn]; exact hi) rank host hr (by
        rw [← hh]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr])
      hX.hosts (by
        have : X.after[index.val]'(by rw [← hn]; exact hi) = x := by simp [← hni, hn]
        rw [this, hHx]; exact hP.nodup q hqP)
    have hax : X.after[index.val]'(by rw [← hn]; exact hi) = x := by simp [← hni, hn]
    rw [hax, hHx] at ov
    simp only [ho, bind_ok]
    have mst : mStep P fuel skip.val direct.val d host.val st x =
        (match rankIn q.hosts host.val with
         | none => st
         | some r =>
           match q.kind with
           | .compute => (insL d st.1 (.compute q.name r), st.2)
           | .collective C => stepC P fuel direct.val d q C r host.val st) := by
      unfold mStep; rw [if_neg hs, hfq]
    rw [mst] at roomL roomI ⊢
    cases o with
    | none =>
      have : rankIn q.hosts host.val = none := by simpa using ov.symm
      rw [this]; exact ⟨_, rfl, out_ok hrel⟩
    | some r1 =>
      have hri : rankIn q.hosts host.val = some r1.val := by simpa using ov.symm
      rw [hri] at roomL roomI ⊢
      obtain ⟨r1lt, r1h⟩ := rankIn_some hri
      simp only
      rw [← hqn, hG.group q hqP]
      cases hk : q.kind with
      | compute =>
        have hc : q.isCompute = true := by simp [Group.isCompute, hk]
        simp only [hc, ite_true, bind_ok, uncurry_apply_pair]
        rw [hk] at roomL roomI
        have keyOk : KeyOk P (.compute q.name r1.val) :=
          ⟨q, hqP, rfl, by have := hP.small q hqP; simp [Fits]; omega, hc⟩
        obtain ⟨wl, wi, wb⟩ := w
        have kr : scenario.compile.StageKey.Compute (ordOf q.name) r1 = toR ordOf (.compute q.name r1.val) := by
          simp [toR, u32_of_val]
        rw [kr]
        obtain ⟨f, pk, hins, -, hv⟩ := insert_toR hinj wl st.1 hrel.1 hst.1 _ keyOk d (by
          have := (insL_prefix d st.1 (.compute q.name r1.val)).length_le
          simp only at roomL; omega)
        simp only [hins, bind_ok, uncurry_apply_pair]
        exact ⟨_, rfl, out_ok ⟨hv, hrel.2.1, hrel.2.2⟩⟩
      | collective C =>
        have hc : q.isCompute = false := by simp [Group.isCompute, hk]
        simp only [hc, Bool.false_eq_true, ite_false, bind_ok]
        rw [hk] at roomL roomI
        obtain ⟨key, layout, S, hcoll, hco⟩ := hG.coll q hqP C hk
        have hn2 : 2 ≤ C.n := htwo C.n (by simp [Group.ranks, hk])
        have hdq : depth q.name < fuel := by rw [hqn]; exact hX.down x xmem
        have hlen := collOk_len hco
        exact completion_spec hG hinj fuel q hqP C hk key layout S hcoll hco hn2
          (fun nm hm => by obtain ⟨q', hq', -⟩ := hP.known q hqP nm hm; exact ⟨q', (find_mem hq').1,
            (find_mem hq').2⟩)
          (IH q hqP hdq) r1 (by omega) host r1h (ownOk_of hqP hk hco r1.val (by omega))
          direct d st w hrel hst roomL roomI

theorem mem_insL {d : Bool} {L : List DKey} {x k : DKey} (h : k ∈ insL d L x) : k ∈ L ∨ k = x := by
  unfold insL at h; split at h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · simp at h; exact Or.inr h

/-- The model only adds keys of the plan. -/
theorem mFollow_ok {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) : ∀ (fuel : Nat) (skip direct : List String) (d : Bool) (X : Group)
    (h : Nat) (st : St), StOk P st → StOk P (mFollow P fuel skip direct d X h st)
  | 0, _, _, _, _, _, st, hst => by simpa [mFollow] using hst
  | fuel + 1, skip, direct, d, X, h, st, hst => by
    rw [mFollow_succ]
    induction X.after generalizing st with
    | nil => simpa using hst
    | cons nm rest ih =>
      simp only [List.foldl_cons]
      apply ih
      unfold mStep
      split
      · exact hst
      · split
        · exact hst
        · next q hfq =>
          obtain ⟨hqP, hqn⟩ := find_mem hfq
          split
          · exact hst
          · next r hr =>
            obtain ⟨rlt, -⟩ := rankIn_some hr
            split
            · next hk =>
              refine ⟨fun k hk' => ?_, hst.2⟩
              rcases mem_insL hk' with h1 | h1
              · exact hst.1 k h1
              · subst h1
                exact ⟨q, hqP, rfl, by have := hP.small q hqP; simp [Fits]; omega,
                  by simp [Group.isCompute, hk]⟩
            · next C hk =>
              obtain ⟨key, layout, S, -, hco⟩ := hG.coll q hqP C hk
              have own := ownOk_of hqP hk hco r (by rw [← collOk_len hco]; exact rlt)
              have st1 : StOk P (foldL d st.1 (sentAt q.name C r), foldI d st.2 (receivedAt q.name C r)) :=
                ⟨foldL_ok d _ _ hst.1 own.1, foldI_ok d _ _ hst.2 own.2⟩
              unfold stepC
              split
              · exact mFollow_ok hG hP fuel _ _ _ _ _ _ st1
              · exact st1

theorem mStep_ok {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (fuel : Nat) (skip direct : List String) (d : Bool) (h : Nat) (st : St)
    (nm : String) (hst : StOk P st) : StOk P (mStep P fuel skip direct d h st nm) := by
  have := mFollow_ok hG hP (fuel + 1) skip direct d ⟨"", [], [nm], .compute⟩ h st hst
  rw [mFollow_succ] at this
  simpa using this

/-- **The walk over a list**, from index `index`. -/
theorem follow_loop_spec {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (fuel : Nat)
    (IH : ∀ q ∈ P, depth q.name < fuel → FollowRef GI groups P ordOf fuel q)
    (X : Group) (hX : WalkOk P depth X fuel)
    (names : Slice String) (hn : names.val = X.after)
    (R : scenario.compile.entries.AfterRanks) (hR : RanksIs GI groups (hostsOf P) X.after X.hosts R)
    (rank : U32) (host : U64) (hr : rank.val < X.hosts.length) (hh : X.hosts[rank.val]! = host.val)
    (skip direct : Slice String) (d : Bool) (index : Usize) (st : St) (w : Waits)
    (hi : index.val ≤ names.val.length) (hrel : Rel ordOf st w) (hst : StOk P st)
    (roomL : ((names.val.drop index.val).foldl (mStep P fuel skip.val direct.val d host.val) st).1.length
      + 2 ^ 31 < Usize.max)
    (roomI : ((names.val.drop index.val).foldl (mStep P fuel skip.val direct.val d host.val) st).2.length
      + 2 ^ 31 < Usize.max) :
    ∃ res, scenario.compile.entries.follow_loop GI groups R skip rank host direct d names w index =
        ok res ∧
      Out ordOf ((names.val.drop index.val).foldl (mStep P fuel skip.val direct.val d host.val) st) res := by
  rw [scenario.compile.entries.follow_loop.eq_def]
  by_cases hl : index < Slice.len names
  · simp only [hl, ite_true]
    have hl' : index.val < names.val.length := by simpa [Slice.len] using hl
    have drop : names.val.drop index.val = names.val[index.val] :: names.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hl']
    rw [drop] at roomL roomI ⊢
    simp only [List.foldl_cons] at roomL roomI ⊢
    obtain ⟨st1, hst1⟩ : ∃ st1, st1 = mStep P fuel skip.val direct.val d host.val st
        names.val[index.val] := ⟨_, rfl⟩
    rw [← hst1] at roomL roomI ⊢
    have ext := foldl_ext (mStep P fuel skip.val direct.val d host.val)
      (mStep_ext P fuel skip.val direct.val d host.val) (names.val.drop (index.val + 1)) st1
    obtain ⟨r1, hr1, hout⟩ := follow_one_spec hG hP hinj fuel IH X hX names hn R hR rank host hr hh
      skip direct d index hl' st w hrel hst (by rw [← hst1]; have := ext.1.length_le; omega)
      (by rw [← hst1]; have := ext.2.length_le; omega)
    rw [← hst1] at hout
    simp only [hr1, bind_ok]
    obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := names.property; scalar_tac))
    have i2v' : i2.val = index.val + 1 := by simp at i2v; omega
    by_cases fits : isum st1.2 ≤ U64.max
    · obtain ⟨w1, hw1, rel1⟩ := hout.1 fits
      subst hw1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hi2]
      have := follow_loop_spec hG hP hinj fuel IH X hX names hn R hR rank host hr hh skip direct d
        i2 st1 w1 (by omega) rel1 (by rw [hst1]; exact mStep_ok hG hP fuel _ _ d _ st _ hst)
        (by rw [i2v']; exact roomL) (by rw [i2v']; exact roomI)
      rw [i2v'] at this
      exact this
    · have he := hout.2 (by omega)
      subst he
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from]
      refine ⟨.Err (), by simp, fun h => ?_, fun _ => rfl⟩
      exact absurd h (Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.lt_of_not_le fits)
        (isum_prefix ext.2)))
  · simp only [hl, ite_false]
    have e : names.val.drop index.val = [] := List.drop_eq_nil_of_le (by
      have : ¬ index.val < names.val.length := by simpa [Slice.len] using hl
      omega)
    rw [e] at roomL roomI ⊢
    exact ⟨_, rfl, out_ok hrel⟩
termination_by names.val.length - index.val
decreasing_by all_goals (simp at i2v; omega)

/-- **The walk**, one fuel up from the theorem for the groups it lists. -/
theorem follow_spec {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (fuel : Nat)
    (IH : ∀ q ∈ P, depth q.name < fuel → FollowRef GI groups P ordOf fuel q)
    (X : Group) (hX : WalkOk P depth X fuel) :
    FollowRef GI groups P ordOf (fuel + 1) X := by
  intro a ha R hR rank host hr hh skip direct d st w hrel hst roomL roomI
  unfold scenario.compile.entries.follow
  simp only [uncurry_apply_pair]
  obtain ⟨sl, hsl, slv⟩ := hG.names a
  simp only [hsl, bind_ok]
  rw [ha] at slv
  rw [mFollow_succ] at roomL roomI ⊢
  have e0 : sl.val.drop (0#usize : Usize).val = X.after := by rw [slv]; rfl
  have := follow_loop_spec hG hP hinj fuel IH X hX sl slv R hR rank host hr hh skip direct d 0#usize
    st w (by simp) hrel hst (by rw [e0]; exact roomL) (by rw [e0]; exact roomI)
  rw [e0] at this
  exact this

/-- **The recursive walk for every named group**, at every fuel above its depth. -/
theorem follow_all {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) :
    ∀ fuel, ∀ X ∈ P, depth X.name < fuel → FollowRef GI groups P ordOf fuel X
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, X, hX, h =>
    follow_spec hG hP hinj fuel (follow_all hG hP hinj fuel) X
      ⟨hP.nodup X hX, hP.known X hX, fun nm hm =>
        Nat.lt_of_lt_of_le (hP.down X hX nm hm) (Nat.le_of_lt_succ h)⟩

end CollectiveProof
