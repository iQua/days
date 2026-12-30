import Proof.Hierarchy.Declaration
import Proof.Trees.Conformance

/-! From the admitted plan and the host-indexed entry table through
identities::collective. This includes anonymous dependents and calls with
an arbitrary duplicate ordinal, even when the ordinal is not the group ID. -/

namespace HierarchyCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec CollectiveProof
open DependencySpec (Group Plan Follows EntryWaits)
open TreeProof (CompactEntry compact_roots outcome)

abbrev Entries := Nat → core.result.Result Waits Unit

variable {p : Profile} {key : Key} {width : Nat} {grid : Grid} {stride : U32} {S : U64} {stamp : Stamp}
    {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ord : String → U64} {depth : String → Nat}
    {q : Group} {C : CollectiveSpec.Collective} {layout : Layout}
    {ent : Entries} {e : Edge}

def stageKey (p : Profile) (width : Nat) (stamp : Stamp) (e : Edge) : SKey :=
  let pos := DependencySpec.hierarchyPosition p width e
  .Collective stamp.collective stamp.duplicate_ordinal
    (.Message { phase := phaseOf pos.phase, channel := u32 pos.channel, rank := u32 pos.rank, step := u32 pos.step })

theorem key_eq {actual : SKey}
    (h : KeyIs stamp actual (DependencySpec.hierarchyPosition p width e)) :
    actual = stageKey p width stamp e := by
  obtain ⟨⟨phase, ch, r, j⟩, rfl, hp, hc, hr, hj⟩ := h
  simp only at hp hc hr hj
  simp only [stageKey, hp, ← hc, ← hr, ← hj, u32_of_val]

structure Exact (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (p : Profile) (ent : Entries) : Prop where
  model : ∀ r < p.ranks, Out ord (entryModel P depth q q.hosts[r]!) (ent r) ∧
    EntryWaits P q.after q.hosts[r]! (entryModel P depth q q.hosts[r]!).1
      (entryModel P depth q q.hosts[r]!).2 (isum (entryModel P depth q q.hosts[r]!).2)
  compact : ∀ r < p.ranks, ∀ w, ent r = .Ok w → CompactEntry w

noncomputable def demand (P : Plan) (depth : String → Nat) (q : Group) (p : Profile)
    (e : Edge) : Nat :=
  match e.waits p with
  | none => isum (entryModel P depth q q.hosts[e.rank]!).2
  | some (_, b) => (b.chunk p).2

theorem join_iff (p : Profile) (e : Edge) (P : Plan) (depth : String → Nat) (q : Group) :
    e.join p (isum (entryModel P depth q q.hosts[e.rank]!).2) =
      if demand P depth q p e < 2^64 then some (demand P depth q p e) else none := by
  unfold Edge.join demand; cases e.waits p <;> rfl

def Emitted (p : Profile) (width : Nat) (key : Key) (S : U64) (stamp : Stamp) (ent : Entries)
    (e : Edge) (f : Flow) : Prop :=
  ∃ w, WaitsAre stamp ent (stage p width e) w ∧
    Encodes key S (specOf key S.val (dimensions p width)) stamp (stage p width e) w f

/-- Discharge the callback premise using the common plan, without requiring
the current group to have a name. The two guarded entry matches below also
give the rank-size and zero-stage cases of the capacity reservation. -/
theorem rooted (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth) (hq : Follows P q)
    (hnd : q.hosts.Nodup) (hk : q.kind = .collective C) (hco : CollOk q C key layout S)
    {o d i : U64} (hL : GI.collective groups o = ok (key, layout))
    {R : scenario.compile.entries.AfterRanks}
    (hR : scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R)
    (h : Setup p key grid stride (stampOf key o d i) S)
    (room : ∀ r < C.n, (entryModel P depth q q.hosts[r]!).1.length + 2^31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2^31 < Usize.max)
    (flows : Flows) (cap : flows.val.length + (edges p).length ≤ Usize.max) :
    ∃ count ent res, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = (edges p).length ∧ count.val < 2^32 ∧ Exact P depth ord q p ent ∧
      scenario.compile.identities.collective GI groups flows key (o,d,i) = ok (outcome res) ∧
      Runs key S (specOf key S.val (dimensions p stride.val)) (stampOf key o d i) ent
        ((edges p).map (stage p stride.val)) flows.val (vals res) := by
  obtain ⟨count, call, len, small⟩ := count_refines h layout
  obtain ⟨ent, roots, model⟩ := roots_entries hG hP (keyOk_inj hG.ordInj hP.unique)
    q hq hnd C hk key layout S hco R hR room
  have nc : C.n = p.ranks := by rw [hco.spec]; exact h.ranks
  rw [nc] at model
  have exactEntry : Exact P depth ord q p ent := by
    refine ⟨model, fun r hr w hw => ?_⟩
    have val : (u32 r).val = r := u32_val _ (hr.trans ((fits_iff p).mp h.fits).2.2.1)
    have vr : (u32 r).val < key.flow_count.val := by rw [val, h.ranks]; exact hr
    exact compact_roots GI groups key R _ vr w (by rw [roots _ vr, val, hw])
  have hE : Roots (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI)
      (RootsOf groups key R) p ent := fun r hr => roots r (by rw [h.ranks]; exact hr)
  obtain ⟨res, expand, run⟩ := expand_refines h hE layout flows cap
  refine ⟨count, ent, res, call, len, small, exactEntry, ?_, run⟩
  rw [collective_call_spec GI groups flows key o d i S (total_bytes_eq key S h.bytes) R hR key layout hL]
  have hn := h.ranks
  obtain ⟨_, _, narrow, bytes, _⟩ := (fits_iff p).mp h.fits
  have ht := h.total
  by_cases single : key.flow_count.val ≤ 1
  · have stop : key.flow_count ≤ 1#u64 := by scalar_tac
    simp only [scenario.compile.stages.expand, uncurry_apply_pair, stop, ↓reduceIte] at expand
    cases Result.ok_injective expand
    simp [single, outcome]
  · have nz : S.val ≠ 0 := by omega
    have limit : ¬ U32.max < key.flow_count.val := by rw [U32.max_eq]; omega
    unfold stampOf at expand
    simp only [single, nz, or_self, limit, ↓reduceIte, expand, bind_ok]
    cases res <;> rfl

theorem waits_bytes (exactEntry : Exact P depth ord q p ent)
    (he : e ∈ edges p) {w : Waits} (hw : WaitsAre stamp ent (stage p width e) w) :
    w.2.2.val = demand P depth q p e := by
  simp only [WaitsAre, stage, DependencySpec.hierarchyPosition] at hw
  unfold demand
  cases prev : e.waits p with
  | none =>
    rw [prev] at hw
    exact (TreeProof.out_ok (hw ▸ (exactEntry.model _ (mem_edges.mp he).1).1 :
      Out ord (entryModel P depth q q.hosts[e.rank]!) (.Ok w))).2.2
  | some pair =>
    obtain ⟨a,b⟩ := pair
    rw [prev] at hw
    obtain ⟨_,_,_,_,_,_,bytes⟩ := hw
    exact bytes

def FirstRefusal (bytes : Edge → Nat) (es : List Edge) : Prop :=
  ∃ pre e tail, es = pre ++ e :: tail ∧ (∀ x ∈ pre, bytes x < 2^64) ∧
    2^64 ≤ bytes e

/-- The first failure is exactly the first unrepresentable join.
Otherwise the output is the unchanged prefix and one flow per edge. -/
theorem result_spec (exactEntry : Exact P depth ord q p ent)
    {es : List Edge} (inside : es ⊆ edges p) {xs : List Flow} {res}
    (run : Runs key S (specOf key S.val (dimensions p width)) stamp ent (es.map (stage p width)) xs res) :
    match res with
    | .Ok ys => (∀ e ∈ es, demand P depth q p e < 2^64) ∧
        ∃ tail, ys = xs ++ tail ∧ List.Forall₂ (Emitted p width key S stamp ent) es tail
    | .Err _ => FirstRefusal (demand P depth q p) es := by
  induction es generalizing xs res with
  | nil =>
    cases run
    exact ⟨by simp, [], by simp, .nil⟩
  | cons e es ih =>
    have he := inside List.mem_cons_self
    have sub : es ⊆ edges p := fun _ h => inside (List.mem_cons_of_mem _ h)
    cases run with
    | push _ _ _ w f _ hw enc rest =>
      have small : demand P depth q p e < 2^64 := by
        rw [← waits_bytes exactEntry he hw]; scalar_tac
      have tail := ih sub rest
      cases res with
      | Ok ys =>
        obtain ⟨fits, add, eq, paired⟩ := tail
        exact ⟨List.forall_mem_cons.mpr ⟨small,fits⟩, f :: add, by simpa using eq,
          .cons ⟨w,hw,enc⟩ paired⟩
      | Err err =>
        obtain ⟨pre, x, post, eq, fits, large⟩ := tail
        exact ⟨e :: pre, x, post, by rw [eq]; rfl, List.forall_mem_cons.mpr ⟨small,fits⟩, large⟩
    | refuse _ _ _ err entry fail =>
      have prev : e.waits p = none := by
        cases h : e.waits p <;> simp [stage,h] at entry ⊢
      change ent e.rank = .Err err at fail
      refine ⟨[], e, es, rfl, by simp, ?_⟩
      simp only [demand, prev]
      have ready := (exactEntry.model _ (mem_edges.mp he).1).1.1
      rw [fail, U64.max_eq] at ready
      by_contra! below
      obtain ⟨_,impossible,_⟩ := ready (by omega)
      contradiction

end HierarchyCompiler
