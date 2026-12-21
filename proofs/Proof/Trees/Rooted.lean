import Proof.Trees.Bridge

/-! Composition with the dependency plan and actual rank-table lookup. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints TreeSpec CollectiveProof
open DependencySpec (Plan Follows Group EntryWaits)

abbrev Entries := Nat → core.result.Result Waits Unit

variable {p : Profile} {key : Key} {c : U32} {bs : alloc.vec.Vec Branch}
    {stamp : Stamp} {S : U64} {ent : Entries}

theorem out_ok {ord : String → U64} {st : St} {w : Waits} (h : Out ord st (.Ok w)) :
    Rel ord st w := by
  by_cases ok : isum st.2 ≤ U64.max
  · obtain ⟨w', hw', hw⟩ := h.1 ok
    cases hw'; exact hw
  · cases h.2 (by omega)

def ExactEntries (P : Plan) (depth : String → Nat) (ord : String → U64)
    (q : Group) (p : Profile) (ent : Entries) : Prop :=
  ∀ r < p.ranks, Out ord (entryModel P depth q q.hosts[r]!) (ent r) ∧
    EntryWaits P q.after q.hosts[r]! (entryModel P depth q q.hosts[r]!).1
      (entryModel P depth q q.hosts[r]!).2 (isum (entryModel P depth q q.hosts[r]!).2)

/-- Through the actual entry, stage count and flow expansion for both named and
unnamed groups. No assumption about the value returned by an entry is needed. -/
theorem rooted {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ord : String → U64} {depth : String → Nat}
    (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth) (hinj : Inj ord (KeyOk P))
    {q : Group} (hq : Follows P q) (hnd : q.hosts.Nodup)
    {C : CollectiveSpec.Collective} (hk : q.kind = .collective C)
    {layout : Layout} (hco : CollOk q C key layout S)
    {o d i : U64} (hL : GI.collective groups o = ok (key, layout))
    {R : scenario.compile.entries.AfterRanks}
    (hR : scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R)
    (h : Setup p key c bs (stampOf key o d i) S)
    (room : ∀ r < C.n, (entryModel P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max)
    (flows : Flows) (cap : flows.val.length + (edges p).length ≤ Usize.max) :
    ∃ count ent res,
      scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = (edges p).length ∧ count.val < 2^32 ∧
      EntriesOk (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI)
        (RootsOf groups key R) p ent () ∧ ExactEntries P depth ord q p ent ∧
      scenario.compile.identities.collective GI groups flows key (o,d,i) = ok (outcome res) ∧
      Lowered p key S (stampOf key o d i) ent () (edges p) flows.val (vals res) := by
  obtain ⟨count, hcount, hv, hb⟩ := count_refines h layout
  obtain ⟨ent, he, hw⟩ := roots_entries hG hP hinj q hq hnd C hk key layout S hco R hR room
  have nc : C.n = p.ranks := by rw [hco.spec]; exact h.ranks
  rw [nc] at hw room
  rw [h.ranks] at he
  have H : EntriesOk (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI)
      (RootsOf groups key R) p ent () := by
    refine ⟨he, rfl, ?_⟩
    intro r hr w e
    have rel := (hw r hr).1
    rw [e] at rel
    rw [(out_ok rel).2.1, List.length_map, List.length_map]
    have := (room r hr).2
    omega
  obtain ⟨res, hc, hl⟩ := call_refines GI groups flows o d i layout hL R hR h ent H cap
  exact ⟨count, ent, res, hcount, hv, hb, H, hw, hc, hl⟩

/-- The selected entry (no wait on a relay), followed by a representable byte sum. -/
def Ready (p : Profile) (ent : Entries) (e : Edge) : Prop :=
  ∃ w, (if e.entry p then ent (e.source p) else .Ok (.None, .None, 0#u64)) = .Ok w ∧
    (e.join p w.2.2.val).isSome

theorem ready_of_bound (hv : p.Valid) (hf : p.fits = true)
    {bound : Nat} (small : bound + 3 * p.total < 2^64)
    (hent : ∀ r < p.ranks, ∃ w, ent r = .Ok w ∧ w.2.2.val ≤ bound)
    {e : Edge} (he : e ∈ edges p) : Ready p ent e := by
  obtain ⟨w, hw, hsum⟩ := hent _ (endpoints hv he).1
  have sz : (e.stripe p).2 ≤ p.total := by
    have t := (stripe_bounds (bounds hf).2.2.2.1 (mem_edges.mp he).1).2
    unfold Edge.stripe; omega
  cases hg : e.entry p with
  | true =>
    refine ⟨w, by simp [hg, hw], ?_⟩
    have child := Nat.mul_le_mul (children_length_le hv e.channel (e.source p)) sz
    simp [Edge.join, Edge.waits, hg]; omega
  | false =>
    refine ⟨(.None, .None, 0#u64), by simp [hg], ?_⟩
    simp [Edge.join, Edge.waits, hg]; omega

theorem ready_no_error {e : Edge} (h : Ready p ent e)
    (r : WaitsFor stamp p ent () e (.Err ())) : False := by
  obtain ⟨⟨a,b,t⟩, he, hs⟩ := h
  unfold WaitsFor at r
  rw [he] at r
  simp only [Joined] at r
  cases hjoin : e.join p t.val <;> simp [hjoin] at hs r

/-- The output is a prefix followed by exactly one flow per edge, in order. -/
def Emitted (p : Profile) (key : Key) (S : U64) (stamp : Stamp) (ent : Entries)
    (e : Edge) (f : Flow) : Prop :=
  ∃ w, WaitsFor stamp p ent () e (.Ok w) ∧ Message p key S stamp e w f

theorem Lowered.success {es : List Edge} {xs : List Flow} {res : core.result.Result (List Flow) Unit}
    (h : Lowered p key S stamp ent () es xs res) (ready : ∀ e ∈ es, Ready p ent e) :
    ∃ ys, res = .Ok (xs ++ ys) ∧ List.Forall₂ (Emitted p key S stamp ent) es ys := by
  induction h with
  | done => exact ⟨[], by simp, .nil⟩
  | @push e rest xs w f res hw hm _ ih =>
    obtain ⟨tail, out, match'⟩ := ih (fun e he => ready e (List.mem_cons_of_mem _ he))
    exact ⟨f :: tail, by simpa using out, .cons ⟨w,hw,hm⟩ match'⟩
  | refuse hw => exact False.elim (ready_no_error (ready _ (by simp)) hw)

end TreeProof
