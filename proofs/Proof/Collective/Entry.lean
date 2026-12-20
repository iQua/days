import Proof.Collective.Waits
import Proof.Collective.Lowering

/-! The entry of a stage (`entries::entry`, the collective roots' `Entries` impl): the shipped
waits are the specification's `Waits` for every rank, or the `u64` refusal exactly when their
inbound bytes overflow. This discharges the entry premise of the lowering theorems. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints DependencySpec

/-- **The entry of a stage at host `host` (rank `rank` of its group `g`).** The shipped waits are
the model's (or the refusal when its inbound bytes exceed `u64`), and the model's are the
specification's: `Local P g host`, `Inbound P g host`, each once, with their bytes. -/
theorem entry_spec {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (g : Group) (hg : g ∈ P)
    (hnd : g.after.Nodup) (a : Option scenario.compile.AfterGroups) (ha : afterNamesOf a = g.after)
    (R : scenario.compile.entries.AfterRanks) (hR : RanksIs GI groups (hostsOf P) g.after g.hosts R)
    (rank : U32) (host : U64) (hr : rank.val < g.hosts.length) (hh : g.hosts[rank.val]! = host.val)
    (roomL : (mFollow P (depth g.name + 1) [] g.after false g host.val ([], [])).1.length + 2 ^ 33
      < Usize.max)
    (roomI : (mFollow P (depth g.name + 1) [] g.after false g host.val ([], [])).2.length + 2 ^ 33
      < Usize.max) :
    ∃ res, scenario.compile.entries.entry GI groups a R (rank, host) = ok res ∧
      Out ordOf (mFollow P (depth g.name + 1) [] g.after false g host.val ([], [])) res ∧
      DependencySpec.Waits P g host.val (mFollow P (depth g.name + 1) [] g.after false g host.val ([], [])).1
        (mFollow P (depth g.name + 1) [] g.after false g host.val ([], [])).2
        (isum (mFollow P (depth g.name + 1) [] g.after false g host.val ([], [])).2) := by
  unfold scenario.compile.entries.entry
  obtain ⟨sl, hsl, slv⟩ := hG.names a
  rw [ha] at slv
  simp only [hsl, bind_ok, lift]
  have empty : (Array.to_slice (Std.Array.empty String)).val = [] := by
    simp [Array.to_slice, Std.Array.empty]
  have hF := follow_all hG hP hinj (depth g.name + 1) g hg (by omega) a ha R hR rank host hr hh
    (Array.to_slice (Std.Array.empty String)) sl false ([], [])
    (.None, .None, 0#u64) ⟨by simp [keysOf], by simp [keysOf], by simp [isum]⟩
    ⟨by simp, by simp⟩ (by rw [empty, slv]; exact roomL) (by rw [empty, slv]; exact roomI)
  rw [empty, slv] at hF
  obtain ⟨res, hres, hout⟩ := hF
  exact ⟨res, hres, hout, model_waits hG hP g hg hnd (depth g.name + 1) (by omega) host.val⟩

/-- The entries of a collective `q`'s root stages, as `expand_collective` builds them: its
`after` list, its rank tables, its hosts. -/
def RootsOf {G : Type} (groups : G) (key : Key) (R : scenario.compile.entries.AfterRanks) :
    scenario.compile.entries.Entries G :=
  { groups, after := key.after, ranks := R, hosts := alloc.vec.Vec.deref key.sources }

/-- **The roots' entries for every rank.** A collective `q` of an admissible plan gets, at each
rank `r`, the shipped entry `ent r`: the model's waits at its host (or the `u64` refusal), which
are the specification's. -/
theorem roots_entries {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (q : Group) (hq : q ∈ P)
    (hnd : q.after.Nodup) (C : CollectiveSpec.Collective) (hk : q.kind = .collective C)
    (key : Key) (layout : Layout) (S : U64) (hco : CollOk q C key layout S)
    (R : scenario.compile.entries.AfterRanks)
    (hR : scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R)
    (room : ∀ r < C.n, (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], [])).1.length
        + 2 ^ 33 < Usize.max ∧
      (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], [])).2.length + 2 ^ 33
        < Usize.max) :
    ∃ ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow,
      (∀ r : U32, r.val < key.flow_count.val →
        (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
          (RootsOf groups key R) r = ok (ent r.val)) ∧
      ∀ r < C.n, Out ordOf (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], []))
          (ent r) ∧
        DependencySpec.Waits P q q.hosts[r]! (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], [])).1
          (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], [])).2
          (isum (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], [])).2) := by
  have hCn : C.n = key.flow_count.val := by rw [hco.spec]; rfl
  have hlen := collOk_len hco
  have hsrc : key.sources.val.length = key.flow_count.val := by simpa using hco.admitted.sources
  -- The rank tables `expand_collective` builds answer for `q`.
  obtain ⟨R', hR', hRv⟩ := after_ranks_spec GI groups (fun nm => ∃ q ∈ P, q.name = nm) (hostsOf P)
    hG.tables afterNamesOf hG.names key.after (by
      rw [hco.after]; intro nm hm
      obtain ⟨q', hq'⟩ := hP.known q hq nm hm
      exact ⟨q', (find_mem hq').1, (find_mem hq').2⟩) (alloc.vec.Vec.deref key.sources)
  have eR : R = R' := Result.ok_injective (hR.symm.trans hR')
  subst eR
  rw [hco.after] at hRv
  have hqh : ulist (alloc.vec.Vec.deref key.sources).val = q.hosts := by simpa using hco.hosts
  rw [hqh] at hRv
  -- One rank's entry.
  have one : ∀ r : U32, r.val < key.flow_count.val → ∃ res,
      (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
        (RootsOf groups key R) r = ok res ∧
      Out ordOf (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r.val]! ([], [])) res ∧
      DependencySpec.Waits P q q.hosts[r.val]! (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r.val]! ([], [])).1
        (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r.val]! ([], [])).2
        (isum (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r.val]! ([], [])).2) := by
    intro r hr
    simp only [scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow,
      scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow.entry,
      RootsOf, lift, bind_ok]
    have castr : (UScalar.cast .Usize r).val = r.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; scalar_tac
    obtain ⟨hst, hhs, hsv⟩ := success (Slice.index_usize_spec (alloc.vec.Vec.deref key.sources)
      (UScalar.cast .Usize r) (by simp [Slice.length]; rw [hsrc]; exact hr))
    simp only [hhs, bind_ok]
    have hv : hst.val = q.hosts[r.val]! := by
      rw [← hqh, hsv]
      simp [ulist, List.getElem!_eq_getElem?_getD, castr, List.getElem?_eq_getElem (by rw [hsrc]; exact hr)]
    have rr : r.val < q.hosts.length := by rw [hlen, hCn]; exact hr
    obtain ⟨res, hres, hout, hw⟩ := entry_spec hG hP hinj q hq hnd key.after hco.after R hRv r hst rr
      hv.symm (by rw [hv]; exact (room r.val (by rw [hCn]; exact hr)).1)
      (by rw [hv]; exact (room r.val (by rw [hCn]; exact hr)).2)
    rw [hv] at hout hw
    exact ⟨res, hres, hout, hw⟩
  have one' : ∀ n, n < key.flow_count.val → ∃ res,
      (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
        (RootsOf groups key R) (u32 n) = ok res ∧
      Out ordOf (mFollow P (depth q.name + 1) [] q.after false q q.hosts[n]! ([], [])) res ∧
      DependencySpec.Waits P q q.hosts[n]! (mFollow P (depth q.name + 1) [] q.after false q q.hosts[n]! ([], [])).1
        (mFollow P (depth q.name + 1) [] q.after false q q.hosts[n]! ([], [])).2
        (isum (mFollow P (depth q.name + 1) [] q.after false q q.hosts[n]! ([], [])).2) := by
    intro n hn
    have hv : (u32 n).val = n := u32_val n (by have := hco.admitted.small; omega)
    have := one (u32 n) (by rw [hv]; exact hn)
    rw [hv] at this
    exact this
  classical
  refine ⟨fun n => if h : n < key.flow_count.val then Classical.choose (one' n h) else .Err (),
    fun r hr => ?_, fun r hr => ?_⟩
  · simp only [dif_pos hr]
    have spec := (Classical.choose_spec (one' r.val hr)).1
    have e : (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
        (RootsOf groups key R) r =
        (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
        (RootsOf groups key R) (u32 r.val) := by rw [u32_of_val]
    exact e.trans spec
  · have hr' : r < key.flow_count.val := by rw [← hCn]; exact hr
    simp only [dif_pos hr']
    exact (Classical.choose_spec (one' r hr')).2

/-- **A ring's lowering with its roots' entries.** For a ring collective `q` of an admissible
plan, `of`, the count and `expand` lower it as `ring_lowers` states, with each root's waits the
shipped entry, which is the specification's `Waits` at the rank's host. -/
theorem ring_lowers_rooted {G T0 : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (q : Group) (hq : q ∈ P)
    (hnd : q.after.Nodup) (C : CollectiveSpec.Collective) (hk : q.kind = .collective C)
    (key : Key) (layout0 : Layout) (S : U64) (hco : CollOk q C key layout0 S)
    (R : scenario.compile.entries.AfterRanks)
    (hR : scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R)
    (room : ∀ r < C.n, (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], [])).1.length
        + 2 ^ 33 < Usize.max ∧
      (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], [])).2.length + 2 ^ 33
        < Usize.max)
    (MatricesInst : scenario.compile.stages.Matrices T0) (matrices : T0)
    (hring : (algOf key.algorithm).phases ≠ []) (stamp : Stamp)
    (hstamp : stamp.group_size.val = key.flow_count.val) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + (CollectiveSpec.stages (specOf key S.val [])).length ≤ Usize.max) :
    ∃ ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow,
      (∀ r < C.n, Out ordOf (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], []))
          (ent r) ∧
        DependencySpec.Waits P q q.hosts[r]! (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], [])).1
          (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], [])).2
          (isum (mFollow P (depth q.name + 1) [] q.after false q q.hosts[r]! ([], [])).2)) ∧
      ∃ layout, scenario.compile.stages.CollectiveLayout.of MatricesInst key matrices =
          ok (.Ok layout) ∧
        ((CollectiveSpec.stages (specOf key S.val [])).length ≤ U64.max →
          ∃ c, scenario.compile.stages.collective_stage_count key layout = ok c ∧
            c.val = (CollectiveSpec.stages (specOf key S.val [])).length) ∧
        ∃ res, scenario.compile.stages.expand
            (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI)
            flows (key, layout, stamp) (RootsOf groups key R) = ok res ∧
          Expands key S [] stamp ent flows.val (vals res) := by
  obtain ⟨ent, hE, hW⟩ := roots_entries hG hP hinj q hq hnd C hk key layout0 S hco R hR room
  exact ⟨ent, hW, ring_lowers MatricesInst matrices _ (RootsOf groups key R) ent key S
    hco.admitted hE hring stamp hstamp flows hcap⟩

end CollectiveProof
