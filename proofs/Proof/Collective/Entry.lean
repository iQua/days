import Proof.Collective.Waits
import Proof.Collective.Lowering

/-! The entry of a stage (`entries::entry`, the collective roots' `Entries` impl): the shipped
waits are the specification's `Waits` for every rank, or the `u64` refusal exactly when their
inbound bytes overflow. This discharges the entry premise of the lowering theorems. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints DependencySpec

/-- **The entry of a stage at host `host` (rank `rank` of its group `g`).** The shipped waits are
the model's (or the refusal when its inbound bytes exceed `u64`). The parent list determines
the local keys, inbound keys and bytes, including when `g` has no name.
The entry call needs only uniqueness and lookup, so it applies to a grant
at a receiver even when other ranks have no parent there. -/
theorem entry_spec {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (g : Group)
    (once : g.after.Nodup)
    (known : ∀ nm ∈ g.after, ∃ q, find P nm = some q ∧ ∀ n, q.ranks = some n → 2 ≤ n)
    (hnd : g.hosts.Nodup) (a : Option scenario.compile.AfterGroups) (ha : afterNamesOf a = g.after)
    (R : scenario.compile.entries.AfterRanks) (hR : RanksIs GI groups (hostsOf P) g.after g.hosts R)
    (rank : U32) (host : U64) (hr : rank.val < g.hosts.length) (hh : g.hosts[rank.val]! = host.val)
    (roomL : (entryModel P depth g host.val).1.length + 2 ^ 31 < Usize.max)
    (roomI : (entryModel P depth g host.val).2.length + 2 ^ 31 < Usize.max) :
    ∃ res, scenario.compile.entries.entry GI groups a R (rank, host) = ok res ∧
      Out ordOf (entryModel P depth g host.val) res ∧
      EntryWaits P g.after host.val (entryModel P depth g host.val).1
        (entryModel P depth g host.val).2
        (isum (entryModel P depth g host.val).2) := by
  unfold scenario.compile.entries.entry
  obtain ⟨sl, hsl, slv⟩ := hG.names a
  rw [ha] at slv
  simp only [hsl, bind_ok, lift]
  have empty : (Array.to_slice (Std.Array.empty String)).val = [] := by
    simp [Array.to_slice, Std.Array.empty]
  let f := entryDepth depth g.after
  have hF := follow_spec hG hP hinj f (follow_all hG hP hinj f) g
    ⟨hnd, known, entryDepth_le.mp (Nat.le_refl _)⟩ a ha R hR rank host hr hh
    (Array.to_slice (Std.Array.empty String)) sl false ([], [])
    (.None, .None, 0#u64) ⟨by simp [keysOf], by simp [keysOf], by simp [isum]⟩
    ⟨by simp, by simp⟩ (by rw [empty, slv]; exact roomL) (by rw [empty, slv]; exact roomI)
  rw [empty, slv] at hF
  obtain ⟨res, hres, hout⟩ := hF
  exact ⟨res, hres, hout, model_waits hG hP g once host.val⟩

/-- The entries of a collective `q`'s root stages, as `expand_collective` builds them: its
`after` list, its rank tables, its hosts. -/
def RootsOf {G : Type} (groups : G) (key : Key) (R : scenario.compile.entries.AfterRanks) :
    scenario.compile.entries.Entries G :=
  { groups, after := key.after, ranks := R, hosts := alloc.vec.Vec.deref key.sources }

/-- **Every collective-set member starts without waits.** The set expansion supplies no
`after`. For every in-range rank the extracted root call returns two empty predecessor lists
and zero bytes, without a name, an ordinal, or any allocation headroom for waits. -/
theorem set_member_entries {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} (hG : GroupsOk GI groups P ordOf)
    (key : Key) (ha : key.after = none) (hlen : key.sources.val.length = key.flow_count.val) :
    ∃ R, scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R ∧
      ∀ r : U32, r.val < key.flow_count.val →
        (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
          (RootsOf groups key R) r = ok (.Ok (.None, .None, 0#u64)) := by
  obtain ⟨R, hR, -⟩ := after_ranks_spec GI groups (fun nm => ∃ q ∈ P, q.name = nm) (hostsOf P)
    hG.tables afterNamesOf hG.names key.after (by simp [ha, afterNamesOf])
      (alloc.vec.Vec.deref key.sources)
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨host, hhost, -⟩ := success (Slice.index_usize_spec (alloc.vec.Vec.deref key.sources)
    (UScalar.cast .Usize r) (by simp [Slice.length, hlen, hr]))
  obtain ⟨sl, hn, hv⟩ := hG.names key.after
  have hempty : ¬ (0#usize : Usize) < Slice.len sl := by
    simp [hv, ha, afterNamesOf]
  simp only [scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow.entry,
    RootsOf, lift, hhost, bind_ok, scenario.compile.entries.entry, hn,
    scenario.compile.entries.follow, uncurry_apply_pair]
  rw [scenario.compile.entries.follow_loop.eq_def]
  simp [hempty]

/-- **The roots' entries for every rank.** A named or unnamed collective gets, at each
rank `r`, the shipped entry `ent r`: the model's waits at its host (or the `u64` refusal), which
are the specification's. -/
theorem roots_entries {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (q : Group) (hq : Follows P q)
    (hnd : q.hosts.Nodup) (C : CollectiveSpec.Collective) (_hk : q.kind = .collective C)
    (key : Key) (layout : Layout) (S : U64) (hco : CollOk q C key layout S)
    (R : scenario.compile.entries.AfterRanks)
    (hR : scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R)
    (room : ∀ r < C.n, (entryModel P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max) :
    ∃ ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow,
      (∀ r : U32, r.val < key.flow_count.val →
        (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
          (RootsOf groups key R) r = ok (ent r.val)) ∧
      ∀ r < C.n, Out ordOf (entryModel P depth q q.hosts[r]!) (ent r) ∧
        EntryWaits P q.after q.hosts[r]! (entryModel P depth q q.hosts[r]!).1
          (entryModel P depth q q.hosts[r]!).2
          (isum (entryModel P depth q q.hosts[r]!).2) := by
  have hCn : C.n = key.flow_count.val := by rw [hco.spec]; rfl
  have hlen := collOk_len hco
  have hsrc : key.sources.val.length = key.flow_count.val := by simpa using hco.admitted.sources
  -- The rank tables `expand_collective` builds answer for `q`.
  obtain ⟨R', hR', hRv⟩ := after_ranks_spec GI groups (fun nm => ∃ q ∈ P, q.name = nm) (hostsOf P)
    hG.tables afterNamesOf hG.names key.after (by
      rw [hco.after]; intro nm hm
      obtain ⟨q', hq', -⟩ := hq.known nm hm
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
      Out ordOf (entryModel P depth q q.hosts[r.val]!) res ∧
      EntryWaits P q.after q.hosts[r.val]! (entryModel P depth q q.hosts[r.val]!).1
        (entryModel P depth q q.hosts[r.val]!).2
        (isum (entryModel P depth q q.hosts[r.val]!).2) := by
    intro r hr
    simp only [scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow.entry,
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
    obtain ⟨res, hres, hout, hw⟩ := entry_spec hG hP hinj q hq.once hq.known hnd key.after hco.after R hRv r hst rr
      hv.symm (by rw [hv]; exact (room r.val (by rw [hCn]; exact hr)).1)
      (by rw [hv]; exact (room r.val (by rw [hCn]; exact hr)).2)
    rw [hv] at hout hw
    exact ⟨res, hres, hout, hw⟩
  have one' : ∀ n, n < key.flow_count.val → ∃ res,
      (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
        (RootsOf groups key R) (u32 n) = ok res ∧
      Out ordOf (entryModel P depth q q.hosts[n]!) res ∧
      EntryWaits P q.after q.hosts[n]! (entryModel P depth q q.hosts[n]!).1
        (entryModel P depth q q.hosts[n]!).2
        (isum (entryModel P depth q q.hosts[n]!).2) := by
    intro n hn
    have hv : (u32 n).val = n := u32_val n (by have := hco.admitted.small; omega)
    have := one (u32 n) (by rw [hv]; exact hn)
    rw [hv] at this
    exact this
  classical
  refine ⟨fun n => if h : n < key.flow_count.val then Classical.choose (one' n h) else .Err (),
    fun r hr => ?_, fun r hr => ?_⟩
  · simp only [dite_eq_left hr]
    have spec := (Classical.choose_spec (one' r.val hr)).1
    have e : (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
        (RootsOf groups key R) r =
        (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI).entry
        (RootsOf groups key R) (u32 r.val) := by rw [u32_of_val]
    exact e.trans spec
  · have hr' : r < key.flow_count.val := by rw [← hCn]; exact hr
    simp only [dite_eq_left hr']
    exact (Classical.choose_spec (one' r hr')).2

/-- **A ring's lowering with its roots' entries.** For a ring collective following the
named plan, `of`, the count and `expand` lower it as `ring_lowers` states, with each root's waits the
shipped entry, which is the specification's `Waits` at the rank's host. -/
theorem ring_lowers_rooted {G T0 : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (q : Group) (hq : Follows P q)
    (hnd : q.hosts.Nodup) (C : CollectiveSpec.Collective) (hk : q.kind = .collective C)
    (key : Key) (layout0 : Layout) (S : U64) (hco : CollOk q C key layout0 S)
    (R : scenario.compile.entries.AfterRanks)
    (hR : scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R)
    (room : ∀ r < C.n, (entryModel P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max)
    (MatricesInst : scenario.compile.stages.Matrices T0) (matrices : T0)
    (hring : (algOf key.algorithm).phases ≠ []) (stamp : Stamp)
    (hstamp : stamp.group_size.val = key.flow_count.val) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + (CollectiveSpec.stages (specOf key S.val [])).length ≤ Usize.max) :
    ∃ ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow,
      (∀ r < C.n, Out ordOf (entryModel P depth q q.hosts[r]!) (ent r) ∧
        EntryWaits P q.after q.hosts[r]! (entryModel P depth q q.hosts[r]!).1
          (entryModel P depth q q.hosts[r]!).2
          (isum (entryModel P depth q q.hosts[r]!).2)) ∧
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

/-! ## A compute group's stages -/

/-- The timer stage `expand_compute` appends for rank `rank` of compute group `ck` at `host`,
after `waits`. -/
def computeFlow (ck : scenario.compile.ComputeKey) (id : U64) (gs : U32) (rank : U32) (host : U64)
    (w : Waits) : Flow :=
  ⟨.ComputeStage id rank, host, host, 0#u8,
    ⟨0#u64, ck.duration_ns, 0#u64, .Bytes 0#u64, .Constant⟩, none,
    some ⟨id, gs, rank, ck.duration_ns, w.1, w.2.1, w.2.2⟩⟩

/-- What `compute_loop` appends from rank `rank` on: each rank's stage after its entry, or the
first entry's refusal. -/
inductive ComputeRuns (ck : scenario.compile.ComputeKey) (id : U64) (gs : U32)
    (ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow) :
    Nat → List Flow → core.result.Result (List Flow) scenario.compile.entries.Overflow → Prop
  | done {r xs} : ck.hosts.val.length ≤ r → ComputeRuns ck id gs ent r xs (.Ok xs)
  | err {r xs} (hr : r < ck.hosts.val.length) : ent r = .Err () → ComputeRuns ck id gs ent r xs (.Err ())
  | step {r xs w res} (hr : r < ck.hosts.val.length) : ent r = .Ok w →
      ComputeRuns ck id gs ent (r + 1)
        (xs ++ [computeFlow ck id gs (u32 r) (ck.hosts.val[r]'hr) w]) res →
      ComputeRuns ck id gs ent r xs res

/-- The flows a Rust result carries, as a list. -/
def cvals : core.result.Result (alloc.vec.Vec Flow) scenario.compile.entries.Overflow →
    core.result.Result (List Flow) scenario.compile.entries.Overflow
  | .Ok v => .Ok v.val
  | .Err e => .Err e

theorem compute_loop_spec {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (ck : scenario.compile.ComputeKey) (id : U64) (gs : U32) (R : scenario.compile.entries.AfterRanks)
    (ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow)
    (hlen : ck.hosts.val.length < 2 ^ 32)
    (hent : ∀ r : U32, r.val < ck.hosts.val.length → ∀ host : U64, host = ck.hosts.val[r.val]! →
      scenario.compile.entries.entry GI groups ck.after R (r, host) = ok (ent r.val)) :
    ∀ (rank : U32) (flows : alloc.vec.Vec Flow), rank.val ≤ ck.hosts.val.length →
      flows.val.length + (ck.hosts.val.length - rank.val) ≤ Usize.max →
      ∃ res, scenario.compile.entries.compute_loop GI flows groups ck.hosts ck.duration_ns id gs
          ck.after R rank = ok res ∧ ComputeRuns ck id gs ent rank.val flows.val (cvals res) := by
  intro rank flows hle room
  rw [scenario.compile.entries.compute_loop.eq_def]
  have castr : (UScalar.cast .Usize rank).val = rank.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; scalar_tac
  simp only [lift, bind_ok]
  by_cases hl : UScalar.cast .Usize rank < alloc.vec.Vec.len ck.hosts
  · simp only [hl, ite_true]
    have hl' : rank.val < ck.hosts.val.length := by simpa [castr] using hl
    obtain ⟨host, hh, hv⟩ := success (alloc.vec.Vec.index_usize_spec ck.hosts (UScalar.cast .Usize rank)
      (by rw [castr]; exact hl'))
    simp only [alloc.vec.Vec.index_slice_index, hh, bind_ok]
    have hostv : host = ck.hosts.val[rank.val]! := by
      rw [hv]; simp [castr, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl']
    rw [hent rank hl' host hostv]
    simp only [bind_ok]
    cases he : ent rank.val with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      refine ⟨.Err (), by simp, ?_⟩
      exact ComputeRuns.err hl' he
    | Ok w =>
      obtain ⟨wl, wi, wb⟩ := w
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair]
      obtain ⟨f1, hf1, f1v⟩ := success (alloc.vec.Vec.push_spec flows
        (computeFlow ck id gs rank host (wl, wi, wb)) (by omega))
      obtain ⟨r1, hr1, r1v⟩ := success (U32.add_spec (x := rank) (y := 1#u32) (by scalar_tac))
      have hf1' := hf1
      simp only [computeFlow] at hf1'
      simp only [scenario.compile.entries.timer, uncurry_apply_pair, hf1', bind_ok, hr1]
      have r1v' : r1.val = rank.val + 1 := by simp at r1v; omega
      obtain ⟨res, hres, hrun⟩ := compute_loop_spec GI groups ck id gs R ent hlen hent r1 f1 (by omega)
        (by rw [f1v]; simp; omega)
      refine ⟨res, hres, ComputeRuns.step hl' he ?_⟩
      have hh' : ck.hosts.val[rank.val]'hl' = host := by
        rw [hostv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl']
      rw [r1v', f1v] at hrun
      rw [hh', u32_of_val]
      exact hrun
  · simp only [hl, ite_false]
    have : ck.hosts.val.length ≤ rank.val := by
      have := hl; simp [castr] at this; omega
    exact ⟨_, rfl, ComputeRuns.done this⟩
termination_by rank => ck.hosts.val.length - rank.val
decreasing_by simp at r1v; omega

/-- **A compute group's timer stages (`expand_compute`).** For a compute group following the
named plan, given by `ck` (its hosts and its `after` list), `compute` appends one timer stage per rank in
rank order, each after the shipped entry at its host, or refuses at the first entry whose inbound
bytes overflow; each rank's entry is the walk model's, which is the specification's `Waits`. -/
theorem compute_spec {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (hinj : Inj ordOf (KeyOk P)) (q : Group) (hq : Follows P q)
    (hnd : q.hosts.Nodup) (hsmall : q.hosts.length ≤ 2 ^ 31)
    (ck : scenario.compile.ComputeKey) (hck : ulist ck.hosts.val = q.hosts)
    (ha : afterNamesOf ck.after = q.after) (id : U64) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + q.hosts.length ≤ Usize.max)
    (room : ∀ r < q.hosts.length,
      (entryModel P depth q q.hosts[r]!).1.length + 2 ^ 31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2 ^ 31 < Usize.max) :
    ∃ ent : Nat → core.result.Result Waits scenario.compile.entries.Overflow,
      (∀ r < q.hosts.length,
        Out ordOf (entryModel P depth q q.hosts[r]!) (ent r) ∧
        EntryWaits P q.after q.hosts[r]! (entryModel P depth q q.hosts[r]!).1
          (entryModel P depth q q.hosts[r]!).2
          (isum (entryModel P depth q q.hosts[r]!).2)) ∧
      ∃ res, scenario.compile.entries.compute GI flows groups ck id = ok res ∧
        ComputeRuns ck id (u32 q.hosts.length) ent 0 flows.val (cvals res) := by
  have hlen : ck.hosts.val.length = q.hosts.length := by rw [← hck]; simp [ulist]
  -- The rank tables `compute` builds answer for `q`.
  obtain ⟨R, hR, hRv⟩ := after_ranks_spec GI groups (fun nm => ∃ q ∈ P, q.name = nm) (hostsOf P)
    hG.tables afterNamesOf hG.names ck.after (by
      rw [ha]; intro nm hm
      obtain ⟨q', hq', -⟩ := hq.known nm hm
      exact ⟨q', (find_mem hq').1, (find_mem hq').2⟩) (alloc.vec.Vec.deref ck.hosts)
  rw [ha] at hRv
  have hqh : ulist (alloc.vec.Vec.deref ck.hosts).val = q.hosts := by simpa using hck
  rw [hqh] at hRv
  have hostAt : ∀ n, n < q.hosts.length → (ck.hosts.val[n]!).val = q.hosts[n]! := by
    intro n hn
    rw [← hck]
    simp [ulist, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hn)]
  have one : ∀ n, n < q.hosts.length → ∃ res,
      scenario.compile.entries.entry GI groups ck.after R (u32 n, ck.hosts.val[n]!) = ok res ∧
      Out ordOf (entryModel P depth q q.hosts[n]!) res ∧
      EntryWaits P q.after q.hosts[n]! (entryModel P depth q q.hosts[n]!).1
        (entryModel P depth q q.hosts[n]!).2
        (isum (entryModel P depth q q.hosts[n]!).2) := by
    intro n hn
    have hv : (u32 n).val = n := u32_val n (by omega)
    have := entry_spec hG hP hinj q hq.once hq.known hnd ck.after ha R hRv (u32 n) (ck.hosts.val[n]!)
      (by rw [hv]; exact hn) (by rw [hv, hostAt n hn])
      (by rw [hostAt n hn]; exact (room n hn).1) (by rw [hostAt n hn]; exact (room n hn).2)
    rw [hostAt n hn] at this
    exact this
  classical
  refine ⟨fun n => if h : n < q.hosts.length then Classical.choose (one n h) else .Err (),
    fun r hr => ?_, ?_⟩
  · simp only [dite_eq_left hr]
    exact (Classical.choose_spec (one r hr)).2
  · unfold scenario.compile.entries.compute
    simp only [lift, bind_ok]
    obtain ⟨gs, hgs, gsv⟩ : ∃ gs, (UScalar.cast .U32 (alloc.vec.Vec.len ck.hosts)) = gs ∧
        gs = u32 q.hosts.length := by
      refine ⟨_, rfl, ?_⟩
      apply UScalar.eq_of_val_eq
      rw [u32_val _ (by omega)]
      have hl : (alloc.vec.Vec.len ck.hosts).val = q.hosts.length := by simp [hlen]
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
      · exact hl
      · scalar_tac
    rw [hgs, hR]
    simp only [bind_ok]
    have hent : ∀ r : U32, r.val < ck.hosts.val.length → ∀ host : U64,
        host = ck.hosts.val[r.val]! → scenario.compile.entries.entry GI groups ck.after R (r, host) =
          ok ((fun n => if h : n < q.hosts.length then Classical.choose (one n h) else .Err ()) r.val) := by
      intro r hr host hh
      have hr' : r.val < q.hosts.length := by rw [← hlen]; exact hr
      simp only [dite_eq_left hr']
      have spec := (Classical.choose_spec (one r.val hr')).1
      have e : scenario.compile.entries.entry GI groups ck.after R (r, host) =
          scenario.compile.entries.entry GI groups ck.after R (u32 r.val, ck.hosts.val[r.val]!) := by
        rw [u32_of_val, hh]
      exact e.trans spec
    obtain ⟨res, hres, hrun⟩ := compute_loop_spec GI groups ck id gs R
      (fun n => if h : n < q.hosts.length then Classical.choose (one n h) else .Err ()) (by omega)
      hent 0#u32 flows
      (by simp) (by simp; omega)
    rw [gsv] at hrun
    exact ⟨res, hres, hrun⟩

/-! ## From the specification's admissible plans -/

/-- **An admissible plan meets the walk's premises.** The specification's `Admissible` (unique
names, every `after` list by the rules, no cycle), which `check_spec` with `rules_iff_follows`
and `acyclic_spec` with `acyclic_names` establish for the shipped checks, gives `PlanOk` with
the admission facts on hosts. -/
theorem planOk_of_admissible {P : Plan} (hA : Admissible P) (hnd : ∀ q ∈ P, q.hosts.Nodup)
    (hs : ∀ q ∈ P, q.hosts.length ≤ 2 ^ 31) : ∃ depth, PlanOk P depth := by
  obtain ⟨depth, hd⟩ := hA.acyclic
  exact ⟨depth, hA.unique, fun g hg => (hA.follows g hg).known, hnd, hs, hd⟩

/-- The shipped entry at every rank of a dependent, with room for the walk's lists. -/
def EntriesFor {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G) (P : Plan)
    (ordOf : String → U64) (depth : String → Nat) (g : Group) : Prop :=
  ∀ (a : Option scenario.compile.AfterGroups), afterNamesOf a = g.after →
    ∀ (R : scenario.compile.entries.AfterRanks), RanksIs GI groups (hostsOf P) g.after g.hosts R →
    ∀ (rank : U32) (host : U64), rank.val < g.hosts.length → g.hosts[rank.val]! = host.val →
    (entryModel P depth g host.val).1.length + 2 ^ 31 < Usize.max →
    (entryModel P depth g host.val).2.length + 2 ^ 31 < Usize.max →
    ∃ res, scenario.compile.entries.entry GI groups a R (rank, host) = ok res ∧
      Out ordOf (entryModel P depth g host.val) res ∧
      EntryWaits P g.after host.val (entryModel P depth g host.val).1
        (entryModel P depth g host.val).2 (isum (entryModel P depth g host.val).2)

/-- **Entries against an admissible named plan.** The same table and depth work for every
dependent that follows the plan, including unnamed collectives and compute groups. -/
theorem entry_admissible {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} (hG : GroupsOk GI groups P ordOf) (hA : Admissible P)
    (hnd : ∀ q ∈ P, q.hosts.Nodup) (hs : ∀ q ∈ P, q.hosts.length ≤ 2 ^ 31) :
    ∃ depth, PlanOk P depth ∧
      ∀ g : Group, Follows P g → g.hosts.Nodup → EntriesFor GI groups P ordOf depth g := by
  obtain ⟨depth, hP⟩ := planOk_of_admissible hA hnd hs
  exact ⟨depth, hP, fun g hg hh => entry_spec hG hP (keyOk_inj hG.ordInj hP.unique) g hg.once hg.known hh⟩

end CollectiveProof
