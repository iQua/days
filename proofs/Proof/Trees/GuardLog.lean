import Proof.Trees.GuardGroup

/-!
# The double trees of an accepted log

`log_trees` is the end of the bridge: in every log that `checkRows` accepts, each tree collective is
a run of the specification's double tree (`Runs`). The premises of `group_sound` follow from the
checks that come before `checkExchanges`: one configuration per group, legal positions and stripes,
and the stage count.
-/

namespace TreeGuard

open LeanGuard.Days.Collective LeanGuard.Days.CollectiveEventLog TreeSpec
open private checkTreeGroup ExchangeExits ExchangeExits.roles ExchangeExits.counts
  from LeanGuard.Days.CollectiveEventLog
open private Tells asks then_ loop from Proof.Trees.GuardGroup
open private RecursiveGuard.require_then from Proof.Recursive.GuardReplay

/-- The collectives that `checkExchanges` rebuilds. -/
def rebuiltHere (r : Row) : Bool :=
  r.algorithm == some .treeAllReduce || r.algorithm == some .broadcast ||
    r.algorithm == some .nvlsAllReduce || r.algorithm.any (·.isExchange)

/-- An accepted log passed `checkTreeGroup` on every tree collective. The members are the
collective's first rows, one for each flow. -/
theorem exchange_group (index : LookupIndex) {silent : Std.HashSet Nat}
    (h : checkExchanges index = .ok silent) {id : Nat} {x : Row} (hx : index.byFlow.get? id = some x)
    (hTree : ∀ id y, index.byFlow.get? id = some y → rebuiltHere y = true → y.collectiveId = x.collectiveId →
      y.algorithm = some .treeAllReduce)
    (tree : x.algorithm = some .treeAllReduce) :
    ∃ sample tail before after, checkTreeGroup index sample (sample :: tail) before = .ok after ∧
      ∀ y, y ∈ sample :: tail ↔ (∃ id, index.byFlow.get? id = some y) ∧ rebuiltHere y = true ∧
        y.collectiveId = x.collectiveId := by
  revert h
  change Tells silent _ _
  unfold checkExchanges
  iterate 3 step_value
  refine then_ fun st hGroups => ?_
  rw [Std.HashMap.forIn_eq_forIn_toList] at hGroups
  have members : ∀ c y, y ∈ st.1.getD c [] ↔
      (∃ id, (id, y) ∈ index.byFlow.toList) ∧ rebuiltHere y = true ∧ y.collectiveId = c := by
    refine loop (fun done (s : Std.HashMap Nat (List Row) × Bool × List Row) => ∀ c y, y ∈ s.1.getD c [] ↔
      (∃ id, (id, y) ∈ done) ∧ rebuiltHere y = true ∧ y.collectiveId = c) _
      (fun done z rest s t eq hs => ?_) (by simp) hGroups
    obtain ⟨id, row⟩ := z
    obtain ⟨groups, broadcast, timers⟩ := s
    dsimp only at hs
    change Tells t _ _
    dsimp -zeta only
    have grow : ∀ {bs : Bool} {ts : List Row}, Tells t (∃ s', t = ForInStep.yield s' ∧ ∀ c y,
        y ∈ s'.1.getD c [] ↔ (∃ i, (i, y) ∈ done ++ [(id, row)]) ∧ rebuiltHere y = true ∧ y.collectiveId = c)
        (if rebuiltHere row = true then
          pure (.yield (groups.insert row.collectiveId (row :: groups.getD row.collectiveId []), bs, ts))
        else pure (.yield (groups, bs, ts)) :
          Except String (ForInStep (Std.HashMap Nat (List Row) × Bool × List Row))) := by
      intro bs ts eq
      have split : ∀ y, (∃ i, (i, y) ∈ done ++ [(id, row)]) ↔ (∃ i, (i, y) ∈ done) ∨ y = row := by
        intro y
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨i, h | ⟨_, h⟩⟩
          · exact Or.inl ⟨i, h⟩
          · exact Or.inr h
        · rintro (⟨i, h⟩ | h)
          · exact ⟨i, Or.inl h⟩
          · exact ⟨id, Or.inr ⟨rfl, h⟩⟩
      by_cases b : rebuiltHere row = true
      · rw [ite_eq_left b] at eq
        cases eq
        refine ⟨_, rfl, fun c y => ?_⟩
        dsimp only
        rw [Std.HashMap.getD_insert, split]
        by_cases e : row.collectiveId = c
        · subst e
          rw [ite_eq_left (by simp), List.mem_cons, hs]
          constructor
          · rintro (rfl | ⟨h1, h2, h3⟩)
            · exact ⟨Or.inr rfl, b, rfl⟩
            · exact ⟨Or.inl h1, h2, h3⟩
          · rintro ⟨h1 | rfl, h2, h3⟩
            · exact Or.inr ⟨h1, h2, h3⟩
            · exact Or.inl rfl
        · rw [ite_eq_right (by simpa using e), hs]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inl h1, h2, h3⟩
          · rintro ⟨h1 | rfl, h2, h3⟩
            · exact ⟨h1, h2, h3⟩
            · exact absurd h3 e
      · rw [ite_eq_right b] at eq
        cases eq
        refine ⟨_, rfl, fun c y => ?_⟩
        dsimp only
        rw [split, hs]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inl h1, h2, h3⟩
        · rintro ⟨h1 | rfl, h2, h3⟩
          · exact ⟨h1, h2, h3⟩
          · exact absurd h2 b
    repeat step_value
    split <;> dsimp only <;> split <;> exact grow
  obtain ⟨groups, broadcast, timers⟩ := st
  dsimp only at members
  have listed : ∀ y, (∃ id, (id, y) ∈ index.byFlow.toList) ↔ ∃ id, index.byFlow.get? id = some y := by
    intro y
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.mem_toList_iff_getElem?_eq_some]
  simp only [listed] at members
  have mem : x ∈ groups.getD x.collectiveId [] := (members _ _).mpr
    ⟨⟨id, hx⟩, by simp [rebuiltHere, tree], rfl⟩
  obtain ⟨rows, hRows⟩ : ∃ rows, groups[x.collectiveId]? = some rows := by
    cases hg : groups[x.collectiveId]? with
    | some rows => exact ⟨rows, rfl⟩
    | none =>
      rw [Std.HashMap.getD_eq_getD_getElem?, hg] at mem
      cases mem
  have hRows' : groups.getD x.collectiveId [] = rows := by
    rw [Std.HashMap.getD_eq_getD_getElem?, hRows]; rfl
  dsimp -zeta only
  repeat step_value
  refine GuardStep.no (fun e => ?_) ?_
  · have : groups.isEmpty = true := ((Bool.and_eq_true _ _).mp e).1
    rw [Std.HashMap.isEmpty_iff_forall_not_mem] at this
    exact this x.collectiveId (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hRows]; rfl))
  step_value
  step_let go hGo
  have main : ∀ hosts, Tells silent (∃ sample tail before after,
      checkTreeGroup index sample (sample :: tail) before = .ok after ∧
      ∀ y, y ∈ sample :: tail ↔ (∃ id, index.byFlow.get? id = some y) ∧ rebuiltHere y = true ∧
        y.collectiveId = x.collectiveId) (go () hosts) := by
    intro hosts
    rw [hGo]
    dsimp -zeta only
    repeat step_value
    refine then_ fun st hChecks => fun _ => ?_
    rw [Std.HashMap.forIn_eq_forIn_toList] at hChecks
    have each : ∀ g ∈ groups.toList, ∀ sample tail, g.2 = sample :: tail →
        sample.algorithm = some .treeAllReduce →
        ∃ before after, checkTreeGroup index sample (sample :: tail) before = .ok after := by
      refine loop (fun done _ => ∀ g ∈ done, ∀ sample tail, g.2 = sample :: tail →
        sample.algorithm = some .treeAllReduce →
        ∃ before after, checkTreeGroup index sample (sample :: tail) before = .ok after) _
        (fun done g rest s t eq hs => ?_) (by simp) hChecks
      obtain ⟨cid, rs⟩ := g
      obtain ⟨exits, has⟩ := s
      change Tells t _ _
      dsimp -zeta only
      repeat step_value
      have snoc : ∀ s', (∀ sample tail, rs = sample :: tail → sample.algorithm = some .treeAllReduce →
          ∃ before after, checkTreeGroup index sample (sample :: tail) before = .ok after) →
          t = ForInStep.yield s' → ∃ s', t = ForInStep.yield s' ∧ ∀ g ∈ done ++ [(cid, rs)],
          ∀ sample tail, g.2 = sample :: tail → sample.algorithm = some .treeAllReduce →
          ∃ before after, checkTreeGroup index sample (sample :: tail) before = .ok after := by
        intro s' h1 h2
        refine ⟨s', h2, fun g hg => ?_⟩
        rcases List.mem_append.mp hg with hg | hg
        · exact hs g hg
        · cases List.mem_singleton.mp hg; exact h1
      cases rs with
      | nil => exact fun eq => snoc _ (fun _ _ e => by cases e) (by cases eq; rfl)
      | cons sample tail =>
        dsimp -zeta only
        by_cases ht : (sample.algorithm == some .treeAllReduce) = true
        · refine GuardStep.yes ht ?_
          refine then_ fun after hOk => fun eq => ?_
          refine snoc _ (fun a b e _ => ?_) (by cases eq; rfl)
          cases e
          exact ⟨_, _, hOk⟩
        · refine GuardStep.no ht ?_
          have none_ : ∀ a b, sample :: tail = a :: b → a.algorithm = some .treeAllReduce →
              ∃ before after, checkTreeGroup index a (a :: b) before = .ok after := by
            intro a b e h
            cases e
            exact absurd (by simp [h]) ht
          split
          · step_value
            exact then_ fun _ _ => fun eq => (by cases eq; exact snoc _ none_ rfl)
          · split
            · step_value
              exact then_ fun _ _ => fun eq => (by cases eq; exact snoc _ none_ rfl)
            · step_value
              exact then_ fun _ _ => fun eq => (by cases eq; exact snoc _ none_ rfl)
    cases rows with
    | nil => rw [hRows'] at mem; cases mem
    | cons sample tail =>
      have hSample := (members x.collectiveId sample).mp (by rw [hRows']; exact List.mem_cons_self)
      obtain ⟨⟨i, hi⟩, hr, hc⟩ := hSample
      obtain ⟨before, after, ok⟩ := each (x.collectiveId, sample :: tail)
        (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hRows) sample tail rfl (hTree i sample hi hr hc)
      exact ⟨sample, tail, before, after, ok, fun y => by rw [← hRows', members]⟩
  clear hGo
  split
  · exact then_ fun _ _ => main _
  · exact main _

/-! ## The first row of each flow -/

/-- The index keeps the first row of each flow. -/
private def Firsts (rs : List Row) (m : Std.HashMap Nat Row) : Prop :=
  (∀ id x, m.get? id = some x → x ∈ rs ∧ x.flowId = id) ∧ ∀ r ∈ rs, ∃ x, m.get? r.flowId = some x

private theorem firsts_snoc {rs : List Row} {m : Std.HashMap Nat Row} (h : Firsts rs m) (r : Row) :
    Firsts (rs ++ [r]) (insertFirst m r.flowId r) := by
  unfold insertFirst
  by_cases c : m.contains r.flowId = true
  · rw [ite_eq_left c]
    refine ⟨fun id x hx => ⟨List.mem_append_left _ (h.1 id x hx).1, (h.1 id x hx).2⟩, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h.2 x hx
    · rw [List.mem_singleton.mp hx]
      exact Option.isSome_iff_exists.mp (by
        rw [Std.HashMap.get?_eq_getElem?, ← Std.HashMap.contains_eq_isSome_getElem?]; exact c)
  · rw [ite_eq_right c]
    refine ⟨fun id x hx => ?_, fun x hx => ?_⟩
    · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hx
      by_cases e : r.flowId = id
      · rw [ite_eq_left (by simpa using e)] at hx
        cases hx
        exact ⟨by simp, e⟩
      · rw [ite_eq_right (by simpa using e)] at hx
        have := h.1 id x (by rw [Std.HashMap.get?_eq_getElem?]; exact hx)
        exact ⟨List.mem_append_left _ this.1, this.2⟩
    · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      by_cases e : r.flowId = x.flowId
      · exact ⟨r, by rw [ite_eq_left (by simpa using e)]⟩
      · rw [ite_eq_right (by simpa using e)]
        rcases List.mem_append.mp hx with hx | hx
        · exact h.2 x hx
        · rw [List.mem_singleton.mp hx] at e; exact absurd rfl e

/-- A loop body that continues with an index whose flow map is `m`. -/
private def Keeps (m : Std.HashMap Nat Row)
    (b : Id (ForInStep (LookupIndex × Std.HashMap (Nat × Nat) Nat))) : Prop :=
  ∃ s, b = ForInStep.yield s ∧ s.1.byFlow = m

theorem first_rows (rs : List Row) : Firsts rs (lookupIndex rs).byFlow := by
  suffices ∀ (rest done : List Row) (s : LookupIndex × Std.HashMap (Nat × Nat) Nat) (step), Firsts done s.1.byFlow →
      (∀ r s, Keeps (insertFirst s.1.byFlow r.flowId r) (step r s)) →
      Firsts (done ++ rest) (forIn (m := Id) rest s step).1.byFlow by
    refine this rs [] _ _ ⟨by simp [Std.HashMap.get?_eq_getElem?], by simp⟩ fun r s => ?_
    obtain ⟨index, arrived⟩ := s
    dsimp -zeta only
    iterate 3 step_value
    step_let index' hIndex
    have start : index'.byFlow = insertFirst index.byFlow r.flowId r := by rw [hIndex]
    clear hIndex
    step_let j1 h1
    have c1 : ∀ i : LookupIndex, i.byFlow = insertFirst index.byFlow r.flowId r →
        Keeps (insertFirst index.byFlow r.flowId r) (j1 () i) := by
      intro i hi
      rw [h1]
      dsimp -zeta only
      step_let j2 h2
      have c2 : ∀ i : LookupIndex, i.byFlow = insertFirst index.byFlow r.flowId r →
          Keeps (insertFirst index.byFlow r.flowId r) (j2 () i) := by
        intro i hi
        rw [h2]
        dsimp -zeta only
        step_let j3 h3
        have c3 : ∀ i : LookupIndex, i.byFlow = insertFirst index.byFlow r.flowId r →
            Keeps (insertFirst index.byFlow r.flowId r) (j3 () i) := by
          intro i hi
          rw [h3]
          dsimp -zeta only
          step_let j4 h4
          have c4 : ∀ i : LookupIndex, i.byFlow = insertFirst index.byFlow r.flowId r →
              Keeps (insertFirst index.byFlow r.flowId r) (j4 () i) := by
            intro i hi
            rw [h4]
            dsimp -zeta only
            split
            · iterate 4 step_value
              split
              · exact ⟨_, rfl, hi⟩
              · exact ⟨_, rfl, hi⟩
            · exact ⟨_, rfl, hi⟩
          clear h4
          split
          · step_value
            split
            · step_value; exact c4 _ hi
            · exact c4 _ hi
          · exact c4 _ hi
        clear h3
        split
        · split
          · step_value; exact c3 _ hi
          · exact c3 _ hi
        · exact c3 _ hi
      clear h2
      split
      · step_value
        split
        · step_value; exact c2 _ hi
        · exact c2 _ hi
      · exact c2 _ hi
    split
    · step_value; exact c1 _ start
    · exact c1 _ start
  intro rest
  induction rest with
  | nil => intro done s step h _; rw [List.append_nil]; exact h
  | cons r rest ih =>
    intro done s step h hs
    obtain ⟨s', eq, hm⟩ := hs r s
    rw [List.forIn_cons, eq, show done ++ r :: rest = (done ++ [r]) ++ rest by simp]
    exact ih (done ++ [r]) s' step (by rw [hm]; exact firsts_snoc h r) hs

/-! ## One configuration per group -/

def config (r : Row) : Option Algorithm × Nat × Nat × Nat :=
  (r.algorithm, r.groupSize, r.declaredTotalBytes, r.groupStages)

/-- What the pass has stored about the rows `rs`. -/
private def Stored (rs : List Row) (s : ContinuityState) : Prop :=
  (∀ x ∈ rs, ∃ l, s.lastOfGroup.get? (groupId x) = some l ∧ config l = config x) ∧
  ∀ x ∈ rs, ∃ pos, s.flowStage.get? x.flowId = some (stageId x, pos)

/-- A group has one configuration, and a flow one stage. -/
theorem continuous {rs : List Row} (h : checkContinuity rs = .ok ()) :
    (∀ x ∈ rs, ∀ y ∈ rs, groupId x = groupId y → config x = config y) ∧
    ∀ x ∈ rs, ∀ y ∈ rs, x.flowId = y.flowId → stageId x = stageId y := by
  revert h
  change Tells () _ _
  unfold checkContinuity
  iterate 2 step_value
  refine then_ fun st hLoop => fun _ => ?_
  have last := loop (fun done (s : ContinuityState × Nat) => Stored done s.1) rs
    (fun done r rest s t eq hs => ?_) ⟨by simp, by simp⟩ hLoop
  · constructor
    · intro x hx y hy eq
      obtain ⟨l, h1, h2⟩ := last.1 x hx
      obtain ⟨l', h1', h2'⟩ := last.1 y hy
      rw [eq, h1'] at h1
      cases h1
      exact h2.symm.trans h2'
    · intro x hx y hy eq
      obtain ⟨l, h1⟩ := last.2 x hx
      obtain ⟨l', h1'⟩ := last.2 y hy
      rw [eq, h1'] at h1
      exact (congrArg Prod.fst (Option.some.inj h1)).symm
  · obtain ⟨state, position⟩ := s
    change Tells t _ _
    dsimp -zeta only
    iterate 4 step_value
    step_let j1 h1
    have c1 : (∀ l, state.lastOfGroup.get? (groupId r) = some l → config l = config r) →
        Tells t (∃ s', t = ForInStep.yield s' ∧ Stored (done ++ [r]) s'.1) (j1 ()) := by
      intro same
      rw [h1]
      dsimp -zeta only
      step_value
      step_let j2 h2
      have c2 : Tells t (∃ s', t = ForInStep.yield s' ∧ Stored (done ++ [r]) s'.1) (j2 ()) := by
        rw [h2]
        dsimp -zeta only
        step_let j3 h3
        have c3 : state.flowBreak r = none → Tells t (∃ s', t = ForInStep.yield s' ∧ Stored (done ++ [r]) s'.1) (j3 ()) := by
          intro whole
          rw [h3]
          dsimp -zeta only
          step_let j4 h4
          have c4 : Tells t (∃ s', t = ForInStep.yield s' ∧ Stored (done ++ [r]) s'.1) (j4 ()) := by
            rw [h4]
            dsimp -zeta only
            refine asks fun _ => fun eq => ?_
            cases eq
            refine ⟨_, rfl, fun x hx => ?_, fun x hx => ?_⟩
            rotate_left
            · dsimp only
              rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
              by_cases e : r.flowId = x.flowId
              · refine ⟨position, ?_⟩
                rw [ite_eq_left (by simpa using e)]
                rcases List.mem_append.mp hx with hx | hx
                · obtain ⟨pos, hp⟩ := hs.2 x hx
                  unfold ContinuityState.flowBreak at whole
                  rw [e, hp] at whole
                  dsimp only at whole
                  split at whole
                  · rename_i eq; rw [eq]
                  · cases whole
                · rw [List.mem_singleton.mp hx]
              · rw [ite_eq_right (by simpa using e)]
                rcases List.mem_append.mp hx with hx | hx
                · exact hs.2 x hx
                · exact absurd (by rw [List.mem_singleton.mp hx]) e
            dsimp only
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
            by_cases e : groupId r = groupId x
            · refine ⟨r, by rw [ite_eq_left (by simpa using e)], ?_⟩
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨l, hl, hc⟩ := hs.1 x hx
                exact (same l (by rw [e]; exact hl)).symm.trans hc
              · rw [List.mem_singleton.mp hx]
            · rw [ite_eq_right (by simpa using e)]
              rcases List.mem_append.mp hx with hx | hx
              · exact hs.1 x hx
              · exact absurd (by rw [List.mem_singleton.mp hx]) e
          clear h4
          split
          · exact then_ fun _ _ => c4
          · exact asks fun _ => asks fun _ => c4
        clear h3
        split
        · split
          · exact asks fun no => by cases no
          · exact asks fun no => by cases no
        · exact asks fun no => by cases no
        · exact asks fun no => by cases no
        · rename_i whole; exact c3 whole
      clear h2
      split
      · split
        · exact asks fun _ => c2
        · exact c2
      · exact c2
    clear h1
    cases hl : state.lastOfGroup.get? (groupId r) with
    | none => exact c1 fun l e => by rw [hl] at e; cases e
    | some prior =>
      refine asks fun ok => c1 fun l e => ?_
      rw [hl] at e
      cases e
      simp only [sameGroupConfig, Bool.and_eq_true, decide_eq_true_eq] at ok
      unfold config
      grind

/-- The image's stage count of a tree is that of whole stripes. -/
theorem tree_count {rs : List Row} (h : checkCoverage rs = .ok ()) {r : Row} (hr : r ∈ rs)
    (kind : r.stageKind.isTransport = true) (tree : r.algorithm = some .treeAllReduce)
    (chunk : r.chunkPolicy = some .equalRemainderLast) :
    ∃ c, r.groupStages = 2 * (r.groupSize - 1) * c := by
  revert h
  change Tells () _ _
  unfold checkCoverage
  step_value
  refine then_ fun st hLoop => fun _ => ?_
  refine loop (fun done _ => ∀ x ∈ done, x.stageKind.isTransport = true → x.algorithm = some .treeAllReduce →
    x.chunkPolicy = some .equalRemainderLast → ∃ c, x.groupStages = 2 * (x.groupSize - 1) * c) rs
    (fun done x rest s t eq hs => ?_) (by simp) hLoop r hr kind tree chunk
  change Tells t _ _
  dsimp -zeta only
  iterate 3 step_value
  step_let body hBody
  have c1 : ∀ pairs, Tells t (∃ s', t = ForInStep.yield s' ∧ ∀ y ∈ done ++ [x], y.stageKind.isTransport = true →
      y.algorithm = some .treeAllReduce → y.chunkPolicy = some .equalRemainderLast →
      ∃ c, y.groupStages = 2 * (y.groupSize - 1) * c) (body () pairs) := by
    intro pairs
    rw [hBody]
    dsimp -zeta only
    iterate 2 step_value
    refine asks fun hImage => ?_
    have fact : ∀ y ∈ done ++ [x], y.stageKind.isTransport = true →
        y.algorithm = some .treeAllReduce → y.chunkPolicy = some .equalRemainderLast →
        ∃ c, y.groupStages = 2 * (y.groupSize - 1) * c := by
      intro y hy h1 h2 h3
      rcases List.mem_append.mp hy with hy | hy
      · exact hs y hy h1 h2 h3
      · cases List.mem_singleton.mp hy
        refine ⟨((coverageIndex rs).groups.getD (groupId x) {}).channels, ?_⟩
        have := of_decide_eq_true hImage
        rw [this, h2]
        cases kind : x.stageKind <;> rw [kind] at h1 <;>
          simp [StageKind.isTransport, h3, expectedActivationCountOf] at h1 ⊢
    clear hImage hs
    repeat' first
      | exact fun eq => (by cases eq; exact ⟨_, rfl, fact⟩)
      | refine asks fun _ => ?_
      | refine then_ fun _ _ => ?_
      | step_value
      | split
  clear hBody
  split
  · exact then_ fun _ _ => by
      repeat' first
        | exact c1 _
        | refine asks fun _ => ?_
        | step_value
        | split
  · exact c1 _

/-! ## The bridge -/

private theorem transport {r : Row} (ok : checkRow r = .ok ()) (h : r.algorithm.isSome) :
    r.stageKind.isTransport = true ∧ ∃ ph, r.collectivePhase = some ph := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  rw [checkRow, RecursiveGuard.require_then, RecursiveGuard.require_then] at ok
  have ok := ok.2.2
  revert ok
  change Tells () _ _
  step_let go hGo
  have last : Tells () (r.stageKind.isTransport = true ∧ ∃ ph, r.collectivePhase = some ph) (go ()) := by
    rw [hGo]
    dsimp -zeta only
    rw [ha]
    cases hp : r.collectivePhase with
    | some ph =>
      cases r.stageKind with
      | compute =>
        refine asks fun no => ?_
        simp [ha] at no
      | _ => exact fun _ => ⟨rfl, _, rfl⟩
    | none =>
      cases r.stageKind with
      | compute =>
        refine asks fun no => ?_
        simp [ha] at no
      | _ => intro no; cases no
  clear hGo
  split
  · exact asks fun _ => last
  · exact asks fun _ => last

/-- In an accepted log, the collective of every tree row `x` is a run of the specification's double
tree. The members are the first rows of its flows, and one of them is `x`'s stage. -/
theorem log_trees {rows rs : List Row} (h : checkRows rows = .ok ()) (hc : canonicalize rows = .ok rs)
    {x : Row} (xIn : x ∈ rs) (tree : x.algorithm = some .treeAllReduce) :
    ∃ sample members p base host transport enter,
      Runs (lookupIndex rs) sample members p base host transport enter ∧ config sample = config x ∧
      (∀ y, y ∈ members ↔ (∃ id, (lookupIndex rs).byFlow.get? id = some y) ∧ sameGroup x y = true) ∧
      ∃ y ∈ members, y.flowId = x.flowId ∧ stageId y = stageId x := by
  obtain ⟨_, rs', hc', _, cont, each, cover, _, exch, _⟩ := (replay_iff rows).mp h
  cases hc.symm.trans hc'
  have rowOk : ∀ r ∈ rs, checkRow r = .ok () := fun r hr => (replayRow_iff r).mpr (each r hr)
  have firsts := first_rows rs
  obtain ⟨same, stage⟩ := continuous cont
  -- A row of a collective is not a compute stage, so its collective ID names its group.
  have group : ∀ y ∈ rs, y.algorithm.isSome → groupId y = (false, y.collectiveId) := by
    intro y hy hs
    have := (transport (rowOk y hy) hs).1
    unfold groupId Row.isCompute
    cases k : y.stageKind <;> rw [k] at this <;> simp [StageKind.isTransport] at this ⊢
  have trees : ∀ y ∈ rs, y.algorithm.isSome → y.collectiveId = x.collectiveId → config y = config x := by
    intro y hy hs eq
    exact same y hy x xIn (by rw [group y hy hs, group x xIn (by rw [tree]; rfl), eq])
  have isTree : ∀ y, config y = config x → y.algorithm = some .treeAllReduce := by
    intro y e; exact (congrArg (·.1) e).trans tree
  -- The first row of `x`'s flow is at the same stage.
  obtain ⟨z, hz⟩ := firsts.2 x xIn
  obtain ⟨zIn, zFlow⟩ := firsts.1 _ z hz
  have zStage : stageId z = stageId x := stage z zIn x xIn zFlow
  have zGroup : groupId z = groupId x := Prod.ext (congrArg (·.1) zStage) (congrArg (·.2.1) zStage)
  have zTree := isTree z (same z zIn x xIn zGroup)
  have zId : z.collectiveId = x.collectiveId := congrArg (·.2) zGroup
  obtain ⟨sample, tail, before, after, ok, members⟩ := exchange_group (lookupIndex rs) exch hz
    (fun i y hy hr eq => isTree y (trees y (firsts.1 i y hy).1 (by
      unfold rebuiltHere at hr
      cases ha : y.algorithm with
      | none => simp [ha] at hr
      | some _ => rfl) (eq.trans zId))) zTree
  rw [zId] at members
  have facts : ∀ y ∈ sample :: tail, y ∈ rs ∧ config y = config x := by
    intro y hy
    obtain ⟨⟨i, hi⟩, hr, eq⟩ := (members y).mp hy
    have hy := (firsts.1 i y hi).1
    refine ⟨hy, trees y hy ?_ eq⟩
    unfold rebuiltHere at hr
    cases ha : y.algorithm with
    | none => simp [ha] at hr
    | some _ => rfl
  have carries : ∀ y ∈ sample :: tail, ∃ ph, Carries y ph := by
    intro y hy
    obtain ⟨hy, eq⟩ := facts y hy
    have ha := isTree y eq
    obtain ⟨ht, ph, hp⟩ := transport (rowOk y hy) (by rw [ha]; rfl)
    exact ⟨ph, ht, ha, hp⟩
  have sampleIn := facts sample List.mem_cons_self
  obtain ⟨ph, carry⟩ := carries sample List.mem_cons_self
  obtain ⟨_, _, stripe, _, fields⟩ := (each sample sampleIn.1).1 ph carry
  obtain ⟨c, hCount⟩ := tree_count cover sampleIn.1 carry.1 carry.2.1 (progress fields).2.2.2
  have hn : 2 ≤ sample.groupSize := by
    have : Tree.fits sample.groupSize _ _ = true := stripe.1
    simp only [Tree.fits, Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  have hStages : sample.groupStages =
      2 * (sample.groupSize - 1) * (sample.groupStages / (2 * (sample.groupSize - 1))) := by
    rw [hCount, Nat.mul_div_cancel_left _ (by omega)]
  have near : ∀ y, sameGroup x y = true ↔ groupId x = groupId y := by
    intro y; simp [sameGroup, groupId]
  have xg := group x xIn (by rw [tree]; rfl)
  have all : ∀ y, y ∈ sample :: tail ↔
      (∃ id, (lookupIndex rs).byFlow.get? id = some y) ∧ sameGroup x y = true := by
    intro y
    rw [members, near, xg]
    refine and_congr_right fun ⟨i, hi⟩ => ?_
    have hy := (firsts.1 i y hi).1
    constructor
    · rintro ⟨hr, eq⟩
      rw [group y hy (by
        unfold rebuiltHere at hr
        cases ha : y.algorithm with
        | none => simp [ha] at hr
        | some _ => rfl), eq]
    · intro e
      have ha := isTree y (same y hy x xIn (by rw [xg, e]))
      exact ⟨by simp [rebuiltHere, ha], (congrArg (·.2) e).symm⟩
  obtain ⟨p, base, host, tr, enter, runs, _⟩ := group_sound (lookupIndex rs) sample (sample :: tail)
    before after hStages stripe.1 (fun y hy => by
      obtain ⟨ph, cy⟩ := carries y hy
      have := ((each y (facts y hy).1).1 ph cy).2.1.1
      have eq : y.groupSize = sample.groupSize := congrArg (·.2.1) ((facts y hy).2.trans sampleIn.2.symm)
      rw [← eq]; exact this) (fun i y hi g => by
      refine ⟨(all y).mpr ⟨⟨i, hi⟩, (near y).mpr ?_⟩, (firsts.1 i y hi).2⟩
      have hs := (near sample).mp ((all sample).mp List.mem_cons_self).2
      rw [hs]
      simpa [sameGroup, groupId] using g) ok
  exact ⟨sample, sample :: tail, p, base, host, tr, enter, runs, sampleIn.2, all,
    z, (all z).mpr ⟨⟨_, hz⟩, (near z).mpr zGroup.symm⟩, zFlow, zStage⟩

end TreeGuard
