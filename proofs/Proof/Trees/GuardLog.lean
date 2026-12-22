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
open private checkTreeGroup ExchangeExits ExchangeExits.mk ExchangeExits.roles ExchangeExits.counts
  from LeanGuard.Days.CollectiveEventLog
open private Tells asks then_ loop flow_at flow_lt from Proof.Trees.GuardGroup
open private RecursiveGuard.require_then RecursiveGuard.next from Proof.Recursive.GuardReplay

/-- The collectives that `checkExchanges` rebuilds. -/
def rebuiltHere (r : Row) : Bool :=
  r.algorithm == some .treeAllReduce || r.algorithm == some .broadcast ||
    r.algorithm == some .nvlsAllReduce || r.algorithm.any (·.isExchange)

private def noExits : ExchangeExits := ExchangeExits.mk ∅ ∅ ∅

/-- A row's predecessors `f` that belong to collective `g`, by the recorded exit roles. -/
private def owner (exits : ExchangeExits) (f : Nat) : Option Nat :=
  ((ExchangeExits.roles exits).get? f).map (·.1)

/-- The row does not belong to collective `g`. A private timer names its parent collective. -/
def foreign (y : Row) (g : Nat) : Prop :=
  if y.isCompute then Nvls.timerGroup y.collectiveId ≠ some g else y.collectiveId ≠ g

/-- The predecessors of a row, with `true` for the inbound ones. -/
private def preds (y : Row) : List (Bool × Nat) :=
  y.localPredecessors.map (false, ·) ++ y.inboundPredecessors.map (true, ·)

/-- The final pass over a row. Each predecessor in another collective has the row's host in the
right role, and the row waits for none of a collective's exits at its host or for all of them. -/
private structure Exited (exits : ExchangeExits) (y : Row) : Prop where
  role : ∀ q ∈ preds y, ∀ g src dst, (ExchangeExits.roles exits).get? q.2 = some (g, src, dst) →
    foreign y g → (if q.1 then dst else src) = some y.nodeId
  count : ∀ g, foreign y g → (preds y).countP (fun q => owner exits q.2 == some g) = 0 ∨
    (preds y).countP (fun q => owner exits q.2 == some g) =
      (ExchangeExits.counts exits).getD (g, y.nodeId) 0

/-- The predecessors `done` have been counted. -/
private structure Counted (exits : ExchangeExits) (y : Row) (done : List (Bool × Nat))
    (m : Std.HashMap Nat Nat) : Prop where
  role : ∀ q ∈ done, ∀ g src dst, (ExchangeExits.roles exits).get? q.2 = some (g, src, dst) →
    foreign y g → (if q.1 then dst else src) = some y.nodeId
  count : ∀ g, foreign y g → m.getD g 0 = done.countP (fun q => owner exits q.2 == some g) ∧
    (done.countP (fun q => owner exits q.2 == some g) ≠ 0 → g ∈ m)

private theorem Counted.skip {exits : ExchangeExits} {y : Row} {done : List (Bool × Nat)}
    {m : Std.HashMap Nat Nat} (h : Counted exits y done m) (q : Bool × Nat)
    (no : ∀ g src dst, (ExchangeExits.roles exits).get? q.2 = some (g, src, dst) → ¬ foreign y g) :
    Counted exits y (done ++ [q]) m := by
  refine ⟨fun x hx g src dst hr hf => ?_, fun g hf => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.role x hx g src dst hr hf
    · rw [List.mem_singleton.mp hx] at hr; exact absurd hf (no g src dst hr)
  · have : (owner exits q.2 == some g) = false := by
      unfold owner
      cases hr : (ExchangeExits.roles exits).get? q.2 with
      | none => rfl
      | some v =>
        obtain ⟨g', src, dst⟩ := v
        have ne : g' ≠ g := fun e => no g' src dst hr (e ▸ hf)
        simpa using ne
    rw [List.countP_append, List.countP_singleton, this]
    exact h.count g hf

private theorem Counted.add {exits : ExchangeExits} {y : Row} {done : List (Bool × Nat)}
    {m : Std.HashMap Nat Nat} (h : Counted exits y done m) (q : Bool × Nat) {g : Nat} {src dst : Option Nat}
    (hr : (ExchangeExits.roles exits).get? q.2 = some (g, src, dst))
    (ok : (if q.1 then dst else src) = some y.nodeId) :
    Counted exits y (done ++ [q]) (m.insert g (m.getD g 0 + 1)) := by
  refine ⟨fun x hx g' src' dst' hr' hf => ?_, fun g' hf => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.role x hx g' src' dst' hr' hf
    · rw [List.mem_singleton.mp hx] at hr' ⊢
      rw [hr] at hr'; cases hr'; exact ok
  · have own : owner exits q.2 = some g := by unfold owner; rw [hr]; rfl
    rw [List.countP_append, List.countP_singleton, own, Std.HashMap.getD_insert, Std.HashMap.mem_insert]
    obtain ⟨h1, h2⟩ := h.count g' hf
    by_cases e : g = g'
    · subst e; simp [h1]
    · simp only [beq_iff_eq, e, Option.some.injEq, ite_false, Nat.add_zero, false_or]
      exact ⟨h1, h2⟩

/-- The state after a group's check. A group of another algorithm leaves no information here. -/
private def Step (index : LookupIndex) (g : Nat × List Row) (before after : ExchangeExits) : Prop :=
  (g.2 = [] → after = before) ∧ ∀ sample tail, g.2 = sample :: tail →
    sample.algorithm = some .treeAllReduce → checkTreeGroup index sample (sample :: tail) before = .ok after

private def Chain (index : LookupIndex) : List (Nat × List Row) → ExchangeExits → ExchangeExits → Prop
  | [], a, b => a = b
  | g :: gs, a, c => ∃ b, Step index g a b ∧ Chain index gs b c

private theorem Chain.snoc {index : LookupIndex} {gs : List (Nat × List Row)} {g : Nat × List Row}
    {a b c : ExchangeExits} (h : Chain index gs a b) (s : Step index g b c) :
    Chain index (gs ++ [g]) a c := by
  induction gs generalizing a with
  | nil => cases h; exact ⟨c, s, rfl⟩
  | cons x gs ih => obtain ⟨d, h1, h2⟩ := h; exact ⟨d, h1, ih h2⟩

/-- The collectives that `checkExchanges` groups. -/
private def Grouped (index : LookupIndex) (groups : Std.HashMap Nat (List Row)) : Prop :=
  ∀ c y, y ∈ groups.getD c [] ↔
    (∃ id, index.byFlow.get? id = some y) ∧ rebuiltHere y = true ∧ y.collectiveId = c

/-- What an accepted log passed: every group in turn, then every row's exit waits. -/
private theorem exchanged (index : LookupIndex) {silent : Std.HashSet Nat}
    (h : checkExchanges index = .ok silent) : ∃ groups exits, Grouped index groups ∧
      Chain index groups.toList noExits exits ∧ ∀ id y, index.byFlow.get? id = some y → Exited exits y := by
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
  dsimp -zeta only
  repeat step_value
  by_cases empty : (groups.isEmpty && timers.isEmpty) = true
  · refine GuardStep.yes empty fun _ => ⟨groups, noExits, members, ?_, fun id y _ => ?_⟩
    · have := ((Bool.and_eq_true _ _).mp empty).1
      rw [show groups.toList = [] by
        rw [← List.isEmpty_iff, Std.HashMap.isEmpty_toList]; exact this]
      rfl
    · have none_ : ∀ f, (ExchangeExits.roles noExits).get? f = none := fun f => by
        rw [Std.HashMap.get?_eq_getElem?]; exact Std.HashMap.getElem?_empty
      refine ⟨fun q _ g src dst h => (by rw [none_] at h; cases h), fun g _ => Or.inl ?_⟩
      rw [List.countP_eq_zero]
      intro q _
      unfold owner
      rw [none_]
      simp
  refine GuardStep.no empty ?_
  step_value
  step_let go hGo
  have main : ∀ hosts, Tells silent (∃ groups exits, Grouped index groups ∧
      Chain index groups.toList noExits exits ∧ ∀ id y, index.byFlow.get? id = some y → Exited exits y)
      (go () hosts) := by
    intro hosts
    rw [hGo]
    dsimp -zeta only
    repeat step_value
    refine then_ fun st hChecks => ?_
    rw [Std.HashMap.forIn_eq_forIn_toList] at hChecks
    have chain : Chain index groups.toList noExits st.1 := by
      refine loop (fun done (s : ExchangeExits × Bool) => Chain index done noExits s.1) _
        (fun done g rest s t eq hs => ?_) ?_ hChecks
      rotate_left
      · rfl
      obtain ⟨cid, rs⟩ := g
      obtain ⟨exits, has⟩ := s
      change Tells t _ _
      dsimp -zeta only
      repeat step_value
      cases rs with
      | nil =>
        intro eq; cases eq
        exact ⟨_, rfl, hs.snoc ⟨fun _ => rfl, fun _ _ e => (by cases e)⟩⟩
      | cons sample tail =>
        dsimp -zeta only
        by_cases ht : (sample.algorithm == some .treeAllReduce) = true
        · refine GuardStep.yes ht ?_
          refine then_ fun after hOk => fun eq => ?_
          cases eq
          refine ⟨_, rfl, hs.snoc ⟨fun e => (by cases e), fun a b e _ => ?_⟩⟩
          cases e; exact hOk
        · refine GuardStep.no ht ?_
          have none_ : ∀ b, Step index (cid, sample :: tail) exits b := fun b =>
            ⟨fun e => (by cases e), fun a b e h => (by cases e; exact absurd (by simp [h]) ht)⟩
          split
          · step_value
            exact then_ fun _ _ => fun eq => (by cases eq; exact ⟨_, rfl, hs.snoc (none_ _)⟩)
          · split
            · step_value
              exact then_ fun _ _ => fun eq => (by cases eq; exact ⟨_, rfl, hs.snoc (none_ _)⟩)
            · step_value
              exact then_ fun _ _ => fun eq => (by cases eq; exact ⟨_, rfl, hs.snoc (none_ _)⟩)
    obtain ⟨exits, has⟩ := st
    dsimp -zeta only
    repeat step_value
    refine then_ fun _ _ => ?_
    refine then_ fun _ hWaits => fun _ => ⟨groups, exits, members, chain, fun id y hy => ?_⟩
    rw [Std.HashMap.forIn_eq_forIn_toList] at hWaits
    have all := loop (fun done (_ : PUnit) => ∀ q ∈ done, Exited exits q.2) _
      (fun done q rest s t eq hs => ?_) (by simp) hWaits
    · obtain ⟨i, hi⟩ := (listed y).mpr ⟨id, hy⟩
      exact all _ hi
    · obtain ⟨i, y⟩ := q
      change Tells t _ _
      dsimp -zeta only
      step_value
      refine then_ fun counts hCounts => ?_
      have tally : Counted exits y (preds y) counts := by
        have := loop (fun (done : List (Bool × List Nat)) m =>
            Counted exits y (done.flatMap fun b => b.2.map (b.1, ·)) m) _
          (fun done b rest m t eq hs => ?_) ⟨by simp, by simp⟩ hCounts
        · simpa [preds] using this
        · obtain ⟨inbound, ids⟩ := b
          change Tells t _ _
          dsimp -zeta only
          step_value
          refine then_ fun m' hIds => fun eq => ?_
          cases eq
          refine ⟨_, rfl, ?_⟩
          have := loop (fun (some : List Nat) m => Counted exits y
              ((done.flatMap fun b => b.2.map (b.1, ·)) ++ some.map (inbound, ·)) m) _
            (fun some f rest m t eq hs => ?_) (by simpa using hs) hIds
          · simpa using this
          · change Tells t _ _
            step_value
            have next : ∀ {q}, Counted exits y ((done.flatMap fun b => b.2.map (b.1, ·)) ++
                some.map (inbound, ·) ++ [(inbound, f)]) q → t = ForInStep.yield q →
                ∃ s', t = ForInStep.yield s' ∧ Counted exits y ((done.flatMap fun b => b.2.map (b.1, ·)) ++
                  (some ++ [f]).map (inbound, ·)) s' := by
              intro q h e
              exact ⟨q, e, by simpa using h⟩
            cases hr : (ExchangeExits.roles exits).get? f with
            | none =>
              exact fun eq => next (hs.skip (inbound, f) fun g src dst h => by
                dsimp only at h; rw [hr] at h; cases h) (by cases eq; rfl)
            | some v =>
              obtain ⟨g, src, dst⟩ := v
              dsimp -zeta only
              step_let add hAdd
              have added : Tells t (∃ s', t = ForInStep.yield s' ∧ Counted exits y
                  ((done.flatMap fun b => b.2.map (b.1, ·)) ++ (some ++ [f]).map (inbound, ·)) s') (add ()) := by
                rw [hAdd]
                dsimp -zeta only
                refine asks fun ok => ?_
                step_value
                exact fun eq => next (hs.add (inbound, f) hr (beq_iff_eq.mp ok)) (by cases eq; rfl)
              clear hAdd
              have skipped : ¬ foreign y g → t = ForInStep.yield m →
                  ∃ s', t = ForInStep.yield s' ∧ Counted exits y
                    ((done.flatMap fun b => b.2.map (b.1, ·)) ++ (some ++ [f]).map (inbound, ·)) s' :=
                fun no e => next (hs.skip (inbound, f) fun g' src' dst' h => by
                  dsimp only at h; rw [hr] at h; cases h; exact no) e
              split
              · rename_i hc
                split
                · rename_i own
                  exact fun eq => skipped (by unfold foreign; rw [ite_eq_left hc]; simpa using own)
                    (by cases eq; rfl)
                · exact added
              · rename_i hc
                split
                · rename_i own
                  exact fun eq => skipped (by unfold foreign; rw [ite_eq_right hc]; simpa using own)
                    (by cases eq; rfl)
                · exact added
      refine then_ fun _ hFinal => fun eq => ?_
      cases eq
      rw [Std.HashMap.forIn_eq_forIn_toList] at hFinal
      have finals := loop (fun done (_ : PUnit) => ∀ q ∈ done,
          q.2 = (ExchangeExits.counts exits).getD (q.1, y.nodeId) 0) _
        (fun done q rest s t eq hs => ?_) (by simp) hFinal
      · refine ⟨_, rfl, fun q hq => ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact hs q hq
        · rw [List.mem_singleton.mp hq]
          refine ⟨tally.role, fun g hf => ?_⟩
          obtain ⟨h1, h2⟩ := tally.count g hf
          by_cases z : (preds y).countP (fun q => owner exits q.2 == some g) = 0
          · exact Or.inl z
          · refine Or.inr ?_
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp (h2 z))
            have := finals (g, c) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hc)
            rw [← h1, Std.HashMap.getD_eq_getD_getElem?, hc]
            exact this
      · obtain ⟨g, c⟩ := q
        change Tells t _ _
        refine asks fun ok => fun eq => ?_
        cases eq
        refine ⟨_, rfl, fun q hq => ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact hs q hq
        · rw [List.mem_singleton.mp hq]; exact beq_iff_eq.mp ok
  clear hGo
  split
  · exact then_ fun _ _ => main _
  · exact main _

private theorem Chain.mem {index : LookupIndex} {gs : List (Nat × List Row)} {a b : ExchangeExits}
    (h : Chain index gs a b) {g : Nat × List Row} (hg : g ∈ gs) : ∃ c d, Step index g c d := by
  induction gs generalizing a with
  | nil => cases hg
  | cons x gs ih =>
    obtain ⟨c, h1, h2⟩ := h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨a, c, h1⟩
    · exact ih h2 hg

private theorem Grouped.find {index : LookupIndex} {groups : Std.HashMap Nat (List Row)}
    (h : Grouped index groups) {id : Nat} {x : Row} (hx : index.byFlow.get? id = some x)
    (hr : rebuiltHere x = true) : ∃ sample tail, (x.collectiveId, sample :: tail) ∈ groups.toList ∧
      ∀ y, y ∈ sample :: tail ↔ (∃ id, index.byFlow.get? id = some y) ∧ rebuiltHere y = true ∧
        y.collectiveId = x.collectiveId := by
  have mem : x ∈ groups.getD x.collectiveId [] := (h _ _).mpr ⟨⟨id, hx⟩, hr, rfl⟩
  cases hg : groups[x.collectiveId]? with
  | none =>
    rw [Std.HashMap.getD_eq_getD_getElem?, hg] at mem
    cases mem
  | some rows =>
    have eq : groups.getD x.collectiveId [] = rows := by
      rw [Std.HashMap.getD_eq_getD_getElem?, hg]; rfl
    cases rows with
    | nil => rw [eq] at mem; cases mem
    | cons sample tail =>
      exact ⟨sample, tail, Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hg, fun y => by rw [← eq, h]⟩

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
  obtain ⟨groups, exits, grouped, chain, _⟩ := exchanged index h
  obtain ⟨sample, tail, mem, members⟩ := grouped.find hx (by simp [rebuiltHere, tree])
  obtain ⟨before, after, step⟩ := chain.mem mem
  obtain ⟨⟨i, hi⟩, hr, hc⟩ := (members sample).mp List.mem_cons_self
  exact ⟨sample, tail, before, after, step.2 sample tail rfl (hTree i sample hi hr hc), members⟩

/-! ## Waiting for a tree -/

/-- What the row waits for in the run of `p` at `base`. A local predecessor is a send of its host,
and an inbound one a broadcast delivered to its host. A row that waits for any of them waits for
every send of its rank and every result delivered to it. -/
structure ExitWaits (p : Profile) (base : Nat) (host : Nat → Nat) (y : Row) : Prop where
  acks : ∀ id ∈ y.localPredecessors, inside p base id = true →
    ∃ e ∈ edges p, id = flow p base e ∧ host (e.source p) = y.nodeId
  deliveries : ∀ id ∈ y.inboundPredecessors, inside p base id = true →
    ∃ e ∈ edges p, e.down = true ∧ id = flow p base e ∧ host (e.target p) = y.nodeId
  all : (∃ id ∈ y.localPredecessors ++ y.inboundPredecessors, inside p base id = true) →
    ∃ r < p.ranks, host r = y.nodeId ∧ (∀ e ∈ sent p r, flow p base e ∈ y.localPredecessors) ∧
      ∀ e ∈ received p r, flow p base e ∈ y.inboundPredecessors

/-- The exits of one run in the final state. -/
private structure Held (exits : ExchangeExits) (c : Nat) (p : Profile) (base : Nat) (host : Nat → Nat) :
    Prop where
  role : ∀ e ∈ edges p, (ExchangeExits.roles exits).get? (flow p base e) =
    some (c, some (host (e.source p)), if e.down then some (host (e.target p)) else none)
  only : ∀ id, owner exits id = some c → inside p base id = true
  count : ∀ r < p.ranks, (ExchangeExits.counts exits).getD (c, host r) 0 =
    (sent p r).length + (received p r).length

private theorem inside_flow {p : Profile} {base id : Nat} (h : inside p base id = true) :
    ∃ e ∈ edges p, id = flow p base e := by
  unfold inside at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, he, eq⟩ := flow_at (p := p) (base := base) (i := id - base) (by omega)
  exact ⟨e, he, by omega⟩

private theorem flow_inside {p : Profile} {base : Nat} {e : Edge} (he : e ∈ edges p) :
    inside p base (flow p base e) = true := by
  have := flow_lt he
  unfold inside flow
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem owner_flow {exits : ExchangeExits} {c : Nat} {p : Profile} {base : Nat} {host : Nat → Nat}
    (h : Held exits c p base host) {id : Nat} : owner exits id = some c ↔ inside p base id = true := by
  refine ⟨h.only id, fun i => ?_⟩
  obtain ⟨e, he, rfl⟩ := inside_flow i
  unfold owner
  rw [h.role e he]; rfl

private theorem Held.waits {index : LookupIndex} {sample : Row} {members : List Row} {exits : ExchangeExits}
    {c : Nat} {p : Profile} {base : Nat} {host : Nat → Nat} {transport : StageKind}
    {enter : Nat → Recursive.Waits Nat} (h : Held exits c p base host)
    (R : Runs index sample members p base host transport enter) {y : Row} (out : Exited exits y)
    (far : foreign y c) (n1 : y.localPredecessors.Nodup) (n2 : y.inboundPredecessors.Nodup) : ExitWaits p base host y := by
  have acks : ∀ id ∈ y.localPredecessors, inside p base id = true →
      ∃ e ∈ edges p, id = flow p base e ∧ host (e.source p) = y.nodeId := by
    intro id hid hi
    obtain ⟨e, he, rfl⟩ := inside_flow hi
    refine ⟨e, he, rfl, ?_⟩
    have := out.role (false, flow p base e) (by simp [preds, hid]) _ _ _ (h.role e he) far
    simpa using this
  have deliveries : ∀ id ∈ y.inboundPredecessors, inside p base id = true →
      ∃ e ∈ edges p, e.down = true ∧ id = flow p base e ∧ host (e.target p) = y.nodeId := by
    intro id hid hi
    obtain ⟨e, he, rfl⟩ := inside_flow hi
    have := out.role (true, flow p base e) (by simp [preds, hid]) _ _ _ (h.role e he) far
    cases hd : e.down with
    | false => simp [hd] at this
    | true => exact ⟨e, he, hd, rfl, by simpa [hd] using this⟩
  refine ⟨acks, deliveries, fun some_ => ?_⟩
  obtain ⟨r, hr, at_⟩ : ∃ r < p.ranks, host r = y.nodeId := by
    obtain ⟨id, hid, hi⟩ := some_
    rcases List.mem_append.mp hid with hid | hid
    · obtain ⟨e, he, _, eq⟩ := acks id hid hi
      exact ⟨_, (endpoints R.valid he).1, eq⟩
    · obtain ⟨e, he, _, _, eq⟩ := deliveries id hid hi
      exact ⟨_, (endpoints R.valid he).2.1, eq⟩
  let L := y.localPredecessors.filter (inside p base)
  let I := y.inboundPredecessors.filter (inside p base)
  have hL : ∀ id ∈ L, id ∈ (sent p r).map (flow p base) := by
    intro id hid
    obtain ⟨hid, hi⟩ := List.mem_filter.mp hid
    obtain ⟨e, he, rfl, eq⟩ := acks id hid hi
    have := R.apart _ _ (endpoints R.valid he).1 hr (eq.trans at_.symm)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨he, by simp [this]⟩)
  have hI : ∀ id ∈ I, id ∈ (received p r).map (flow p base) := by
    intro id hid
    obtain ⟨hid, hi⟩ := List.mem_filter.mp hid
    obtain ⟨e, he, d, rfl, eq⟩ := deliveries id hid hi
    have := R.apart _ _ (endpoints R.valid he).2.1 hr (eq.trans at_.symm)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨he, by simp [this, d]⟩)
  have nL : L.Nodup := List.Pairwise.filter _ n1
  have nI : I.Nodup := List.Pairwise.filter _ n2
  have lL := nL.length_le_of_subset hL
  have lI := nI.length_le_of_subset hI
  rw [List.length_map] at lL lI
  have split : (preds y).countP (fun q => owner exits q.2 == some c) = L.length + I.length := by
    have test : ∀ id, (owner exits id == some c) = inside p base id := by
      intro id
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq]
      exact owner_flow h
    unfold preds
    rw [List.countP_append, List.countP_map, List.countP_map, List.countP_eq_length_filter,
      List.countP_eq_length_filter]
    simp only [Function.comp_def, test]
    rfl
  have total : L.length + I.length = (sent p r).length + (received p r).length := by
    have := out.count c far
    rw [split] at this
    rcases this with zero | eq
    · exfalso
      obtain ⟨id, hid, hi⟩ := some_
      rcases List.mem_append.mp hid with hid | hid
      · have : id ∈ L := List.mem_filter.mpr ⟨hid, hi⟩
        rw [List.length_eq_zero_iff.mp (by omega : L.length = 0)] at this; cases this
      · have : id ∈ I := List.mem_filter.mpr ⟨hid, hi⟩
        rw [List.length_eq_zero_iff.mp (by omega : I.length = 0)] at this; cases this
    · rw [eq, ← at_, h.count r hr]
  have full : ∀ {xs ys : List Nat}, xs.Nodup → (∀ i ∈ xs, i ∈ ys) → ys.length ≤ xs.length →
      ∀ i ∈ ys, i ∈ xs := by
    intro xs ys nd sub len i hi
    refine Classical.byContradiction fun no => ?_
    have := (List.nodup_cons.mpr ⟨no, nd⟩).length_le_of_subset (l₂ := ys) (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact sub j hj)
    rw [List.length_cons] at this
    omega
  refine ⟨r, hr, at_, fun e he => ?_, fun e he => ?_⟩
  · exact (List.mem_filter.mp (full nL hL (by rw [List.length_map]; omega) _ (List.mem_map_of_mem he))).1
  · exact (List.mem_filter.mp (full nI hI (by rw [List.length_map]; omega) _ (List.mem_map_of_mem he))).1

/-- The check of one tree collective, read as a run. -/
private def Reads (index : LookupIndex) (g : Nat × List Row) : Prop :=
  g.2 = [] ∨ ∃ sample tail, g.2 = sample :: tail ∧ sample.algorithm = some .treeAllReduce ∧ sample.collectiveId = g.1 ∧
    ∀ before after, checkTreeGroup index sample g.2 before = .ok after →
      ∃ p base host transport enter, Runs index sample g.2 p base host transport enter ∧
        Exits sample p base host before after

private theorem Chain.held {index : LookupIndex} : ∀ {gs : List (Nat × List Row)} {a b : ExchangeExits},
    Chain index gs a b → (gs.map (·.1)).Nodup → (∀ g ∈ gs, Reads index g) →
    (∀ g ∈ gs, (∀ id, owner a id ≠ some g.1) ∧ ∀ h, (ExchangeExits.counts a).getD (g.1, h) 0 = 0) →
    (∀ g ∈ gs, g.2 ≠ [] → ∃ sample p base host transport enter,
      Runs index sample g.2 p base host transport enter ∧ Held b g.1 p base host) ∧
    (∀ id v, (ExchangeExits.roles a).get? id = some v → (ExchangeExits.roles b).get? id = some v) ∧
    ∀ c, c ∉ gs.map (·.1) → (∀ id, owner b id = some c → owner a id = some c) ∧
      ∀ h, (ExchangeExits.counts b).getD (c, h) 0 = (ExchangeExits.counts a).getD (c, h) 0
  | [], _, _, h, _, _, _ => by
    cases h
    exact ⟨fun _ h => (by cases h), fun _ _ h => h, fun _ _ => ⟨fun _ h => h, fun _ => rfl⟩⟩
  | g :: gs, a, d, ⟨b, step, rest⟩, nd, reads, clean => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases reads g List.mem_cons_self with nil | ⟨sample, tail, eq, tree, cid, read⟩
    · cases step.1 nil
      obtain ⟨held, mono, same⟩ := Chain.held rest nd.2 (fun x hx => reads x (List.mem_cons_of_mem _ hx))
        (fun x hx => clean x (List.mem_cons_of_mem _ hx))
      refine ⟨fun x hx ne => ?_, mono, fun c hc => same c fun h => hc (List.mem_cons_of_mem _ h)⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd nil ne
      · exact held x hx ne
    obtain ⟨p, base, host, transport, enter, R, E⟩ := read a b (by rw [eq]; exact step.2 sample tail eq tree)
    obtain ⟨fresh, role, other, count, apart⟩ := E
    simp only [cid] at role count apart
    obtain ⟨cleanId, cleanCount⟩ := clean g List.mem_cons_self
    -- Group `g` adds owners of its own flows only.
    have owns : ∀ id c, owner b id = some c → (c = g.1 ∧ inside p base id = true) ∨ owner a id = some c := by
      intro id c h
      cases hi : inside p base id with
      | true =>
        obtain ⟨e, he, rfl⟩ := inside_flow hi
        unfold owner at h
        rw [role e he] at h
        exact Or.inl ⟨(Option.some.inj h).symm, rfl⟩
      | false => unfold owner at h ⊢; rw [other id hi] at h; exact Or.inr h
    obtain ⟨held, mono, same⟩ := Chain.held rest nd.2 (fun x hx => reads x (List.mem_cons_of_mem _ hx))
      (fun x hx => by
        have ne : x.1 ≠ g.1 := fun e => nd.1 (e ▸ List.mem_map_of_mem hx)
        obtain ⟨c1, c2⟩ := clean x (List.mem_cons_of_mem _ hx)
        exact ⟨fun id h => (owns id _ h).elim (fun h => ne h.1) (c1 id), fun h => (apart _ h ne).trans (c2 h)⟩)
    obtain ⟨own, counts⟩ := same g.1 nd.1
    refine ⟨fun x hx ne => ?_, fun id v h => mono id v ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨sample, p, base, host, transport, enter, R, fun e he => mono _ _ (role e he), fun id h => ?_,
          fun r hr => ?_⟩
        · rcases owns id _ (own id h) with h | h
          · exact h.2
          · exact absurd h (cleanId id)
        · rw [counts, count r hr, cleanCount, Nat.zero_add]
      · exact held x hx ne
    · cases hi : inside p base id with
      | true =>
        obtain ⟨e, he, rfl⟩ := inside_flow hi
        rw [fresh e he] at h; cases h
      | false => rw [other id hi]; exact h
    · rw [List.map_cons, List.mem_cons, not_or] at hc
      obtain ⟨c1, c2⟩ := same c hc.2
      exact ⟨fun id h => (owns id c (c1 id h)).elim (fun h => absurd h.1 hc.1) fun h => h,
        fun h => (c2 h).trans (apart c h hc.1)⟩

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

private theorem ascending : ∀ {xs : List Nat}, strictlyAscending xs = true → xs.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: xs, h => by
    simp only [strictlyAscending, Bool.and_eq_true, decide_eq_true_eq] at h
    have rest := ascending h.2
    refine List.pairwise_cons.mpr ⟨fun c hc => ?_, rest⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp rest).1 c hc)

/-- An accepted row names each predecessor once. -/
private theorem distinct {r : Row} (ok : checkRow r = .ok ()) :
    r.localPredecessors.Nodup ∧ r.inboundPredecessors.Nodup := by
  have fields : checkProgress r = .ok () →
      r.localPredecessors.Nodup ∧ r.inboundPredecessors.Nodup := by
    intro h
    rw [checkProgress, RecursiveGuard.require_then, Bool.and_eq_true] at h
    exact ⟨(ascending h.1.1).imp Nat.ne_of_lt, (ascending h.1.2).imp Nat.ne_of_lt⟩
  have moved : ∀ a ph, checkTransportRow r a ph = .ok () → checkProgress r = .ok () := by
    intro a ph h
    have h : checkTransportFields r a ph = .ok () := by
      unfold checkTransportRow at h
      repeat' split at h
      all_goals exact (RecursiveGuard.require_then.mp h).2
    simp only [checkTransportFields, RecursiveGuard.next] at h
    exact h.2.2.2.1
  have timed : checkComputeRow r = .ok () → checkProgress r = .ok () := by
    intro h
    simp only [checkComputeRow, RecursiveGuard.next] at h
    exact h.2.2.2.2.2.2.2.2.1
  rw [checkRow, RecursiveGuard.require_then, RecursiveGuard.require_then] at ok
  have ok := ok.2.2
  apply fields
  split at ok
  all_goals
    dsimp only at ok
    split at ok <;> have last := (RecursiveGuard.require_then.mp ok).2
  all_goals first
    | exact moved _ _ last
    | exact timed last
    | cases last

/-- The premises of `group_sound` hold in an accepted log. -/
private theorem tree_group {rows rs : List Row} (h : checkRows rows = .ok ()) (hc : canonicalize rows = .ok rs)
    {c : Nat} {sample : Row} {tail : List Row} (tree : sample.algorithm = some .treeAllReduce)
    (members : ∀ y, y ∈ sample :: tail ↔ (∃ id, (lookupIndex rs).byFlow.get? id = some y) ∧
      rebuiltHere y = true ∧ y.collectiveId = c) :
    sample.collectiveId = c ∧ (∀ y, y ∈ sample :: tail ↔
        (∃ id, (lookupIndex rs).byFlow.get? id = some y) ∧ sameGroup sample y = true) ∧
      ∀ before after, checkTreeGroup (lookupIndex rs) sample (sample :: tail) before = .ok after →
        ∃ p base host transport enter,
          Runs (lookupIndex rs) sample (sample :: tail) p base host transport enter ∧
            Exits sample p base host before after := by
  obtain ⟨_, rs', hc', _, cont, each, cover, _⟩ := (replay_iff rows).mp h
  cases hc.symm.trans hc'
  have rowOk : ∀ r ∈ rs, checkRow r = .ok () := fun r hr => (replayRow_iff r).mpr (each r hr)
  have firsts := first_rows rs
  obtain ⟨same, _⟩ := continuous cont
  obtain ⟨⟨i, hi⟩, _, sc⟩ := (members sample).mp List.mem_cons_self
  have sIn := (firsts.1 i sample hi).1
  have labelled : ∀ {y : Row}, rebuiltHere y = true → y.algorithm.isSome := by
    intro y hr
    unfold rebuiltHere at hr
    cases ha : y.algorithm with
    | none => simp [ha] at hr
    | some _ => rfl
  -- A row of a collective is not a compute stage, so its collective ID names its group.
  have group : ∀ y ∈ rs, y.algorithm.isSome → groupId y = (false, y.collectiveId) := by
    intro y hy hs
    have := (transport (rowOk y hy) hs).1
    unfold groupId Row.isCompute
    cases k : y.stageKind <;> rw [k] at this <;> simp [StageKind.isTransport] at this ⊢
  have sg := group sample sIn (by rw [tree]; rfl)
  have facts : ∀ y ∈ sample :: tail, y ∈ rs ∧ config y = config sample := by
    intro y hy
    obtain ⟨⟨i, hi⟩, hr, eq⟩ := (members y).mp hy
    have hy := (firsts.1 i y hi).1
    exact ⟨hy, same y hy sample sIn (by rw [group y hy (labelled hr), sg, eq, sc])⟩
  have carries : ∀ y ∈ sample :: tail, ∃ ph, Carries y ph := by
    intro y hy
    obtain ⟨hy, eq⟩ := facts y hy
    have ha : y.algorithm = some .treeAllReduce := (congrArg (·.1) eq).trans tree
    obtain ⟨ht, ph, hp⟩ := transport (rowOk y hy) (by rw [ha]; rfl)
    exact ⟨ph, ht, ha, hp⟩
  obtain ⟨ph, carry⟩ := carries sample List.mem_cons_self
  obtain ⟨_, _, stripe, _, fields⟩ := (each sample sIn).1 ph carry
  obtain ⟨n, hCount⟩ := tree_count cover sIn carry.1 carry.2.1 (progress fields).2.2.2
  have hn : 2 ≤ sample.groupSize := by
    have : Tree.fits sample.groupSize _ _ = true := stripe.1
    simp only [Tree.fits, Bool.and_eq_true, decide_eq_true_eq] at this
    omega
  have hStages : sample.groupStages =
      2 * (sample.groupSize - 1) * (sample.groupStages / (2 * (sample.groupSize - 1))) := by
    rw [hCount, Nat.mul_div_cancel_left _ (by omega)]
  have near : ∀ y, sameGroup sample y = true ↔ groupId sample = groupId y := by
    intro y; simp [sameGroup, groupId]
  have all : ∀ y, y ∈ sample :: tail ↔
      (∃ id, (lookupIndex rs).byFlow.get? id = some y) ∧ sameGroup sample y = true := by
    intro y
    rw [members, near, sg]
    refine and_congr_right fun ⟨i, hi⟩ => ?_
    have hy := (firsts.1 i y hi).1
    constructor
    · rintro ⟨hr, eq⟩; rw [group y hy (labelled hr), eq, sc]
    · intro e
      have ha : y.algorithm = some .treeAllReduce :=
        (congrArg (·.1) (same y hy sample sIn (by rw [sg, e]))).trans tree
      exact ⟨by simp [rebuiltHere, ha], (congrArg (·.2) e).symm.trans sc⟩
  refine ⟨sc, all, fun before after ok => group_sound (lookupIndex rs) sample (sample :: tail) before after
    hStages stripe.1 (fun y hy => ?_) (fun i y hi g => ⟨(all y).mpr ⟨⟨i, hi⟩, g⟩, (firsts.1 i y hi).2⟩) ok⟩
  obtain ⟨ph, cy⟩ := carries y hy
  have := ((each y (facts y hy).1).1 ph cy).2.1.1
  have eq : y.groupSize = sample.groupSize := congrArg (·.2.1) (facts y hy).2
  rw [← eq]; exact this

/-- The first row of a tree row's flow, in the log's index. -/
private theorem first_of {rows rs : List Row} (h : checkRows rows = .ok ()) (hc : canonicalize rows = .ok rs)
    {x : Row} (xIn : x ∈ rs) (tree : x.algorithm = some .treeAllReduce) :
    ∃ z, (lookupIndex rs).byFlow.get? x.flowId = some z ∧ z.flowId = x.flowId ∧ stageId z = stageId x ∧
      z.collectiveId = x.collectiveId ∧ z.algorithm = some .treeAllReduce ∧
      ∀ id y, (lookupIndex rs).byFlow.get? id = some y → rebuiltHere y = true →
        y.collectiveId = z.collectiveId → y.algorithm = some .treeAllReduce := by
  obtain ⟨_, rs', hc', _, cont, each, _⟩ := (replay_iff rows).mp h
  cases hc.symm.trans hc'
  have firsts := first_rows rs
  obtain ⟨same, stage⟩ := continuous cont
  obtain ⟨z, hz⟩ := firsts.2 x xIn
  obtain ⟨zIn, zFlow⟩ := firsts.1 _ z hz
  have zStage : stageId z = stageId x := stage z zIn x xIn zFlow
  have zGroup : groupId z = groupId x := Prod.ext (congrArg (·.1) zStage) (congrArg (·.2.1) zStage)
  have zTree : z.algorithm = some .treeAllReduce := (congrArg (·.1) (same z zIn x xIn zGroup)).trans tree
  refine ⟨z, hz, zFlow, zStage, congrArg (·.2) zGroup, zTree, fun id y hy hr eq => ?_⟩
  have hy := (firsts.1 id y hy).1
  have side : ∀ w ∈ rs, w.algorithm.isSome → w.isCompute = false := by
    intro w hw hs
    have := (transport ((replayRow_iff w).mpr (each w hw)) hs).1
    unfold Row.isCompute
    cases k : w.stageKind <;> rw [k] at this <;> simp [StageKind.isTransport] at this ⊢
  have hs : y.algorithm.isSome := by
    unfold rebuiltHere at hr
    cases ha : y.algorithm with
    | none => simp [ha] at hr
    | some _ => rfl
  refine (congrArg (·.1) (same y hy z zIn ?_)).trans zTree
  unfold groupId
  rw [side y hy hs, side z zIn (by rw [zTree]; rfl), eq]

/-- In an accepted log, the collective of every tree row `x` is a run of the specification's double
tree. The members are the first rows of its flows, and one of them is at `x`'s stage. -/
theorem log_trees {rows rs : List Row} (h : checkRows rows = .ok ()) (hc : canonicalize rows = .ok rs)
    {x : Row} (xIn : x ∈ rs) (tree : x.algorithm = some .treeAllReduce) :
    ∃ sample members p base host transport enter,
      Runs (lookupIndex rs) sample members p base host transport enter ∧
      (∀ y, y ∈ members ↔ (∃ id, (lookupIndex rs).byFlow.get? id = some y) ∧ sameGroup sample y = true) ∧
      ∃ y ∈ members, y.flowId = x.flowId ∧ stageId y = stageId x := by
  obtain ⟨z, hz, zFlow, zStage, _, zTree, trees⟩ := first_of h hc xIn tree
  obtain ⟨_, rs', hc', _, _, _, _, _, exch, _⟩ := (replay_iff rows).mp h
  cases hc.symm.trans hc'
  obtain ⟨sample, tail, before, after, ok, members⟩ := exchange_group (lookupIndex rs) exch hz trees zTree
  obtain ⟨⟨i, hi⟩, hr, eq⟩ := (members sample).mp List.mem_cons_self
  obtain ⟨_, all, sound⟩ := tree_group h hc (trees i sample hi hr eq) members
  obtain ⟨p, base, host, tr, enter, runs, _⟩ := sound before after ok
  exact ⟨sample, sample :: tail, p, base, host, tr, enter, runs, all,
    z, (members z).mpr ⟨⟨_, hz⟩, by simp [rebuiltHere, zTree], rfl⟩, zFlow, zStage⟩

/-- The same run also fixes how other stages wait for it, in a log whose only rebuilt collectives are
double trees. `ExitWaits` holds for the first row of every flow outside the collective. -/
theorem log_exits {rows rs : List Row} (h : checkRows rows = .ok ()) (hc : canonicalize rows = .ok rs)
    (only : ∀ y ∈ rs, rebuiltHere y = true → y.algorithm = some .treeAllReduce)
    {x : Row} (xIn : x ∈ rs) (tree : x.algorithm = some .treeAllReduce) :
    ∃ sample members p base host transport enter,
      Runs (lookupIndex rs) sample members p base host transport enter ∧
      (∃ y ∈ members, y.flowId = x.flowId ∧ stageId y = stageId x) ∧
      ∀ id y, (lookupIndex rs).byFlow.get? id = some y → foreign y x.collectiveId →
        ExitWaits p base host y := by
  obtain ⟨z, hz, zFlow, zStage, zId, zTree, _⟩ := first_of h hc xIn tree
  obtain ⟨_, rs', hc', _, _, each, _, _, exch, _⟩ := (replay_iff rows).mp h
  cases hc.symm.trans hc'
  have firsts := first_rows rs
  obtain ⟨groups, exits, grouped, chain, waits⟩ := exchanged _ exch
  have reads : ∀ g ∈ groups.toList, Reads (lookupIndex rs) g := by
    rintro ⟨c, members⟩ hg
    have eq : groups.getD c [] = members := by
      rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hg]; rfl
    cases members with
    | nil => exact Or.inl rfl
    | cons sample tail =>
      have spec : ∀ y, y ∈ sample :: tail ↔ (∃ id, (lookupIndex rs).byFlow.get? id = some y) ∧
          rebuiltHere y = true ∧ y.collectiveId = c := fun y => by rw [← eq, grouped]
      obtain ⟨⟨i, hi⟩, hr, _⟩ := (spec sample).mp List.mem_cons_self
      have ht := only sample (firsts.1 i sample hi).1 hr
      obtain ⟨cid, _, sound⟩ := tree_group h hc ht spec
      exact Or.inr ⟨sample, tail, rfl, ht, cid, sound⟩
  have keys : (groups.toList.map (·.1)).Nodup := List.pairwise_map.mpr
    ((Std.HashMap.distinct_keys_toList (m := groups)).imp fun h => by simpa using h)
  obtain ⟨held, _⟩ := chain.held keys reads (fun g _ => by
    have none_ : ∀ f, (ExchangeExits.roles noExits).get? f = none := fun f => by
      rw [Std.HashMap.get?_eq_getElem?]; exact Std.HashMap.getElem?_empty
    exact ⟨fun id e => (by unfold owner at e; rw [none_] at e; cases e), fun h => Std.HashMap.getD_empty⟩)
  obtain ⟨sample, tail, mem, members⟩ := grouped.find hz (by simp [rebuiltHere, zTree])
  obtain ⟨_, p, base, host, tr, enter, R, H⟩ := held _ mem (by simp)
  rw [zId] at H
  exact ⟨_, _, p, base, host, tr, enter, R,
    ⟨z, (members z).mpr ⟨⟨_, hz⟩, by simp [rebuiltHere, zTree], rfl⟩, zFlow, zStage⟩,
    fun id y hy far =>
      have ⟨n1, n2⟩ := distinct ((replayRow_iff y).mpr (each y (firsts.1 id y hy).1))
      H.waits R (waits id y hy) far n1 n2⟩

end TreeGuard
