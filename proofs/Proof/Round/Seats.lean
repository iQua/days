import Proof.Round.Ledgers
import Proof.Round.Sprayers
import Proof.Round.Round
import Proof.Dispatch.Opening

/-! # The host of a worker at the start

The serial engine clones the hosts of the image, builds a stage index for each, and, if one of them has Swift, the tables for Swift of each. The worker of a host does this for its host alone.
All of it is a function of the host, so the worker has what the serial engine has at the place of the host. -/

namespace RoundProof.Opening

open Aeneas Aeneas.Std Result RustTime DispatchProof
open LocalProof hiding next
open DispatchProof.Start hiding State Packet Table
open private none_loop without_loop from Proof.Dispatch.SwiftStore

/-! ## A host without Swift -/

private theorem with_loop {v : alloc.vec.Vec image.FlowGeneratorState} (n : Nat) : ∀ {i : Usize}, v.val.length - i.val = n →
    scalar.swift.host_has_swift_loop v i = ok true → ∃ g ∈ v.val, ∃ q, g.kind = .Swift q := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i left run
    rw [scalar.swift.host_has_swift_loop] at run
    split at run
    swap; · cases same run
    rename_i more
    have more : i.val < v.val.length := by simpa using more
    obtain ⟨g, get, run⟩ := bound run
    obtain ⟨b, which, run⟩ := bound run
    cases b with
    | true =>
      refine ⟨g, List.mem_of_getElem? (vec_at get), ?_⟩
      cases kind : g.kind <;> rw [kind] at which <;> first | exact ⟨_, rfl⟩ | cases same which
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      exact ih _ (by omega) rfl run

/-- A host has no receiver and no sender of Swift. -/
def Bare (h : image.HostState) : Prop := h.swift_receivers = none ∧ ∀ v ∈ h.generators.val, ∀ q, v.kind ≠ .Swift q

theorem swift_test {h : image.HostState} {b : Bool} (run : scalar.swift.host_has_swift h = ok b) : b = false ↔ Bare h := by
  unfold scalar.swift.host_has_swift at run
  dsimp only at run
  cases receivers : h.swift_receivers with
  | some r => simp only [receivers, core.option.Option.is_some] at run; cases same run; simp [Bare, receivers]
  | none =>
    simp only [receivers, core.option.Option.is_some] at run
    cases b with
    | true =>
      obtain ⟨g, mem, q, is⟩ := with_loop _ rfl run
      exact ⟨fun no => (nomatch no), fun bare => absurd is (bare.2 g mem q)⟩
    | false =>
      refine ⟨fun _ => ⟨receivers, fun v mem q => ?_⟩, fun _ => rfl⟩
      obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp mem
      exact without_loop _ rfl run j v (by simp) at' q

/-- Without a sender of Swift all tables are empty. -/
private theorem no_scales {l : alloc.vec.Vec image.FlowGeneratorState} (none' : ∀ v ∈ l.val, ∀ q, v.kind ≠ .Swift q) (n : Nat) :
    ∀ {i : Usize} {a b : alloc.vec.Vec (Option swift.SwiftScaleTable)}, l.val.length - i.val = n → (∀ t ∈ a.val, t = none) →
      scalar.swift.build_host_swift_tables_loop l a i = ok b → ∀ t ∈ b.val, t = none := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b left old run
    rw [scalar.swift.build_host_swift_tables_loop] at run
    split at run
    swap; · cases same run; exact old
    rename_i more
    have more : i.val < l.val.length := by simpa using more
    obtain ⟨g, get, run⟩ := bound run
    have plain := none' g (List.mem_of_getElem? (vec_at get))
    have go : (do let c ← alloc.vec.Vec.push a none; let j ← i + 1#usize; scalar.swift.build_host_swift_tables_loop l c j) = ok b → ∀ t ∈ b.val, t = none := fun run => by
      obtain ⟨c, push, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      refine ih _ (by omega) rfl (fun t mem => ?_) run
      have : c.val = a.val ++ [none] := by
        unfold alloc.vec.Vec.push at push
        dsimp only at push
        split at push
        · cases same push; simp
        · simp at push
      rw [this] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact old t mem
      · exact List.mem_singleton.mp mem
    cases kind : g.kind with
    | Swift q => exact absurd kind (plain q)
    | _ => rw [kind] at run; exact go run

/-- There is one table for each host. -/
private theorem as_many {states : alloc.vec.Vec image.HostState} (n : Nat) : ∀ {i : Usize} {a a' : alloc.vec.Vec (alloc.vec.Vec (Option swift.SwiftScaleTable))} {b b' : alloc.vec.Vec (alloc.vec.Vec Usize)},
    states.val.length - i.val = n → i.val ≤ states.val.length → a.val.length = i.val → scalar.HostStore.tables_loop1 states a b i = ok (a', b') → a'.val.length = states.val.length := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a a' b b' left within size run
    rw [scalar.HostStore.tables_loop1] at run
    split at run
    swap
    · rename_i done
      cases same run
      have : ¬i.val < states.val.length := by simpa using done
      omega
    rename_i more
    have more : i.val < states.val.length := by simpa using more
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨c, push, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have step := next step
    refine ih _ (by omega) rfl (by omega) ?_ run
    unfold alloc.vec.Vec.push at push
    dsimp only at push
    split at push
    · cases same push; simp; omega
    · simp at push

/-! ## The host -/

private theorem listed {s : image.HostState} {joins : Slice event.FlowId} {i : stage_index.HostStageSlot} (build : stage_index.HostStageSlot.build s joins = ok i) {f : event.FlowId}
    {p : Usize} (hit : stage_index.KeyedList.first_position i.index.generators_by_flow f = ok (some p)) : ∃ g ∈ s.generators.val, g.flow = f := by
  unfold stage_index.HostStageSlot.build stage_index.HostStageIndex.build at build
  obtain ⟨index', build', build⟩ := bound build
  obtain ⟨_, _, build⟩ := bound build
  cases same build
  obtain ⟨table, one, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  obtain ⟨_, _, build'⟩ := bound build'
  cases same build'
  have call := finds_flow one hit
  change stage_index.HostStageIndex.build.closure.Insts.CoreOpsFunctionFnTupleUsizeFlowId.call s p = _ at call
  unfold stage_index.HostStageIndex.build.closure.Insts.CoreOpsFunctionFnTupleUsizeFlowId.call at call
  obtain ⟨g', read, call⟩ := bound call
  exact ⟨g', List.mem_of_getElem? (vec_at read), same call⟩

/-- The senders of the image are at the sources of their flows: a flow starts at `n` if and only if its sender is at the host of `n`. -/
def Rooted (im : image.SimulationImage) (n : Node) : Prop :=
  ∀ (i : Nat) h, im.host_states.val[i]? = some h → ∀ v ∈ h.generators.val, owns im n v.flow = decide (i = (home n).val)

/-- What the worker of a host has of the host at the start, against the serial state `x`. -/
structure Hosting (im : image.SimulationImage) (n : Node) (x y : State) : Prop where
  seat : ∃ h c i, im.host_states.val[(home n).val]? = some h ∧ HostCopy h c ∧ seats y.hosts 0 = some (c, i) ∧ seats x.hosts (home n).val = some (c, i)
  level : Level y.hosts
  finds : Finds im n y.hosts
  scales : swifts x.hosts (home n).val = swifts y.hosts 0
  plain : ∀ h, im.host_states.val[(home n).val]? = some h → (swifted y = false ↔ Bare h)
  selective : y.has_selective_roce = selects im n
  segments : y.tcp_sent_segments = TcpLedger.slice (owns im n) x.tcp_sent_segments
  sorted : TcpLedger.Ordered x.tcp_sent_segments.entries

theorem hosting {im : image.SimulationImage} {mode : scalar.ObservationMode} {n : Node} {segments : Slice Packet} {x y : State} (X : Loads im x) (start : Starts im mode x)
    (Y : LoadsLocal im n segments y) (kind : n.kind = .Host) (given : segments.val = seeds im n) (rooted : Rooted im n) : Hosting im n x y := by
  have role := Y.role
  rw [kind] at role
  obtain ⟨h, c, here, clone, build, flag, own, one, seed⟩ := role
  obtain ⟨t, copies, build'⟩ := X.hosts
  obtain ⟨states, long, indexed, _⟩ := tables build'
  have low := (List.getElem?_eq_some_iff.mp here).1
  have inside : (home n).val < t.val.length := copies.length_eq ▸ low
  have there : t.val[(home n).val]? = some c := by
    have at' := (List.forall₂_iff_get.mp copies).2 _ low inside
    rw [List.getElem?_eq_getElem inside]
    simp only [List.get_eq_getElem] at at'
    rw [(List.getElem?_eq_some_iff.mp here).2] at at'
    exact congrArg some (same (at'.symm.trans clone))
  obtain ⟨i, at'⟩ : ∃ i, (HostArm.indices x.hosts)[(home n).val]? = some i := ⟨_, List.getElem?_eq_getElem (long ▸ inside)⟩
  have made := indexed _ i c at' (states ▸ there)
  obtain ⟨segments', sorted⟩ := segments_agree start.ledger seed one here given rooted
  have copy := host_copy clone
  have bare : Bare c ↔ Bare h := by unfold Bare; rw [copy.1]
  have serial : seats x.hosts (home n).val = some (c, i) := by simp only [seats, states, there, at', Option.bind_some, Option.map_some]
  -- the store of the worker
  unfold scalar.HostStore.local at build
  obtain ⟨i', index, build⟩ := bound build
  cases same (made.symm.trans index)
  obtain ⟨b, test, build⟩ := bound build
  have test' := (swift_test test).trans bare
  have finds : ∀ f p, stage_index.KeyedList.first_position i.index.generators_by_flow f = ok (some p) → owns im n f = true := fun f p hit => by
    obtain ⟨g, mem, rfl⟩ := listed index hit
    rw [copy.1] at mem
    rw [rooted _ h here g mem]; simp
  -- the tables of the serial engine for this host
  have scales : (b = false → swifts x.hosts (home n).val = (fun _ => none, [])) ∧ (b = true → ∃ v l, scalar.swift.build_host_swift_tables c = ok v ∧
      scalar.swift.host_swift_positions c = ok l ∧ swifts x.hosts (home n).val = (fun p => v.val[p]?.join, l.val)) := by
    cases store : HostArm.swiftTables x.hosts with
    | none =>
      have off : b = false := by
        unfold scalar.HostStore.tables at build'
        obtain ⟨⟨indices, swift⟩, loop, build'⟩ := bound build'
        cases swift with
        | true => obtain ⟨⟨_, _⟩, _, build'⟩ := bound build'; rw [← same build'] at store; cases store
        | false => exact same (test.symm.trans ((none_loop _ rfl loop).2 _ c (by simp) there))
      exact ⟨fun _ => by simp [swifts, store], fun on => by rw [off] at on; cases on⟩
    | some ts =>
      obtain ⟨tabs, places⟩ := ts
      obtain ⟨all, size⟩ := HostArm.swift_tables build' store
      have size' : tabs.length = t.val.length := by
        unfold scalar.HostStore.tables at build'
        obtain ⟨⟨indices, swift⟩, _, build'⟩ := bound build'
        cases swift with
        | true =>
          obtain ⟨⟨_, _⟩, both, build'⟩ := bound build'
          rw [← same build'] at store; cases store
          exact as_many _ rfl (by simp) (by simp [alloc.vec.Vec.with_capacity]) both
        | false => rw [← same build'] at store; cases store
      obtain ⟨one', two'⟩ := all _ c there
      have v := List.getElem?_eq_getElem (l := tabs) (size' ▸ inside)
      have l := List.getElem?_eq_getElem (l := places) (size ▸ inside)
      have one' := one' _ v
      have two' := two' _ l
      cases b with
      | true => exact ⟨fun no => (nomatch no), fun _ => ⟨_, _, one', two', by simp only [swifts, store, Option.bind_some, v, l, Option.map_some, Option.getD_some]⟩⟩
      | false =>
        refine ⟨fun _ => ?_, fun no => (nomatch no)⟩
        obtain ⟨_, plain⟩ := (swift_test test).mp rfl
        have nothing : ∀ e ∈ (tabs[(home n).val]'(size' ▸ inside)).val, e = none := by
          unfold scalar.swift.build_host_swift_tables at one'
          exact no_scales plain _ rfl (by simp [alloc.vec.Vec.with_capacity]) one'
        have empty : (places[(home n).val]'(size ▸ inside)).val = [] := by
          have places' := HostArm.places_built two'
          have : HostArm.swiftPlaces c.generators.val = [] := List.filter_eq_nil_iff.mpr fun k _ => by
            cases at'' : c.generators.val[k]? with
            | none => simp
            | some g => cases kind' : g.kind <;> simp [kind']; exact plain g (List.mem_of_getElem? at'') _ kind'
          rw [this] at places'
          exact List.map_eq_nil_iff.mp places'
        simp only [swifts, store, Option.bind_some, v, l, Option.map_some, Option.getD_some, empty, Prod.mk.injEq, and_true]
        funext p
        cases e : (tabs[(home n).val]'(size' ▸ inside)).val[p]? with
        | none => rfl
        | some u => rw [nothing u (List.mem_of_getElem? e)]; rfl
  cases b with
  | true =>
    simp only [ite_true] at build
    obtain ⟨v, one', build⟩ := bound build
    obtain ⟨l, two', build⟩ := bound build
    have is := same build
    refine ⟨⟨h, c, i, here, copy, by rw [← is]; rfl, serial⟩, by rw [← is]; rfl, fun s j eq f p hit => ?_, ?_, fun h' at'' => ?_, ?_, segments', sorted⟩
    · rw [← is] at eq; cases eq; exact finds f p hit
    · obtain ⟨v', l', one'', two'', eq⟩ := scales.2 rfl
      cases same (one'.symm.trans one''); cases same (two'.symm.trans two'')
      rw [eq, ← is]; simp [swifts, HostArm.swiftTables]
    · cases here.symm.trans at''; rw [← test', swifted, ← is]
    · rw [flag]; simp only [selects, hosts, kind, here, Option.any_some, Bool.true_and]
  | false =>
    simp only [Bool.false_eq_true, ite_false] at build
    have is := same build
    refine ⟨⟨h, c, i, here, copy, by rw [← is]; rfl, serial⟩, by rw [← is]; rfl, fun s j eq f p hit => ?_, ?_, fun h' at'' => ?_, ?_, segments', sorted⟩
    · rw [← is] at eq; cases eq; exact finds f p hit
    · rw [scales.1 rfl, ← is]; simp [swifts, HostArm.swiftTables]
    · cases here.symm.trans at''; rw [← test', swifted, ← is]
    · rw [flag]; simp only [selects, hosts, kind, here, Option.any_some, Bool.true_and]

end RoundProof.Opening
