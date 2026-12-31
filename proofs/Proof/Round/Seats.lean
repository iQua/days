import Proof.Round.Loaded
import Proof.Round.Ledgers
import Proof.Local.HostLedger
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
open private tables_loop from Proof.Dispatch.SwiftStore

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

private theorem without_loop {v : alloc.vec.Vec image.FlowGeneratorState} (n : Nat) : ∀ {i : Usize}, v.val.length - i.val = n →
    scalar.swift.host_has_swift_loop v i = ok false → ∀ (j : Nat) g, i.val ≤ j → v.val[j]? = some g → ∀ w, g.kind ≠ .Swift w := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i left run j g low at' w is
    rw [scalar.swift.host_has_swift_loop] at run
    have inside := (List.getElem?_eq_some_iff.mp at').1
    have more : i < alloc.vec.Vec.len v := by simp; omega
    simp only [more, ite_true] at run
    obtain ⟨g', get, run⟩ := bound run
    obtain ⟨c, which, run⟩ := bound run
    cases c with
    | true => cases same run
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨k, step, run⟩ := bound run
      have step := next step
      rcases Nat.lt_or_eq_of_le low with later | rfl
      · exact ih _ (by omega) rfl run j g (by omega) at' w is
      · obtain rfl := Option.some.inj ((vec_at get).symm.trans at')
        rw [is] at which; cases same which

/-- A store without the tables has no host with Swift. -/
private theorem none_loop {states : alloc.vec.Vec image.HostState} {joins : Slice event.FlowId} (n : Nat) : ∀ {i : Usize} {a b : alloc.vec.Vec stage_index.HostStageSlot} {swift : Bool},
    states.val.length - i.val = n → scalar.HostStore.tables_loop0 states joins a swift i = ok (b, false) →
      swift = false ∧ ∀ (j : Nat) s, i.val ≤ j → states.val[j]? = some s → scalar.swift.host_has_swift s = ok false := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b swift left run
    rw [scalar.HostStore.tables_loop0] at run
    by_cases more : i < alloc.vec.Vec.len states
    · have inside : i.val < states.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨state, read, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨more', test, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      obtain ⟨rfl, rest⟩ := ih _ (by omega) rfl run
      cases swift with
      | true => cases same test
      | false =>
        refine ⟨rfl, fun k s low there => ?_⟩
        rcases Nat.lt_or_eq_of_le low with later | rfl
        · exact rest k s (by omega) there
        · cases Option.some.inj ((vec_at read).symm.trans there); exact test
    · have past : states.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      exact ⟨rfl, fun k s low there => absurd (List.getElem?_eq_some_iff.mp there).1 (by omega)⟩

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

private abbrev scaleLoop (s : image.HostState) :=
  scalar.swift.build_host_swift_tables_loop s.egress_link s.queue s.in_service s.tx_ready_pending s.generators
    s.stages s.tcp_receivers s.roce_receivers s.roce_selective s.swift_receivers s.pfc s.next_origin_seq
    s.next_payload_seq s.sourced_packets s.departed_packets s.received_packets

/-- Without a Swift sender or an endpoint table, no scale table is built. -/
private theorem no_scales {s : image.HostState} (bare : Bare s) (n : Nat) :
    ∀ {i : Usize} {a b : alloc.vec.Vec (Option swift.SwiftScaleTable)}, s.generators.val.length - i.val = n → (∀ t ∈ a.val, t = none) →
      scaleLoop s a i = ok b → ∀ t ∈ b.val, t = none := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b left old run
    rw [scaleLoop, scalar.swift.build_host_swift_tables_loop] at run
    split at run
    swap; · cases same run; exact old
    rename_i more
    have more : i.val < s.generators.val.length := by simpa using more
    obtain ⟨g, get, run⟩ := bound run
    have plain := bare.2 g (List.mem_of_getElem? (vec_at get))
    have go : (do let c ← alloc.vec.Vec.push a none; let j ← i + 1#usize; scaleLoop s c j) = ok b → ∀ t ∈ b.val, t = none := fun run => by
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
    have empty : scalar.swift.sender_table s g = ok none := by
      cases kind : g.kind with
      | Swift q => exact absurd kind (plain q)
      | _ => simp [scalar.swift.sender_table, scalar.swift.control, kind, image.HostState.falcon, bare.1]
    obtain ⟨v, seen, run⟩ := bound run
    obtain rfl : v = none := same (seen.symm.trans empty)
    exact go run

/-- There is one table for each host. -/
private theorem as_many {states : alloc.vec.Vec image.HostState} (n : Nat) : ∀ {i : Usize} {a a' : alloc.vec.Vec (alloc.vec.Vec (Option swift.SwiftScaleTable))},
    states.val.length - i.val = n → i.val ≤ states.val.length → a.val.length = i.val → scalar.HostStore.tables_loop1 states a i = ok a' → a'.val.length = states.val.length := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a a' left within size run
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
  have serial : seats x.hosts (home n).val = some (c, i) := by simp only [LocalProof.seats, states, there, at', Option.bind_some, Option.map_some]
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
  have scales : (b = false → swifts x.hosts (home n).val = fun _ => none) ∧ (b = true → ∃ v, scalar.swift.build_host_swift_tables c = ok v ∧
      swifts x.hosts (home n).val = fun p => v.val[p]?.join) := by
    cases store : HostArm.swiftTables x.hosts with
    | none =>
      have off : b = false := by
        unfold scalar.HostStore.tables at build'
        obtain ⟨⟨indices, swift⟩, loop, build'⟩ := bound build'
        cases swift with
        | true => obtain ⟨_, _, build'⟩ := bound build'; rw [← same build'] at store; cases store
        | false => exact same (test.symm.trans ((none_loop _ rfl loop).2 _ c (by simp) there))
      exact ⟨fun _ => by funext p; simp [swifts, store], fun on => by rw [off] at on; cases on⟩
    | some tabs =>
      obtain ⟨all, size⟩ : HostArm.Tabling t.val tabs ∧ tabs.length = t.val.length := by
        unfold scalar.HostStore.tables at build'
        obtain ⟨⟨indices, swift⟩, _, build'⟩ := bound build'
        cases swift with
        | true =>
          obtain ⟨_, both, build'⟩ := bound build'
          rw [← same build'] at store; cases store
          exact ⟨tables_loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) (fun _ _ _ _ none' => by simp [alloc.vec.Vec.with_capacity] at none') both,
            as_many _ rfl (by simp) (by simp [alloc.vec.Vec.with_capacity]) both⟩
        | false => rw [← same build'] at store; cases store
      have v := List.getElem?_eq_getElem (l := tabs) (size ▸ inside)
      have one' := all _ c _ there v
      have read : swifts x.hosts (home n).val = fun p => (tabs[(home n).val]'(size ▸ inside)).val[p]?.join := by
        funext p; simp only [swifts, store, Option.bind_some, v]
      cases b with
      | true => exact ⟨fun no => (nomatch no), fun _ => ⟨_, one', read⟩⟩
      | false =>
        refine ⟨fun _ => ?_, fun no => (nomatch no)⟩
        have bare := (swift_test test).mp rfl
        have nothing : ∀ e ∈ (tabs[(home n).val]'(size ▸ inside)).val, e = none := by
          unfold scalar.swift.build_host_swift_tables at one'
          exact no_scales bare _ rfl (by simp [alloc.vec.Vec.with_capacity]) one'
        rw [read]
        funext p
        cases e : (tabs[(home n).val]'(size ▸ inside)).val[p]? with
        | none => rfl
        | some u => rw [nothing u (List.mem_of_getElem? e)]; rfl
  cases b with
  | true =>
    simp only [ite_true] at build
    obtain ⟨v, one', build⟩ := bound build
    have is := same build
    refine ⟨⟨h, c, i, here, copy, by rw [← is]; rfl, serial⟩, by rw [← is]; rfl, fun s j eq f p hit => ?_, ?_, fun h' at'' => ?_, ?_, segments', sorted⟩
    · rw [← is] at eq; cases eq; exact finds f p hit
    · obtain ⟨v', one'', eq⟩ := scales.2 rfl
      cases same (one'.symm.trans one'')
      rw [eq, ← is]; funext p; simp [swifts, HostArm.swiftTables]
    · cases here.symm.trans at''; rw [← test', swifted, ← is]
    · rw [flag]; simp only [selects, hosts, kind, here, Option.any_some, Bool.true_and]
  | false =>
    simp only [Bool.false_eq_true, ite_false] at build
    have is := same build
    refine ⟨⟨h, c, i, here, copy, by rw [← is]; rfl, serial⟩, by rw [← is]; rfl, fun s j eq f p hit => ?_, ?_, fun h' at'' => ?_, ?_, segments', sorted⟩
    · rw [← is] at eq; cases eq; exact finds f p hit
    · rw [scales.1 rfl, ← is]; funext p; simp [swifts, HostArm.swiftTables]
    · cases here.symm.trans at''; rw [← test', swifted, ← is]
    · rw [flag]; simp only [selects, hosts, kind, here, Option.any_some, Bool.true_and]

end RoundProof.Opening
