import Proof.Dispatch.SwiftFeedback
import Proof.Dispatch.Started

/-! # The two Swift tables of the host store

`HostStore::tables` computes two tables once, before the run, if a host uses Swift: the places of
the Swift pairs of each host, and the delay table of each pair. `swift_tables` says what they
hold. No call writes them, so `Placed` and `Scaled` hold in each state in which the store still has
these tables and each Swift pair has its window bounds and its scale (`placed_of`, `scaled_of`). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime
open Completion HostArm

/-- The two Swift tables of a store, with one entry for each host. -/
def swiftTables : scalar.HostStore →
    Option (List (alloc.vec.Vec (Option swift.SwiftScaleTable)) × List (alloc.vec.Vec Usize))
  | .TableSwift s => some (s.swift_tables.val, s.swift_positions.val)
  | .LocalSwift s => some ([s.tables], [s.positions])
  | _ => none

private theorem pushed {T : Type} {v w : alloc.vec.Vec T} {a : T} (run : alloc.vec.Vec.push v a = ok w) :
    w.val = v.val ++ [a] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases same run; simp
  · simp at run

/-- Whether a sender uses Swift. -/
private def uses (g : image.FlowGeneratorState) : Bool := match g.kind with
  | .Swift _ => true
  | _ => false

private theorem places_loop {s : image.HostState} : ∀ (n : Nat) {i : Usize} {a b : alloc.vec.Vec Usize},
    s.generators.val.length - i.val = n → i.val ≤ s.generators.val.length →
    a.val.map UScalar.val = (List.range i.val).filter (fun j => (s.generators.val[j]?).any uses) →
    scalar.swift.host_swift_positions_loop s a i = ok b →
    b.val.map UScalar.val = (List.range s.generators.val.length).filter fun j => (s.generators.val[j]?).any uses := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b left within done run
    rw [scalar.swift.host_swift_positions_loop] at run
    by_cases more : i < alloc.vec.Vec.len s.generators
    · have inside : i.val < s.generators.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨g, get, run⟩ := bound run
      obtain ⟨c, which, run⟩ := bound run
      have is : c = uses g := by
        unfold uses; cases kind : g.kind <;> rw [kind] at which <;> exact (same which).symm
      obtain ⟨a', push, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      refine ih _ (by omega) rfl (by omega) ?_ run
      rw [at', List.range_succ, List.filter_append, ← done]
      have here := vec_at get
      cases c with
      | true =>
        simp only [ite_true] at push
        rw [pushed push]
        simp [here, ← is]
      | false =>
        simp only [Bool.false_eq_true, ite_false] at push
        obtain rfl := same push
        simp [here, ← is]
    · have past : s.generators.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run
      rw [done, show i.val = s.generators.val.length by omega]

/-- **The places of the Swift pairs of a host.** -/
theorem places_built {s : image.HostState} {l : alloc.vec.Vec Usize}
    (run : scalar.swift.host_swift_positions s = ok l) : l.val.map UScalar.val = swiftPlaces s.generators.val := by
  unfold scalar.swift.host_swift_positions at run
  exact places_loop _ rfl (by simp) (by simp [alloc.vec.Vec.new]) run

private theorem scales_loop {l : alloc.vec.Vec image.FlowGeneratorState} :
    ∀ (n : Nat) {i : Usize} {a b : alloc.vec.Vec (Option swift.SwiftScaleTable)},
    l.val.length - i.val = n → a.val.length = i.val →
    (∀ (p : Nat) g q t, l.val[p]? = some g → g.kind = .Swift q → a.val[p]? = some (some t) → scaleOf q = ok t) →
    scalar.swift.build_host_swift_tables_loop l a i = ok b →
    ∀ (p : Nat) g q t, l.val[p]? = some g → g.kind = .Swift q → b.val[p]? = some (some t) → scaleOf q = ok t := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b left size done run
    rw [scalar.swift.build_host_swift_tables_loop] at run
    by_cases more : i < alloc.vec.Vec.len l
    · have inside : i.val < l.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨g, get, run⟩ := bound run
      have here := vec_at get
      -- One entry more, and the rest of the loop.
      have grow : ∀ {o : Option swift.SwiftScaleTable} {a' : alloc.vec.Vec (Option swift.SwiftScaleTable)} {j : Usize},
          alloc.vec.Vec.push a o = ok a' → i + 1#usize = ok j →
          scalar.swift.build_host_swift_tables_loop l a' j = ok b →
          (∀ q t, g.kind = .Swift q → o = some t → scaleOf q = ok t) →
          ∀ (p : Nat) g q t, l.val[p]? = some g → g.kind = .Swift q → b.val[p]? = some (some t) → scaleOf q = ok t := by
        intro o a' j push step run right
        have at' := next step
        have grown := pushed push
        refine ih _ (by omega) rfl (by rw [grown]; simp; omega) (fun p g' q t there kind entry => ?_) run
        rw [grown, List.getElem?_append] at entry
        split at entry
        · exact done p g' q t there kind entry
        · obtain rfl : p = i.val := by
            have := (List.getElem?_eq_some_iff.mp entry).1; simp at this; omega
          obtain rfl := Option.some.inj (here.symm.trans there)
          exact right q t kind (by simpa [size] using entry)
      cases kind : g.kind <;> rw [kind] at run
      case Swift q =>
        obtain ⟨most, one, run⟩ := bound run
        obtain ⟨table, two, run⟩ := bound run
        obtain ⟨a', push, run⟩ := bound run
        obtain ⟨j, step, run⟩ := bound run
        refine grow push step run fun q' t kind' is => ?_
        obtain rfl := image.FlowGeneratorKind.Swift.inj (kind.symm.trans kind')
        obtain rfl := Option.some.inj is
        simp only [scaleOf, one, bind_ok, two]
      all_goals
        obtain ⟨a', push, run⟩ := bound run
        obtain ⟨j, step, run⟩ := bound run
        exact grow push step run fun _ _ kind' => absurd (kind.symm.trans kind') (by simp)
    · simp only [more, ite_false] at run
      cases same run; exact done

/-- **The delay table of each Swift pair of a host.** -/
theorem scales_built {s : image.HostState} {v : alloc.vec.Vec (Option swift.SwiftScaleTable)}
    (run : scalar.swift.build_host_swift_tables s = ok v) {p : Nat} {g : image.FlowGeneratorState}
    {q : image.SwiftGenerator} {t : swift.SwiftScaleTable} (at' : s.generators.val[p]? = some g) (kind : g.kind = .Swift q)
    (entry : v.val[p]? = some (some t)) : scaleOf q = ok t := by
  unfold scalar.swift.build_host_swift_tables at run
  exact scales_loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) run p g q t at' kind entry

/-- The store holds the tables that these hosts give. -/
def Tabling (states : List image.HostState) (tables : List (alloc.vec.Vec (Option swift.SwiftScaleTable)))
    (positions : List (alloc.vec.Vec Usize)) : Prop :=
  ∀ (slot : Nat) s, states[slot]? = some s →
    (∀ v, tables[slot]? = some v → scalar.swift.build_host_swift_tables s = ok v) ∧
      ∀ l, positions[slot]? = some l → scalar.swift.host_swift_positions s = ok l

private theorem both_loop {states : alloc.vec.Vec image.HostState} :
    ∀ (n : Nat) {i : Usize} {a a' : alloc.vec.Vec (alloc.vec.Vec (Option swift.SwiftScaleTable))}
      {b b' : alloc.vec.Vec (alloc.vec.Vec Usize)},
      states.val.length - i.val = n → a.val.length = i.val → b.val.length = i.val → Tabling states.val a.val b.val →
      i.val ≤ states.val.length →
      scalar.HostStore.tables_loop1 states a b i = ok (a', b') →
      Tabling states.val a'.val b'.val ∧ b'.val.length = states.val.length := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a a' b b' left size size' done within run
    rw [scalar.HostStore.tables_loop1] at run
    by_cases more : i < alloc.vec.Vec.len states
    · have inside : i.val < states.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨s, read, run⟩ := bound run
      obtain ⟨v, one, run⟩ := bound run
      obtain ⟨a1, push, run⟩ := bound run
      obtain ⟨l, two, run⟩ := bound run
      obtain ⟨b1, push', run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      have grown := pushed push
      have grown' := pushed push'
      have last : ∀ {T : Type} {c : List T} {e e' : T} {slot : Nat}, c.length = i.val → (c ++ [e])[slot]? = some e' →
          c[slot]? = some e' ∨ slot = i.val ∧ e = e' := by
        intro T c e e' slot size here
        rw [List.getElem?_append] at here
        split at here
        · exact .inl here
        · obtain rfl : slot = i.val := by
            have := (List.getElem?_eq_some_iff.mp here).1; simp at this; omega
          exact .inr ⟨rfl, by simpa [size] using here⟩
      refine ih _ (by omega) rfl (by rw [grown]; simp; omega) (by rw [grown']; simp; omega) (fun slot s' there => ⟨fun w here => ?_, fun w here => ?_⟩) (by omega) run
      · rw [grown] at here
        rcases last size here with old | ⟨rfl, rfl⟩
        · exact (done slot s' there).1 w old
        · cases Option.some.inj ((vec_at read).symm.trans there); exact one
      · rw [grown'] at here
        rcases last size' here with old | ⟨rfl, rfl⟩
        · exact (done slot s' there).2 w old
        · cases Option.some.inj ((vec_at read).symm.trans there); exact two
    · have past : states.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false] at run
      cases same run; exact ⟨done, by omega⟩

/-- **What the store has for Swift at the start.** -/
theorem swift_tables {states : alloc.vec.Vec image.HostState} {joins : Slice event.FlowId} {h : scalar.HostStore}
    (run : scalar.HostStore.tables states joins = ok h) {tables positions} (is : swiftTables h = some (tables, positions)) :
    Tabling states.val tables positions ∧ positions.length = states.val.length := by
  unfold scalar.HostStore.tables at run
  obtain ⟨⟨indices, swift⟩, build, run⟩ := bound run
  cases swift with
  | true =>
    obtain ⟨⟨a, b⟩, both, run⟩ := bound run
    cases same run
    cases is
    exact both_loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity])
      (fun _ _ _ => ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩) (by simp) both
  | false => cases same run; cases is

private theorem without_loop {v : alloc.vec.Vec image.FlowGeneratorState} :
    ∀ (n : Nat) {i : Usize}, v.val.length - i.val = n → scalar.swift.host_has_swift_loop v i = ok false →
      ∀ (j : Nat) g, i.val ≤ j → v.val[j]? = some g → ∀ w, g.kind ≠ .Swift w := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i left run j g low at' w is
    rw [scalar.swift.host_has_swift_loop] at run
    have fits := (List.getElem?_eq_some_iff.mp at').1
    have more : i < alloc.vec.Vec.len v := by simp; omega
    simp only [more, ite_true] at run
    obtain ⟨g', get, run⟩ := bound run
    obtain ⟨c, which, run⟩ := bound run
    cases c with
    | true => cases same run
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨k, step, run⟩ := bound run
      have next' := next step
      rcases Nat.lt_or_eq_of_le low with later | rfl
      · exact ih _ (by omega) rfl run j g (by omega) at' w is
      · obtain rfl := Option.some.inj ((vec_at get).symm.trans at')
        rw [is] at which; cases same which

private theorem none_loop {states : alloc.vec.Vec image.HostState} {joins : Slice event.FlowId} :
    ∀ (n : Nat) {i : Usize} {a b : alloc.vec.Vec stage_index.HostStageSlot} {swift : Bool},
      states.val.length - i.val = n → scalar.HostStore.tables_loop0 states joins a swift i = ok (b, false) →
      swift = false ∧ ∀ (j : Nat) s, i.val ≤ j → states.val[j]? = some s → scalar.swift.host_has_swift s = ok false := by
  intro n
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

/-- A store without the Swift tables has no host with a Swift pair. -/
theorem plain_tables {states : alloc.vec.Vec image.HostState} {joins : Slice event.FlowId} {h : scalar.HostStore}
    (run : scalar.HostStore.tables states joins = ok h) (off : swiftTables h = none) :
    ∀ s ∈ states.val, ∀ g ∈ s.generators.val, ∀ w, g.kind ≠ .Swift w := by
  unfold scalar.HostStore.tables at run
  obtain ⟨⟨indices, swift⟩, build, run⟩ := bound run
  cases swift with
  | true =>
    obtain ⟨⟨a, b⟩, both, run⟩ := bound run
    cases same run; cases off
  | false =>
    intro s mem g sender w
    obtain ⟨j, here⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨k, there⟩ := List.mem_iff_getElem?.mp sender
    have test := (none_loop _ rfl build).2 j s (by simp) here
    unfold scalar.swift.host_has_swift at test
    dsimp only at test
    split at test
    · cases same test
    · exact without_loop _ rfl test k g (by simp) there w

/-- The numbers of a pair from which `build_scale_table` computes its table. -/
def scaling (g : image.FlowGeneratorState) : Option (U64 × U64 × U64) := match g.kind with
  | .Swift q => some (q.min_cwnd_q16, q.max_cwnd_packets, q.flow_scale_ns)
  | _ => none

private theorem scaled_same {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} (one : g.kind = .Swift q)
    (two : g'.kind = .Swift q') (eq : scaling g = scaling g') : scaleOf q = scaleOf q' := by
  simp only [scaling, one, two, Option.some.injEq, Prod.mk.injEq] at eq
  obtain ⟨a, b, c⟩ := eq
  simp only [scaleOf, a, b, c]

private theorem places_same {l l' : List image.FlowGeneratorState} (eq : l'.map scaling = l.map scaling) :
    swiftPlaces l' = swiftPlaces l := by
  have size : l'.length = l.length := by simpa using congrArg List.length eq
  unfold swiftPlaces
  rw [size]
  refine List.filter_congr fun i _ => ?_
  have here := congrArg (·[i]?) eq
  simp only [List.getElem?_map] at here
  cases one : l[i]? <;> cases two : l'[i]? <;> rw [one, two] at here <;> simp only [Option.map_some, Option.map_none] at here
  · cases here
  · cases here
  · rename_i g g'
    have here := Option.some.inj here
    simp only [Option.any_some]
    unfold scaling at here
    cases kind : g.kind <;> cases kind' : g'.kind <;> rw [kind, kind'] at here <;> cases here

variable {x : scalar.TransitionState} {states0 : List image.HostState}

/-- **What the store of a run has for Swift.** `states` are the hosts of its first state. -/
structure SwiftStore (store : scalar.HostStore) (states : List image.HostState) : Prop where
  built : ∀ tables positions, swiftTables store = some (tables, positions) →
    Tabling states tables positions ∧ positions.length = states.length
  plain : swiftTables store = none → ∀ s ∈ states, ∀ g ∈ s.generators.val, ∀ w, g.kind ≠ .Swift w

/-- **The store that `TransitionState::new` returns.** -/
theorem new_store {im : image.SimulationImage} {mode : scalar.ObservationMode} {x : scalar.TransitionState}
    (run : scalar.TransitionState.new im mode = ok (.Ok x)) : SwiftStore x.hosts (states x.hosts) := by
  obtain ⟨copies, joins, index⟩ : ∃ copies joins, scalar.HostStore.tables copies joins = ok x.hosts := by
    unfold scalar.TransitionState.new at run
    obtain ⟨s, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨ledger, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨⟨r, a⟩, _, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨⟨r, b⟩, _, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨⟨r, d⟩, _, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨hostTable, _, run⟩ := bound run
    obtain ⟨store, index, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨r, y⟩, derive, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    cases same run
    obtain ⟨_, _, rfl, _⟩ := derived derive
    exact ⟨_, _, index⟩
  rw [(tables index).1]
  exact ⟨fun _ _ is => swift_tables index is, plain_tables index⟩

/-- **The lists of Swift pairs hold in each state** in which the store has the tables of the start and no
    sender changed `scaling`. -/
theorem placed_of {store : scalar.HostStore} (start : SwiftStore store states0)
    (kept : swiftTables x.hosts = swiftTables store)
    (fixed : (states x.hosts).map (·.generators.val.map scaling) = states0.map (·.generators.val.map scaling)) : Placed x := by
  intro slot s l host read
  have here := congrArg (·[slot.val]?) fixed
  simp only [List.getElem?_map, host, Option.map_some] at here
  obtain ⟨s0, there, eq⟩ := Option.map_eq_some_iff.mp here.symm
  rw [places_same eq.symm]
  have empty : swiftTables x.hosts = none → ([] : List Nat) = swiftPlaces s0.generators.val := by
    intro off
    refine (List.filter_eq_nil_iff.mpr fun i _ => ?_).symm
    cases at' : s0.generators.val[i]? with
    | none => simp
    | some g =>
      have := start.plain (kept ▸ off) s0 (List.mem_of_getElem? there) g (List.mem_of_getElem? at')
      cases kind : g.kind <;> simp [kind] at this ⊢
  cases store' : x.hosts with
  | TableSwift t =>
    rw [store'] at kept read
    obtain ⟨built, whole⟩ := start.built _ _ kept.symm
    simp only [scalar.HostStore.swift_positions] at read
    split at read
    · obtain ⟨v, get, read⟩ := bound read
      cases same read
      rw [← places_built ((built _ _ there).2 v (vec_at get))]
      simp [alloc.vec.Vec.deref]
    · rename_i past
      have inside := (List.getElem?_eq_some_iff.mp there).1
      rw [← whole] at inside
      exact absurd (by simpa using inside) past
  | LocalSwift t =>
    rw [store'] at kept read
    obtain ⟨built, whole⟩ := start.built _ _ kept.symm
    have inside := (List.getElem?_eq_some_iff.mp there).1
    have first : slot.val = 0 := by rw [← whole] at inside; simpa using inside
    simp only [scalar.HostStore.swift_positions, show slot = 0#usize from UScalar.eq_of_val_eq first, ite_true] at read
    cases same read
    rw [← places_built ((built _ _ there).2 t.positions (by simp [first]))]
    simp [alloc.vec.Vec.deref]
  | Empty | Local _ | Table _ =>
    rw [store'] at read empty
    cases same read
    exact empty rfl

/-- **The delay tables hold in each such state.** -/
theorem scaled_of {store : scalar.HostStore} (start : SwiftStore store states0)
    (kept : swiftTables x.hosts = swiftTables store)
    (fixed : (states x.hosts).map (·.generators.val.map scaling) = states0.map (·.generators.val.map scaling)) : Scaled x := by
  intro slot p s g q t host at' kind read
  have here := congrArg (·[slot.val]?) fixed
  simp only [List.getElem?_map, host, Option.map_some] at here
  obtain ⟨s0, there, eq⟩ := Option.map_eq_some_iff.mp here.symm
  have here := congrArg (·[p.val]?) eq
  simp only [List.getElem?_map, at', Option.map_some] at here
  obtain ⟨g0, there', eq'⟩ := Option.map_eq_some_iff.mp here
  obtain ⟨q0, kind0⟩ : ∃ q0, g0.kind = .Swift q0 := by
    cases k : g0.kind <;> simp [scaling, k, kind] at eq' ⊢
  -- The entry of the pair, in the table of its host.
  have entry : ∀ {v : alloc.vec.Vec (Option swift.SwiftScaleTable)}, scalar.swift.build_host_swift_tables s0 = ok v →
      (do
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option swift.SwiftScaleTable))
          (alloc.vec.Vec.deref v) p
        match o with
        | none => ok none
        | some o1 => match o1 with
          | none => ok none
          | some _ => ok o1) = ok (some t) → scaleOf q = ok t := by
    intro v built read
    obtain ⟨o, look, read⟩ := bound read
    have look : v.val[p.val]? = o := by
      simp only [core.slice.Slice.get, core.slice.index.Usize.get] at look
      rw [← same look]; simp [alloc.vec.Vec.deref]
    cases o with
    | none => cases same read
    | some o => cases o with
      | none => cases same read
      | some table =>
        cases same read
        rw [scaled_same kind kind0 eq'.symm]
        exact scales_built built there' kind0 look
  cases store' : x.hosts with
  | TableSwift w =>
    rw [store'] at kept read
    obtain ⟨built, _⟩ := start.built _ _ kept.symm
    simp only [scalar.HostStore.swift_table] at read
    split at read
    · obtain ⟨v, get, read⟩ := bound read
      exact entry ((built _ _ there).1 v (vec_at get)) read
    · cases same read
  | LocalSwift w =>
    rw [store'] at kept read
    obtain ⟨built, whole⟩ := start.built _ _ kept.symm
    have inside := (List.getElem?_eq_some_iff.mp there).1
    have first : slot.val = 0 := by rw [← whole] at inside; simpa using inside
    simp only [scalar.HostStore.swift_table, show slot = 0#usize from UScalar.eq_of_val_eq first, ite_true] at read
    exact entry ((built _ _ there).1 w.tables (by simp [first])) read
  | Empty | Local _ | Table _ => rw [store'] at read; cases same read

end DispatchProof.Start
