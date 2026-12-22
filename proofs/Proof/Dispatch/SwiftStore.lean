import Proof.Dispatch.HostState

/-! # The two Swift tables of the host store

`HostStore::tables` computes two tables once, before the run, if a host uses Swift: the places of
the Swift pairs of each host, and the delay table of each pair. `Lists` says what the store then
answers (`built_lists`). No call writes the tables, so it holds in each state (`Lists.same`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

/-- The places of the Swift pairs among the senders of a host. -/
def swiftPlaces (l : List image.FlowGeneratorState) : List Nat :=
  (List.range l.length).filter fun i => (l[i]?).any fun g => match g.kind with
    | .Swift _ => true
    | _ => false

/-- The table of the delay targets of a pair, for each window. It is a function of three
    numbers of the pair that no call changes. -/
def scaleOf (q : image.SwiftGenerator) : Result swift.SwiftScaleTable := do
  let most ← q.max_cwnd_packets * swift.SWIFT_Q16
  swift.build_scale_table q.min_cwnd_q16 most q.flow_scale_ns

/-- **What a store answers about the Swift pairs of these hosts.** -/
structure Lists (hosts : List image.HostState) (store : scalar.HostStore) : Prop where
  /-- The list of a host has the places of its Swift pairs, in order. -/
  places : ∀ {slot : Usize} {h : image.HostState} {l : Slice Usize}, hosts[slot.val]? = some h →
    scalar.HostStore.swift_positions store slot = ok l → l.val.map UScalar.val = swiftPlaces h.generators.val
  /-- The delay table of a pair is computed from the configuration of the pair. -/
  scales : ∀ {slot p : Usize} {h : image.HostState} {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    {t : swift.SwiftScaleTable}, hosts[slot.val]? = some h → h.generators.val[p.val]? = some g →
      g.kind = .Swift q → scalar.HostStore.swift_table store slot p = ok (some t) → scaleOf q = ok t

private theorem same_answers {a b : scalar.HostStore} (form : tabled a = tabled b) (slot : Usize) :
    scalar.HostStore.swift_positions a slot = scalar.HostStore.swift_positions b slot ∧
      ∀ p, scalar.HostStore.swift_table a slot p = scalar.HostStore.swift_table b slot p := by
  have eq {T : Type} {v w : alloc.vec.Vec T} (same : v.val = w.val) : v = w := by apply alloc.vec.Vec.ext; exact same
  cases a <;> cases b <;>
    simp only [tabled, swiftTables, Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true, reduceCtorEq, and_false, false_and] at form <;>
    first
    | exact ⟨rfl, fun _ => rfl⟩
    | (simp only [scalar.HostStore.swift_positions, scalar.HostStore.swift_table, form.2.1, form.2.2]
       exact ⟨trivial, fun _ => trivial⟩)
    | (simp only [scalar.HostStore.swift_positions, scalar.HostStore.swift_table, eq form.2.1, eq form.2.2]
       exact ⟨trivial, fun _ => trivial⟩)

/-- **No call writes the tables**, so the answers stay. -/
theorem Lists.same {hosts : List image.HostState} {a b : scalar.HostStore} (lists : Lists hosts a) (form : tabled b = tabled a) :
    Lists hosts b where
  places host read := lists.places host ((same_answers form _).1 ▸ read)
  scales host at' kind read := lists.scales host at' kind ((same_answers form _).2 _ ▸ read)

/-- The answers depend on the senders of the hosts alone. -/
theorem Lists.copied {hosts copies : List image.HostState} {store : scalar.HostStore} (lists : Lists copies store)
    (senders : hosts.map (·.generators) = copies.map (·.generators)) : Lists hosts store := by
  have here {slot : Nat} {h : image.HostState} (at' : hosts[slot]? = some h) : ∃ c, copies[slot]? = some c ∧ c.generators = h.generators := by
    have eq := congrArg (·[slot]?) senders
    simp only [List.getElem?_map, at', Option.map_some] at eq
    exact Option.map_eq_some_iff.mp eq.symm
  constructor
  · intro slot h l host read
    obtain ⟨c, there, eq⟩ := here host
    exact eq ▸ lists.places there read
  · intro slot p h g q t host at' kind read
    obtain ⟨c, there, eq⟩ := here host
    exact lists.scales there (eq ▸ at') kind read

/-! ## The tables at the start -/

private theorem vec_at {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a) : v.val[i.val]? = some a := by
  by_cases h : i.val < v.val.length
  · rw [StoreProof.vindex v i h] at run; cases same run; exact List.getElem?_eq_getElem h
  · simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
      List.getElem?_eq_none (Nat.not_lt.mp h)] at run

private theorem next {i j : Usize} (run : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have := UScalar.add_equiv i 1#usize; rw [run] at this; simpa using this.2.1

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

/-- **The tables that `HostStore::tables` computes are right.** -/
theorem built_lists {states : alloc.vec.Vec image.HostState} {joins : Slice event.FlowId} {store : scalar.HostStore}
    (run : scalar.HostStore.tables states joins = ok store) : Lists states.val store := by
  have form : (∃ t, store = .Table t) ∨ ∃ t, store = .TableSwift t := by
    unfold scalar.HostStore.tables at run
    obtain ⟨⟨_, swift⟩, _, run⟩ := bound run
    cases swift with
    | true => obtain ⟨⟨_, _⟩, _, run⟩ := bound run; cases same run; exact .inr ⟨_, rfl⟩
    | false => cases same run; exact .inl ⟨_, rfl⟩
  rcases form with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨fun {slot h l} host read => ?_, fun _ _ _ read => by cases same read⟩
    cases same read
    refine (List.filter_eq_nil_iff.mpr fun i _ => ?_).symm
    cases at' : h.generators.val[i]? with
    | none => simp
    | some g =>
      have := plain_tables run rfl h (List.mem_of_getElem? host) g (List.mem_of_getElem? at')
      cases kind : g.kind <;> simp [kind] at this ⊢
  · obtain ⟨built, whole⟩ := swift_tables run rfl
    constructor
    · intro slot h l host read
      simp only [scalar.HostStore.swift_positions] at read
      split at read
      · obtain ⟨v, get, read⟩ := bound read
        cases same read
        rw [← places_built ((built _ _ host).2 v (vec_at get))]
        simp [alloc.vec.Vec.deref]
      · rename_i past
        have inside := (List.getElem?_eq_some_iff.mp host).1
        rw [← whole] at inside
        exact absurd (by simpa using inside) past
    · intro slot p h g q t' host at' kind read
      simp only [scalar.HostStore.swift_table] at read
      split at read
      · obtain ⟨v, get, read⟩ := bound read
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
            exact scales_built ((built _ _ host).1 v (vec_at get)) at' kind look
      · cases same read

end DispatchProof.HostArm
