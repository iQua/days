import Proof.Dispatch.HostState

/-! # The Swift tables of the host store

`HostStore::tables` computes the delay table of each Swift pair once, before the run. `Lists` says what the store then
answers (`built_lists`). No call writes the tables, so it holds in each state (`Lists.same`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

/-- The table of the delay targets of a pair, for each window. It is a function of three
    numbers of the pair that no call changes. -/
def scaleOf (q : image.SwiftGenerator) : Result swift.SwiftScaleTable := do
  let most ← q.max_cwnd_packets * swift.SWIFT_Q16
  swift.build_scale_table q.min_cwnd_q16 most q.flow_scale_ns

/-- **What a store answers about the Swift pairs of these hosts.** -/
structure Lists (hosts : List image.HostState) (store : scalar.HostStore) : Prop where
  /-- The delay table of a pair is computed from the configuration of the pair. -/
  scales : ∀ {slot p : Usize} {h : image.HostState} {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    {t : swift.SwiftScaleTable}, hosts[slot.val]? = some h → h.generators.val[p.val]? = some g →
      g.kind = .Swift q → scalar.HostStore.swift_table store slot p = ok (some t) → scaleOf q = ok t

private theorem same_answers {a b : scalar.HostStore} (form : tabled a = tabled b) (slot p : Usize) :
    scalar.HostStore.swift_table a slot p = scalar.HostStore.swift_table b slot p := by
  have eq {T : Type} {v w : alloc.vec.Vec T} (same : v.val = w.val) : v = w := by apply alloc.vec.Vec.ext; exact same
  cases a <;> cases b <;>
    simp only [tabled, swiftTables, Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true, reduceCtorEq, and_false] at form <;>
    first
    | rfl
    | exact form.1.elim
    | rw [scalar.HostStore.swift_table, scalar.HostStore.swift_table, eq form.2]
    | simp only [scalar.HostStore.swift_table, form.2]

/-- **No call writes the tables**, so the answers stay. -/
theorem Lists.same {hosts : List image.HostState} {a b : scalar.HostStore} (lists : Lists hosts a) (form : tabled b = tabled a) :
    Lists hosts b where
  scales host at' kind read := lists.scales host at' kind (same_answers form _ _ ▸ read)

/-- The answers depend on the senders of the hosts alone. -/
theorem Lists.copied {hosts copies : List image.HostState} {store : scalar.HostStore} (lists : Lists copies store)
    (senders : hosts.map (·.generators) = copies.map (·.generators)) : Lists hosts store := by
  have here {slot : Nat} {h : image.HostState} (at' : hosts[slot]? = some h) : ∃ c, copies[slot]? = some c ∧ c.generators = h.generators := by
    have eq := congrArg (·[slot]?) senders
    simp only [List.getElem?_map, at', Option.map_some] at eq
    exact Option.map_eq_some_iff.mp eq.symm
  refine ⟨fun {slot p h g q t} host at' kind read => ?_⟩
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
def Tabling (states : List image.HostState) (tables : List (alloc.vec.Vec (Option swift.SwiftScaleTable))) : Prop :=
  ∀ (slot : Nat) s v, states[slot]? = some s → tables[slot]? = some v → scalar.swift.build_host_swift_tables s = ok v

private theorem tables_loop {states : alloc.vec.Vec image.HostState} :
    ∀ (n : Nat) {i : Usize} {a a' : alloc.vec.Vec (alloc.vec.Vec (Option swift.SwiftScaleTable))},
      states.val.length - i.val = n → a.val.length = i.val → Tabling states.val a.val →
      scalar.HostStore.tables_loop1 states a i = ok a' → Tabling states.val a'.val := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a a' left size done run
    rw [scalar.HostStore.tables_loop1] at run
    by_cases more : i < alloc.vec.Vec.len states
    · have inside : i.val < states.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨s, read, run⟩ := bound run
      obtain ⟨v, one, run⟩ := bound run
      obtain ⟨a1, push, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      have grown := pushed push
      refine ih _ (by omega) rfl (by rw [grown]; simp; omega) (fun slot s' w there here => ?_) run
      rw [grown, List.getElem?_append] at here
      split at here
      · exact done slot s' w there here
      · obtain rfl : slot = i.val := by
          have := (List.getElem?_eq_some_iff.mp here).1; simp at this; omega
        obtain rfl : v = w := by simpa [size] using here
        cases Option.some.inj ((vec_at read).symm.trans there); exact one
    · simp only [more, ite_false] at run
      cases same run; exact done

/-- **The tables that `HostStore::tables` computes are right.** -/
theorem built_lists {states : alloc.vec.Vec image.HostState} {joins : Slice event.FlowId} {store : scalar.HostStore}
    (run : scalar.HostStore.tables states joins = ok store) : Lists states.val store := by
  unfold scalar.HostStore.tables at run
  obtain ⟨⟨_, swift⟩, _, run⟩ := bound run
  cases swift with
  | false => cases same run; exact ⟨fun _ _ _ read => by cases same read⟩
  | true =>
  obtain ⟨tables, build, run⟩ := bound run
  cases same run
  have built := tables_loop _ rfl (by simp [alloc.vec.Vec.with_capacity])
    (fun _ _ _ _ none' => by simp [alloc.vec.Vec.with_capacity] at none') build
  refine ⟨fun {slot p h g q t'} host at' kind read => ?_⟩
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
        exact scales_built (built _ _ v host (vec_at get)) at' kind look
  · cases same read

end DispatchProof.HostArm
