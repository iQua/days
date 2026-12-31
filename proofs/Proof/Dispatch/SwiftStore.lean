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
  /-- The same extracted construction supplies Swift and Falcon senders. -/
  table : ∀ {slot p : Usize} {h : image.HostState} {g : image.FlowGeneratorState}
    {t : swift.SwiftScaleTable}, hosts[slot.val]? = some h → h.generators.val[p.val]? = some g →
      scalar.HostStore.swift_table store slot p = ok (some t) → scalar.swift.sender_table h g = ok (some t)

private theorem swift_scale {s : image.HostState} {g : image.FlowGeneratorState}
    {q : image.SwiftGenerator} {t : swift.SwiftScaleTable} (kind : g.kind = .Swift q)
    (run : scalar.swift.sender_table s g = ok (some t)) : scaleOf q = ok t := by
  simp only [scalar.swift.sender_table, scalar.swift.control, kind, bind_ok] at run
  obtain ⟨most, one, run⟩ := bound run
  obtain ⟨built, two, run⟩ := bound run
  cases Option.some.inj (same run)
  simp only [scaleOf, one, bind_ok, two]

theorem Lists.scales {hosts : List image.HostState} {store : scalar.HostStore} (lists : Lists hosts store)
    {slot p : Usize} {h : image.HostState} {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    {t : swift.SwiftScaleTable} (host : hosts[slot.val]? = some h) (at' : h.generators.val[p.val]? = some g)
    (kind : g.kind = .Swift q) (read : scalar.HostStore.swift_table store slot p = ok (some t)) :
    scaleOf q = ok t := swift_scale kind (lists.table host at' read)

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
  table host at' read := lists.table host at' (same_answers form _ _ ▸ read)

/-- The answers depend on the generators and the Falcon senders of the hosts. -/
theorem Lists.copied {hosts copies : List image.HostState} {store : scalar.HostStore} (lists : Lists copies store)
    (senders : hosts.map (·.generators) = copies.map (·.generators))
    (ends : hosts.map (·.swift_receivers) = copies.map (·.swift_receivers)) : Lists hosts store := by
  have here {slot : Nat} {h : image.HostState} (at' : hosts[slot]? = some h) : ∃ c, copies[slot]? = some c ∧ c.generators = h.generators := by
    have eq := congrArg (·[slot]?) senders
    simp only [List.getElem?_map, at', Option.map_some] at eq
    exact Option.map_eq_some_iff.mp eq.symm
  refine ⟨fun {slot p h g t} host at' read => ?_⟩
  obtain ⟨c, there, eq⟩ := here host
  have same := congrArg (·[slot.val]?) ends
  simp only [List.getElem?_map, host, there, Option.map_some, Option.some.injEq] at same
  simpa only [scalar.swift.sender_table, scalar.swift.control, image.HostState.falcon, same]
    using lists.table there (eq ▸ at') read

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

private theorem scales_loop {s : image.HostState} :
    ∀ (n : Nat) {i : Usize} {a b : alloc.vec.Vec (Option swift.SwiftScaleTable)},
    s.generators.val.length - i.val = n → a.val.length = i.val →
    (∀ (p : Nat) g t, s.generators.val[p]? = some g → a.val[p]? = some (some t) →
      scalar.swift.sender_table s g = ok (some t)) →
    scalar.swift.build_host_swift_tables_loop s.egress_link s.queue s.in_service s.tx_ready_pending s.generators
      s.stages s.tcp_receivers s.roce_receivers s.roce_selective s.swift_receivers s.pfc s.next_origin_seq
      s.next_payload_seq s.sourced_packets s.departed_packets s.received_packets a i = ok b →
    ∀ (p : Nat) g t, s.generators.val[p]? = some g → b.val[p]? = some (some t) →
      scalar.swift.sender_table s g = ok (some t) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i a b left size done run
    rw [scalar.swift.build_host_swift_tables_loop] at run
    by_cases more : i < alloc.vec.Vec.len s.generators
    · have inside : i.val < s.generators.val.length := by simpa using more
      simp only [more, ite_true] at run
      obtain ⟨g, get, run⟩ := bound run
      obtain ⟨o, table, run⟩ := bound run
      obtain ⟨a', push, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have at' := next step
      have grown := pushed push
      refine ih _ (by omega) rfl (by rw [grown]; simp; omega) (fun p g' t there entry => ?_) run
      rw [grown, List.getElem?_append] at entry
      split at entry
      · exact done p g' t there entry
      · obtain rfl : p = i.val := by
          have := (List.getElem?_eq_some_iff.mp entry).1; simp at this; omega
        obtain rfl := Option.some.inj ((vec_at get).symm.trans there)
        obtain rfl : o = some t := by simpa [size] using entry
        exact table
    · simp only [more, ite_false] at run
      cases same run; exact done

theorem table_built {s : image.HostState} {v : alloc.vec.Vec (Option swift.SwiftScaleTable)}
    (run : scalar.swift.build_host_swift_tables s = ok v) {p : Nat} {g : image.FlowGeneratorState}
    {t : swift.SwiftScaleTable} (at' : s.generators.val[p]? = some g) (entry : v.val[p]? = some (some t)) :
    scalar.swift.sender_table s g = ok (some t) := by
  unfold scalar.swift.build_host_swift_tables at run
  exact scales_loop (s := s) _ rfl (by simp [alloc.vec.Vec.with_capacity])
    (by simp [alloc.vec.Vec.with_capacity]) run p g t at' entry

/-- **The delay table of each Swift pair of a host.** -/
theorem scales_built {s : image.HostState} {v : alloc.vec.Vec (Option swift.SwiftScaleTable)}
    (run : scalar.swift.build_host_swift_tables s = ok v) {p : Nat} {g : image.FlowGeneratorState}
    {q : image.SwiftGenerator} {t : swift.SwiftScaleTable} (at' : s.generators.val[p]? = some g) (kind : g.kind = .Swift q)
    (entry : v.val[p]? = some (some t)) : scaleOf q = ok t := by
  exact swift_scale kind (table_built run at' entry)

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
  | false => cases same run; exact ⟨fun _ _ read => by cases same read⟩
  | true =>
  obtain ⟨tables, build, run⟩ := bound run
  cases same run
  have built := tables_loop _ rfl (by simp [alloc.vec.Vec.with_capacity])
    (fun _ _ _ _ none' => by simp [alloc.vec.Vec.with_capacity] at none') build
  refine ⟨fun {slot p h g t'} host at' read => ?_⟩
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
        exact table_built (built _ _ v host (vec_at get)) at' look
  · cases same read

end DispatchProof.HostArm
