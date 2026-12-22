import Proof.Dispatch.HostState

/-! # The host table of a Scalar run

A Scalar run keeps its hosts in a table. A run with Swift adds two lists that no call writes.
`tableOf` reads the table of both forms, and `retable` replaces it. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime SwitchArm
open HostArm (states indices tabled)
open Completion (bound same)

/-- The table of the hosts, if the store has one. -/
def tableOf : scalar.HostStore → Option scalar.HostTables
  | .Table t => some t
  | .TableSwift s => some s.tables
  | _ => none

/-- The store with another table. The lists of the Swift pairs stay. -/
def retable (store : scalar.HostStore) (t : scalar.HostTables) : scalar.HostStore :=
  match store with
  | .TableSwift s => .TableSwift { s with tables := t }
  | _ => .Table t

/-- A run keeps its hosts in a table, because no call changes the form of the store. -/
theorem has_table {store : scalar.HostStore} (is : (tabled store).1 = true) : ∃ t, tableOf store = some t := by
  cases store <;> first | exact ⟨_, rfl⟩ | cases is

@[simp] theorem tableOf_retable (store : scalar.HostStore) (t : scalar.HostTables) :
    tableOf (retable store t) = some t := by cases store <;> rfl

@[simp] theorem retable_retable (store : scalar.HostStore) (t u : scalar.HostTables) :
    retable (retable store t) u = retable store u := by cases store <;> rfl

theorem retable_self {store : scalar.HostStore} {t : scalar.HostTables} (table : tableOf store = some t) :
    retable store t = store := by cases store <;> cases table <;> rfl

theorem table_states {store : scalar.HostStore} {t : scalar.HostTables} (table : tableOf store = some t) :
    states store = t.states.val := by cases store <;> cases table <;> rfl

theorem table_indices {store : scalar.HostStore} {t : scalar.HostTables} (table : tableOf store = some t) :
    indices store = t.indices.val := by cases store <;> cases table <;> rfl

@[simp] theorem states_retable (store : scalar.HostStore) (t : scalar.HostTables) :
    states (retable store t) = t.states.val := table_states (tableOf_retable store t)

@[simp] theorem indices_retable (store : scalar.HostStore) (t : scalar.HostTables) :
    indices (retable store t) = t.indices.val := table_indices (tableOf_retable store t)

theorem tabled_retable {store : scalar.HostStore} {t u : scalar.HostTables} (table : tableOf store = some t) :
    tabled (retable store u) = tabled store := by cases store <;> cases table <;> rfl

/-- A call that writes hosts of the table changes neither the stage indices nor the form. -/
theorem layout_retable {store : scalar.HostStore} {t : scalar.HostTables} (table : tableOf store = some t)
    {hosts : alloc.vec.Vec image.HostState} :
    HostArm.layout (retable store { t with states := hosts }) = HostArm.layout store := by
  cases store <;> cases table <;> rfl

private theorem unwritten {T : Type} {is js : alloc.vec.Vec T} {k : Nat} {i : T}
    (put : js.val = is.val.set k i) (at' : is.val[k]? = some i) : js = is := by
  apply alloc.vec.Vec.ext
  obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp at'
  rw [put, ← eq, List.set_getElem_self]

/-- **`HostStore::entry_mut` lends one host of the table.** Storing it changes that host only. -/
theorem table_entry {store : scalar.HostStore} {t : scalar.HostTables} (table : tableOf store = some t) {slot : Usize}
    {h : image.HostState} {i : stage_index.HostStageSlot}
    {back : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore}
    (read : scalar.HostStore.entry_mut store slot = ok (some (h, i), back)) :
    t.states.val[slot.val]? = some h ∧ t.indices.val[slot.val]? = some i ∧
      back (some (h, i)) = store ∧ ∀ h', ∃ states, back (some (h', i)) = retable store { t with states := states } ∧
        states.val = t.states.val.set slot.val h' := by
  cases store <;> simp only [tableOf, reduceCtorEq, Option.some.injEq] at table <;> subst table <;>
    simp only [scalar.HostStore.entry_mut, scalar.HostStore.swift_entry_mut] at read
  all_goals
    split at read
    case isFalse => simp at read
    split at read
    case isFalse => simp at read
    obtain ⟨⟨a, putA⟩, readA, read⟩ := bound read
    obtain ⟨⟨b, putB⟩, readB, read⟩ := bound read
    cases same read
    obtain ⟨atA, writeA⟩ := taken readA
    obtain ⟨atB, writeB⟩ := taken readB
    refine ⟨atA, atB, ?_, fun h' => ⟨putA h', ?_, writeA h'⟩⟩
    · simp only [unwritten (writeA _) atA, unwritten (writeB _) atB]
    · simp only [retable, unwritten (writeB _) atB]

/-- **`host_state` reads the host of the node**, from any shape of the store. -/
theorem HostArm.host_seen {x : scalar.TransitionState} {node : image.NodeDescriptor} {s : image.HostState} (whole : x.local_node = none)
    (host : (states x.hosts)[node.state_slot.val]? = some s) {r : core.result.Result image.HostState scalar.ExecutionError}
    (run : scalar.TransitionState.host_state x node = ok r) : r = .Ok s := by
  unfold scalar.TransitionState.host_state at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  rw [← at'] at host
  generalize UScalar.cast .Usize node.state_slot = slot at run host
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨o, read, run⟩ := bound run
  have eq : o = some s := by
    cases store : x.hosts <;> rw [store] at read host <;>
      simp only [scalar.HostStore.state, states] at read host
    · simp at host
    · split at read
      · rename_i zero; subst zero; cases same read; simpa using host
      · rename_i more
        have : slot.val ≠ 0 := fun zero => more (UScalar.eq_of_val_eq zero)
        obtain ⟨k, eq⟩ := Nat.exists_eq_succ_of_ne_zero this
        rw [eq] at host; simp at host
    · simp only [core.slice.Slice.get, core.slice.index.Usize.get] at read
      rw [← same read, ← host]; simp [alloc.vec.Vec.deref]
    · split at read
      · rename_i zero; subst zero; cases same read; simpa using host
      · rename_i more
        have : slot.val ≠ 0 := fun zero => more (UScalar.eq_of_val_eq zero)
        obtain ⟨k, eq⟩ := Nat.exists_eq_succ_of_ne_zero this
        rw [eq] at host; simp at host
    · simp only [core.slice.Slice.get, core.slice.index.Usize.get] at read
      rw [← same read, ← host]; simp [alloc.vec.Vec.deref]
  subst eq
  exact (same run).symm

end DispatchProof
