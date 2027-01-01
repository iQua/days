import Proof.Dispatch.PortCompletion

/-! # Writing one queue of a switch

The counters belong to the node. The scheduler, byte debit, class order
and the visible parts of the side tables belong to a particular link. -/

namespace DispatchProof.SwitchArm.Kept

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model Completion

/-- Write a successful single-counter update back to its vector. -/
def writeByte (old : Option (alloc.vec.Vec U64)) (i : Nat) (atPort : Option (alloc.vec.Vec U64)) :
    Option (alloc.vec.Vec U64) :=
  match old, atPort.bind (fun v => v.val[0]?) with
  | some v, some b => some (alloc.vec.Vec.from (v.val.set i b) (by simpa using v.property))
  | _, _ => old

theorem writeByte_same (bs : Option (alloc.vec.Vec U64)) (i : Nat) :
    writeByte bs i (byteAt bs i) = bs := by
  cases bs with
  | none => rfl
  | some v =>
    simp only [byteAt, Option.bind_some]
    cases read : v.val[i]? with
    | none => rfl
    | some b =>
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp read
      simp [writeByte, oneByte, List.set_getElem_self h]

theorem writeByte_other (bs part : Option (alloc.vec.Vec U64)) {i j : Nat} (ne : i ≠ j) :
    byteAt (writeByte bs i part) j = byteAt bs j := by
  unfold writeByte
  split
  · simp [byteAt, List.getElem?_set_ne ne]
  · rfl

theorem writeByte_set {v v' : alloc.vec.Vec U64} {i : Nat} {b : U64}
    (eq : v'.val = v.val.set i b) :
    writeByte (some v) i (some (oneByte b)) = some v' := by
  simp [writeByte, oneByte, ← eq]

/-- Return the edited local state to the parent switch. -/
def install (k : Kept) (i : Nat) (part : Kept) : Kept :=
  { k with
    queues := match part.queues with | [q] => k.queues.set i q | _ => k.queues
    arrived := part.arrived, dropped := part.dropped
    bytes := writeByte k.bytes i part.bytes
    order := if i = 0 then part.order else k.order
    records := if i = 0 then part.records else k.records
    options := if i = 0 then part.options else k.options
    more := match i with
      | 0 => k.more
      | j + 1 => k.more.set j ⟨part.order, part.records, part.options⟩ }

theorem info_install (k part : Kept) {i : Nat} (within : i ≤ k.more.length) :
    (k.install i part).info i = ⟨part.order, part.records, part.options⟩ := by
  cases i with
  | zero => rfl
  | succ j => simp only [info, install, List.getElem?_set_self (show j < k.more.length from within), Option.getD_some]

theorem info_other (k part : Kept) {i j : Nat} (ne : i ≠ j) :
    (k.install i part).info j = k.info j := by
  cases i <;> cases j
  · exact absurd rfl ne
  · rfl
  · rfl
  · simp only [info, install, List.getElem?_set_ne (Nat.succ_ne_succ_iff.mp ne)]

theorem focus_other (k part : Kept) {i j : Nat} (ne : i ≠ j) :
    (k.install i part).focus j = { k.focus j with arrived := part.arrived, dropped := part.dropped } := by
  simp only [focus, info_other _ _ ne]
  simp only [install, writeByte_other _ _ ne]
  split <;> simp [List.getElem?_set_ne ne]

theorem focus_install {k part : Kept} {i : Nat} {q : image.SwitchQueueState}
    (within : i ≤ k.more.length) (at_i : i < k.queues.length) (one : part.queues = [q])
    (bytes : byteAt (writeByte k.bytes i part.bytes) i = part.bytes)
    (net : part.net = k.net) (physical : part.physical = k.physical) (localOnly : part.more = []) :
    (k.install i part).focus i = part := by
  simp only [focus, info_install _ _ within]
  simp only [install, one, List.getElem?_set_self at_i, Option.toList_some,
    bytes, ← net, ← physical, ← localOnly]
  rw [← one]

/-- The head uses the direct fields and the remaining links live in `more`. -/
theorem ext_info {k n : Kept} (physical : n.physical = k.physical) (queues : n.queues = k.queues)
    (arrived : n.arrived = k.arrived) (dropped : n.dropped = k.dropped)
    (bytes : n.bytes = k.bytes) (net : n.net = k.net) (size : n.more.length = k.more.length)
    (fields : ∀ j, j ≤ k.more.length → n.info j = k.info j) : n = k := by
  have head := fields 0 (Nat.zero_le _)
  simp only [info, PortInfo.mk.injEq] at head
  have more : n.more = k.more := by
    apply List.ext_getElem size
    intro i hn hk
    have eq := fields (i+1) hk
    simp only [info, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hk, Option.getD_some] at eq
    exact eq
  obtain ⟨order, records, options⟩ := head
  cases k; cases n
  simp_all only [Kept.mk.injEq, true_and]

end DispatchProof.SwitchArm.Kept

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model Completion

variable {bits : SentBits} {bytes bytes' : Slice (alloc.vec.Vec U64)}
  {orders orders' : Option scalar.PfcClassOrders} {net : image.SimulationImage}
  {slot i : Nat} {s u : image.SwitchState} {q q' : image.SwitchQueueState}

/-- Putting a focused port back in a one-port row is just the old update. -/
def putPort (r : Row Kept) (i : Nat) (part : Kept) : Kept :=
  match r.layout with
  | none => part
  | some _ => r.rest.install i part

theorem putPort_one {r : Row Kept} (one : r.layout = none) (j : Nat) (part : Kept) :
    putPort r j part = part := by simp [putPort, one]

theorem info_bound (found : s.queues.val[i]? = some q) :
    i ≤ (row bits bytes orders net slot s).rest.more.length := by
  have := (List.getElem?_eq_some_iff.mp found).1
  simp only [row, List.length_mapIdx, List.length_tail]
  omega

/-- When the descriptor owns multiple links, the Rust write replaces the
    scheduler and the visible tables of exactly the port that changed. -/
theorem row_install {part : Kept} (found : s.queues.val[i]? = some q)
    (next : u.queues.val[i]? = some q') (many : (row bits bytes orders net slot s).layout ≠ none)
    (physical : u.physical_switch = s.physical_switch)
    (queues : u.queues.val.map erase = (s.queues.val.map erase).set i (erase q'))
    (arrived : u.arrived_packets = part.arrived) (dropped : u.dropped_packets = part.dropped)
    (counters : bytes'.val[slot]? = Kept.writeByte bytes.val[slot]? i part.bytes)
    (own : part.queues = [erase q'])
    (localInfo : portInfo orders' slot (replies u) i q' = ⟨part.order, part.records, part.options⟩)
    (other : ∀ j, i ≠ j → ∀ p v, s.queues.val[j]? = some p → u.queues.val[j]? = some v →
      portInfo orders' slot (replies u) j v = portInfo orders slot (replies s) j p) :
    (row bits bytes' orders' net slot u).rest = putPort (row bits bytes orders net slot s) i part := by
  have size : u.queues.val.length = s.queues.val.length := by
    simpa using congrArg List.length queues
  simp only [putPort, Row.layout_some many]
  refine Kept.ext_info physical ?_ arrived dropped counters rfl ?_ ?_
  · simp only [Kept.install, own]
    exact queues
  · cases i <;> simp [Kept.install, row, size]
  · intro j h
    by_cases eq : i = j
    · subst j
      rw [Kept.info_install _ _ (info_bound found), info_at next, localInfo]
    · rw [Kept.info_other _ _ eq]
      have bound := (List.getElem?_eq_some_iff.mp found).1
      have limit : ((row bits bytes orders net slot s).rest.install i part).more.length =
          s.queues.val.length - 1 := by cases i <;> simp [row, Kept.install]
      rw [limit] at h
      have h1 : j < s.queues.val.length := by omega
      have h2 : j < u.queues.val.length := by omega
      rw [info_at (List.getElem?_eq_getElem h2), info_at (List.getElem?_eq_getElem h1)]
      exact other _ eq _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)

/-- A write edits one queue and preserves the number of slots. -/
theorem layout_write {r v : Row Kept} {p : PortRow} (queues : v.ports = r.ports.set i p) :
    v.layout = none ↔ r.layout = none := by
  simp only [Row.layout_length, queues, List.length_set]

theorem putPort_other {r v : Row Kept} {p : PortRow} {part : Kept} {j : Nat}
    (active : i < r.ports.length) (written : v.ports = r.ports.set i p)
    (kept : v.rest = putPort r i part) (here : j < r.ports.length) (ne : i ≠ j) :
    atPort v j = { atPort r j with arrived := part.arrived, dropped := part.dropped } := by
  have many : r.layout ≠ none := fun h => by have := (Row.layout_length r).mp h; omega
  simp only [atPort, Row.layout_some many, Row.layout_some (mt (layout_write written).mp many), kept,
    putPort, Kept.focus_other _ _ ne]

end DispatchProof.SwitchArm
