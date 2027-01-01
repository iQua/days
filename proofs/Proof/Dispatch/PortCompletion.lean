import Proof.Dispatch.PortView

/-! # Locality of the scheduler on a completed transmission

Read the queue and the wire at the same index. The service descriptor
comes from the launch view. Finishing a service changes only the selected
scheduler and the node's departure counter and cursor. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model Completion

variable {bits : SentBits} {orders : Option scalar.PfcClassOrders} {bytes : Slice (alloc.vec.Vec U64)}
  {net : image.SimulationImage} {slot i : Nat} {s : image.SwitchState} {q : image.SwitchQueueState}

theorem port_read (found : s.queues.val[i]? = some q) :
    (row bits bytes orders net slot s).ports[i]? = some (portRow bits slot q) := by
  simp only [row, List.getElem?_map, found, Option.map_some]

theorem info_at (found : s.queues.val[i]? = some q) :
    (row bits bytes orders net slot s).rest.info i = portInfo orders slot (replies s) i q := by
  cases i with
  | zero => simp [Kept.info, row, List.head?_eq_getElem?, found, portInfo, replies]
  | succ i =>
    simp only [Kept.info, row, List.getElem?_mapIdx, List.getElem?_tail, found]
    rfl

/-- The entry used in the call, including this port's class order. -/
theorem atPort_read (found : s.queues.val[i]? = some q) :
    let k := atPort (row bits bytes orders net slot s) i
    k.queues = [erase q] ∧ k.net = net ∧ k.order = orderAt orders slot i ∧
      k.records = (portInfo orders slot (replies s) i q).records ∧ k.options = (portInfo orders slot (replies s) i q).options := by
  let r := row bits bytes orders net slot s
  by_cases one : r.layout = none
  · have size : s.queues.val.length = 1 := by simpa [r, row] using (r.layout_length.mp one)
    obtain ⟨rfl, shape⟩ := lone size found
    rw [atPort_one one]
    simp [r, row, shape, portInfo, replies]
  · unfold r at one
    simp only [atPort, Row.layout_some one, Kept.focus, info_at found]
    simp [row, found, portInfo, replies]

/-- Other slot data, including all other schedulers, stays fixed. -/
theorem atPort_other {r u : Row Kept} {j : Nat} {q' : image.SwitchQueueState}
    (written : u.rest = { r.rest with queues := r.rest.queues.set i q' })
    (multi : r.layout ≠ none) (multi' : u.layout ≠ none) (ne : i ≠ j) :
    atPort u j = atPort r j := by
  simp only [atPort, Row.layout_some multi, Row.layout_some multi', written, Kept.focus,
    List.getElem?_set_ne ne]
  cases j <;> rfl

theorem service_index {ps : List PortRow} {p : PortRow} {id : Nat}
    (at_i : ps[i]? = some p) (busy : p.busy = some id) :
    (PortRow.committed ps)[(PortRow.committed (ps.take i)).length]? = some id := by
  obtain ⟨l, r, size, split, _⟩ := PortRow.focus at_i
  rw [split, ← size, List.take_left]
  simp only [PortRow.committed, List.filterMap_append, List.filterMap_cons, busy]
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

variable {H : Type} {disc : Discipline (Role H)} {r u : Row Kept} {p : PortRow} {a : FelProof.Live.Raw} {t : Table}

theorem token_at (focus : disc.focus .switch = Kept.focus)
    (at_i : r.ports[i]? = some p) (busy : p.busy = some a.payload.val)
    (once : r.committed.Nodup) :
    disc.tokenAt .switch (decode (R := Role H) (k := .switch) t r).privateState a r.queue =
      disc.token .switch (atPort r i) a p.queue (p.queue.map fun x => (t x).map Resident.seen) := by
  by_cases one : r.layout = none
  · obtain ⟨head, eq⟩ := r.singleton one
    rw [eq] at at_i
    cases i <;> simp at at_i
    subst head
    simp only [Discipline.tokenAt, decode, atPort_one one, (r.single eq).1]
    erw [one, (r.single eq).1]
  · rw [Row.committed_eq] at once
    simp only [Discipline.tokenAt, decode, atPort, Row.layout_some one]
    erw [Row.layout_some one]
    simp only [PortRow.slot_eq at_i busy once, at_i,
      Option.map_some, Option.getD_some, focus, Row.queue, port_waiting at_i]

theorem finish_at {q' : image.SwitchQueueState}
    (focus : disc.focus .switch = Kept.focus) (install : disc.install .switch = Kept.finish)
    (at_i : r.ports[i]? = some p) (busy : p.busy = some a.payload.val) (once : r.committed.Nodup)
    (each : disc.finish .switch (atPort r i) [t.serving a.payload.val] a =
      { atPort r i with queues := [q'] })
    (done : u.rest = { r.rest with queues := r.rest.queues.set i q' })
    (length : r.rest.queues.length = r.ports.length) :
    u.rest = disc.finishAt .switch (decode (R := Role H) (k := .switch) t r).privateState a := by
  by_cases one : r.layout = none
  · obtain ⟨head, eq⟩ := r.singleton one
    obtain ⟨old, shape⟩ := List.length_eq_one_iff.mp (length.trans (r.layout_length.mp one))
    rw [eq] at at_i
    cases i <;> simp at at_i
    subst head
    rw [atPort_one one] at each
    simp only [Discipline.finishAt, decode]
    erw [one, (r.single eq).2.2.2.2.1, busy]
    simp only [Option.toList_some, List.map_singleton]
    rw [each, done, shape]; rfl
  · rw [Row.committed_eq] at once
    simp only [atPort, Row.layout_some one] at each
    simp only [Discipline.finishAt, decode]
    erw [Row.layout_some one, Row.committed_eq]
    simp only [PortRow.slot_eq at_i busy once, focus, install, List.getElem?_map,
      service_index at_i busy, Option.map_some, Option.toList_some]
    rw [each, done]
    rfl

end DispatchProof.SwitchArm
