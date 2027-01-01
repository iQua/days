import Proof.Dispatch.Model

/-! # Releasing a port

The queue chosen by the completion search is the unique slot containing
its payload. Derive the change of each decoded list from that one write.
No queue discipline or pause rule is used here. -/

namespace DispatchProof.Model

open DaysExecutor DispatchSpec

namespace PortRow

variable {ps : List PortRow} {i id : Nat} {p : PortRow}

theorem slot_eq (at_i : ps[i]? = some p) (held : p.busy = some id)
    (distinct : (committed ps).Nodup) : Private.slot ps id = i := by
  obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp at_i
  refine (List.findIdx_eq inside).mpr ⟨by simp [entry, held], ?_⟩
  intro j earlier
  simp only [beq_eq_false_iff_ne]
  intro also
  exact earlier.ne (unique_busy distinct (List.getElem?_eq_getElem (earlier.trans inside)) at_i also held)

theorem modify_at {α : Type} {xs : List α} {x : α} (here : xs[i]? = some x) (f : α → α) :
    xs.modify i f = xs.set i (f x) := by
  let _ : Inhabited α := ⟨x⟩
  rw [List.modify_eq_set, here]; rfl

theorem finish_reserved (p : PortRow) (next : Bool) :
    p.finish (!p.wake && next) = p.finish next := by
  cases p with
  | mk _ _ _ wake => cases wake <;> rfl

theorem finish_perm (at_i : ps[i]? = some p) (held : p.busy = some id) (next : Bool) :
    (committed ps).Perm (id :: committed (ps.set i (p.finish next))) := by
  obtain ⟨l, r, _, split, written⟩ := focus at_i
  rw [written, split]
  simp only [committed, List.filterMap_append, List.filterMap_cons, finish, held]
  exact List.perm_middle

theorem marks_committed (ps : List PortRow) : marked ps ⊆ committed ps := by
  rw [marked_eq]
  intro n mem
  obtain ⟨q, h, has⟩ := List.mem_flatMap.mp mem
  exact committed_iff.mpr ⟨q, h, by simpa using (List.mem_filter.mp has).1⟩

theorem finish_marks (at_i : ps[i]? = some p) (held : p.busy = some id) (next : Bool)
    (unique : (committed ps).Nodup) :
    marked (ps.set i (p.finish next)) = (marked ps).filter (· != id) := by
  have left := ((finish_perm at_i held next).nodup_iff.mp unique)
  have absent : id ∉ marked (ps.set i (p.finish next)) :=
    fun mem => (List.nodup_cons.mp left).1 (marks_committed _ mem)
  obtain ⟨l, r, _, split, written⟩ := focus at_i
  rw [written, split, marked_eq, marked_eq]
  rw [written, marked_eq] at absent
  simp only [List.flatMap_append, List.flatMap_cons, marks, finish, held, Option.toList_none,
    List.filter_nil, List.nil_append, List.mem_append, not_or] at absent ⊢
  have keep (xs : List Nat) (away : id ∉ xs) : xs.filter (· != id) = xs :=
    List.filter_eq_self.mpr fun j mem => bne_iff_ne.mpr fun eq => away (eq ▸ mem)
  rw [List.filter_append, List.filter_append, keep _ absent.1, keep _ absent.2]
  cases p.sent <;> simp

theorem finish_views {α : Type} (view : Nat → α)
    (at_i : ps[i]? = some p) (held : p.busy = some id) (next : Bool) :
    (committed (ps.set i (p.finish next))).map view =
      ((committed ps).map view).eraseIdx (committed (ps.take i)).length := by
  obtain ⟨l, r, length, split, written⟩ := focus at_i
  rw [written, split, ← length, List.take_left]
  simp only [committed, List.filterMap_append, List.filterMap_cons, finish, held, List.map_append, List.map_cons]
  rw [List.eraseIdx_append_of_length_le (by simp)]
  simp

end PortRow

namespace Row

variable {T : Type} {r u : Row T} {id : Nat} {next : Bool}

/-- A write to the port carrying the named packet. -/
def Releases (r u : Row T) (id : Nat) (next : Bool) : Prop :=
  ∃ i p, r.ports[i]? = some p ∧ p.busy = some id ∧ u.ports = r.ports.set i (p.finish next)

theorem Releases.one {p : PortRow} (single : r.ports = [p]) :
    Releases r u id next ↔ p.busy = some id ∧ u.ports = [p.finish next] := by
  rw [Releases, single]
  constructor
  · rintro ⟨i, q, found, held, written⟩
    cases i <;> simp at found
    subst q
    exact ⟨held, written⟩
  · rintro ⟨held, written⟩
    exact ⟨0, p, rfl, held, written⟩

theorem Releases.perm (h : Releases r u id next) : r.committed.Perm (id :: u.committed) := by
  obtain ⟨i, p, found, held, written⟩ := h
  rw [committed_eq, committed_eq, written]
  exact PortRow.finish_perm found held next

theorem Releases.busy (h : Releases r u id next) : id ∈ r.committed :=
  h.perm.mem_iff.mpr List.mem_cons_self

theorem Releases.waiting (h : Releases r u id next) : u.queue = r.queue := by
  obtain ⟨i, p, found, _, written⟩ := h
  rw [queue, queue, written, PortRow.finish_waiting found]

theorem Releases.free (h : Releases r u id next) (once : r.committed.Nodup) :
    u.committed = r.committed.erase id := by
  obtain ⟨i, p, found, held, written⟩ := h
  rw [committed_eq] at once
  rw [committed_eq, committed_eq, written]
  exact PortRow.finish_service found held next once

theorem Releases.marks (h : Releases r u id next) (once : r.committed.Nodup) :
    PortRow.marked u.ports = (PortRow.marked r.ports).filter (· != id) := by
  obtain ⟨i, p, found, held, written⟩ := h
  rw [committed_eq] at once
  rw [written]
  exact PortRow.finish_marks found held next once

def pending (r : Row T) (id : Nat) : Bool :=
  match r.layout with
  | none => r.wake
  | some ps => ps[Private.slot ps id]?.any PortRow.wake

theorem pending_one (r : Row T) (id : Nat) (one : r.layout = none) : r.pending id = r.wake := by
  rw [pending, one]

theorem layout_some (h : r.layout ≠ none) : r.layout = some r.ports := by
  unfold layout at *
  split <;> simp_all

theorem pending_at {i : Nat} {p : PortRow} (at_i : r.ports[i]? = some p) (held : p.busy = some id)
    (once : r.committed.Nodup) : r.pending id = p.wake := by
  by_cases one : r.layout = none
  · obtain ⟨a, eq⟩ := r.singleton one
    rw [pending_one r id one, (r.single eq).2.2.2.1]
    rw [eq] at at_i
    cases i <;> simp_all
  · rw [committed_eq] at once
    simp only [pending, layout_some one, PortRow.slot_eq at_i held once, at_i]; rfl

theorem layout_length (r : Row T) : r.layout = none ↔ r.ports.length = 1 := by
  rw [List.length_eq_one_iff]
  exact ⟨r.singleton, fun ⟨p, eq⟩ => (r.single eq).2.2.2.2.2.1⟩

theorem Releases.single (h : Releases r u id next) : u.layout = none ↔ r.layout = none := by
  obtain ⟨i, p, _, _, written⟩ := h
  rw [layout_length, layout_length, written, List.length_set]

theorem Releases.wake (h : Releases r u id next) (once : r.committed.Nodup) :
    u.wake = (r.wake || ((!r.pending id && next) && r.layout.all fun ps => Private.slot ps id == 0)) := by
  obtain ⟨i, p, found, held, written⟩ := h
  rw [pending_at found held once]
  rw [committed_eq] at once
  have on : r.layout.all (fun ps => Private.slot ps id == 0) = (i == 0) := by
    by_cases one : r.layout = none
    · obtain ⟨q, eq⟩ := r.singleton one
      rw [eq] at found
      cases i <;> simp_all
    · simp [layout_some one, PortRow.slot_eq found held once]
  rw [on, Row.wake, Row.wake, written, List.head?_eq_getElem?, List.head?_eq_getElem?]
  cases i with
  | zero =>
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, found]
    cases p with
    | mk _ _ _ wake => cases wake <;> simp [PortRow.finish]
  | succ i => simp

theorem Releases.layout (h : Releases r u id next) (once : r.committed.Nodup) :
    u.layout = r.layout.map (fun ps => ps.modify (Private.slot ps id)
      (·.finish (!r.pending id && next))) := by
  by_cases one : r.layout = none
  · rw [h.single.mpr one, one]; rfl
  rw [layout_some (mt h.single.mp one), layout_some one]
  obtain ⟨i, p, found, held, written⟩ := h
  rw [pending_at found held once]
  rw [committed_eq] at once
  simp only [Option.map_some, PortRow.slot_eq found held once, PortRow.modify_at found,
    PortRow.finish_reserved, written]

theorem Releases.views (h : Releases r u id next) (once : r.committed.Nodup) (view : Nat → Seen) :
    u.committed.map view =
    match r.layout with
    | none => []
    | some ps => (r.committed.map view).eraseIdx (PortRow.committed (ps.take (Private.slot ps id))).length := by
  by_cases one : r.layout = none
  · obtain ⟨p, eq⟩ := r.singleton one
    obtain ⟨_, written⟩ := (Releases.one eq).mp h
    rw [one, committed_eq, written]
    simp [PortRow.finish]
  rw [layout_some one]
  obtain ⟨i, p, found, held, written⟩ := h
  rw [committed_eq] at once
  simp only [committed_eq, written, PortRow.slot_eq found held once]
  exact PortRow.finish_views view found held next

variable {R : NodeKind → Type} {k : NodeKind} {r u : Row (R k)} {t v : Table}

theorem services_eq (t : Table) (held : id ∈ r.committed) :
    (decode (R := R) t r).privateState.services id = r.committed := by
  by_cases one : r.layout = none
  · rw [(Private.services_one _ _ (show (decode (R := R) t r).privateState.layout = none from one)).1,
      r.committed_one one]
    rw [r.committed_one one] at held
    have busy : r.busy = some id := by simpa using held
    rw [busy]; rfl
  · simp only [decode, Private.services, layout_some one, committed_eq]

/-- Preserve the snapshots of other transmitters, even when a live
    descriptor at a downstream LP has changed since launch. -/
theorem Releases.decode (h : Releases r u id next) (once : r.committed.Nodup)
    (absent : id ∉ r.queue)
    (waits : ∀ j ∈ r.queue, v j = t j)
    (others : ∀ j, j ≠ id → v.serving j = t.serving j)
    (dep : u.departed = r.departed + 1)
    (cur : u.cursor = r.cursor + (if !r.pending id && next then 1 else 0)) :
    let input := Model.decode (R := R) t r
    Model.decode (R := R) v u =
      ⟨completed input.privateState u.rest (!r.pending id && next) id, r.queue,
        input.privateState.remaining id, input.marked.filter (· != id)⟩ := by
  have gone := (List.nodup_cons.mp (h.perm.nodup_iff.mp once)).1
  have waiting : (r.queue.map fun j => (v j).map Resident.seen) =
      (r.queue.map fun j => (t j).map Resident.seen) :=
    List.map_congr_left fun j mem => by rw [waits j mem]
  have frames : u.committed.map v.serving = u.committed.map t.serving :=
    List.map_congr_left fun j mem => others j fun eq => gone (eq ▸ mem)
  have bits : (r.queue.filter fun j => (v j).any Resident.marked) =
      (r.queue.filter fun j => (t j).any Resident.marked).filter (· != id) := by
    rw [List.filter_filter]
    refine List.filter_congr fun j mem => ?_
    have ne := bne_iff_ne.mpr (show j ≠ id from fun eq => absent (eq ▸ mem))
    simp only [ne, waits j mem, Bool.true_and]
  have left : (Model.decode (R := R) t r).privateState.remaining id = u.committed := by
    rw [Private.remaining, services_eq _ h.busy, h.free once]
  dsimp only
  rw [left]
  simp only [Model.decode, completed, h.waiting, waiting, frames, bits, h.marks once, List.filter_append,
    dep, cur, h.wake once, h.layout once, h.views once t.serving]
  rfl

end Row

end DispatchProof.Model
