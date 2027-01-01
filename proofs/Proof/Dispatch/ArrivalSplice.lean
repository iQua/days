import Proof.Dispatch.ArrivalPorts
import Proof.Dispatch.PortInstall
import Proof.Dispatch.PortSlice

/-! # Inserting into the selected line of the node

A port reports an offset in its own queue. The switch adds just the
length of the queues to its left. A drop has no position. -/

namespace DispatchProof.Model.Landing

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open SwitchArm

variable {l : Landing Kept} {r v : Row Kept} {i : Nat} {p : PortRow} {a : Raw}

/-- Reinstall one port, translating its insertion point to node coordinates. -/
def spread (l : Landing Kept) (r : Row Kept) (i : Nat) : Landing Kept :=
  { l with
    rest := putPort r i l.rest
    port := if r.layout.isNone then l.port else i
    place := l.place.map (PortRow.offset r.ports i + ·) }

def enqueue (l : Landing Kept) (a : Raw) (p : PortRow) : PortRow :=
  { p with queue := l.queue a p.queue, wake := l.wake }

theorem spread_one (l : Landing Kept) (one : r.layout = none) :
    l.spread r 0 = l := by
  simp [spread, putPort_one one, one, PortRow.offset, PortRow.waiting_eq]

theorem spread_ends (l : Landing Kept) (r : Row Kept) (i : Nat) :
    (l.spread r i).ends = l.ends := by simp [ends, spread]

theorem spread_install (l : Landing Kept) (found : r.ports[i]? = some p)
    (ports : v.ports = r.ports.set i (l.enqueue a p)) :
    v.layout = r.layout.map ((l.spread r i).install a) := by
  by_cases one : r.layout = none
  · rw [(layout_write ports).mpr one, one]; rfl
  rw [Row.layout_some one, Row.layout_some (mt (layout_write ports).mp one), ports]
  simp only [spread, Row.layout_some one, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, Option.some.injEq, Landing.install, PortRow.modify_at found, PortRow.offset, enqueue, queue]
  cases l.place <;> simp

theorem spread_wake {k : Private Kept} (l : Landing Kept) (found : r.ports[i]? = some p)
    (ports : v.ports = r.ports.set i (l.enqueue a p))
    (layout : k.layout = r.layout) (wake : k.wake = r.wake) :
    v.wake = (l.spread r i).firstWake k := by
  simp only [firstWake, spread, layout, wake, Row.wake, ports, List.head?_eq_getElem?]
  cases i with
  | zero =>
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1]
    cases r.layout <;> rfl
  | succ j =>
    have multi : r.layout ≠ none := fun one => by
      have := r.layout_length.mp one
      have := (List.getElem?_eq_some_iff.mp found).1
      omega
    rw [List.getElem?_set_ne (Nat.succ_ne_zero _), Row.layout_some multi]
    rfl

theorem spread_queue (l : Landing Kept) (a : Raw) (found : r.ports[i]? = some p)
    (within : ∀ j, l.place = some j → j ≤ p.queue.length) :
    PortRow.waiting (r.ports.set i (l.enqueue a p)) = (l.spread r i).queue a r.queue := by
  obtain ⟨pre, post, n, split, written⟩ := PortRow.focus found
  rw [written, Row.queue, spread, PortRow.offset, split, ← n, List.take_left]
  simp only [PortRow.waiting_eq, List.flatMap_append, List.flatMap_cons, enqueue, queue]
  cases h : l.place with
  | none => rfl
  | some j => exact (PortRow.insert_local _ _ _ _ (within j h)).symm

theorem spread_views (l : Landing Kept) (a : Raw) (found : r.ports[i]? = some p)
    (within : ∀ j, l.place = some j → j ≤ p.queue.length)
    (f g : Nat → Seen)
    (whole : (PortRow.waiting (r.ports.set i (l.enqueue a p))).map g = (l.spread r i).waiting (r.queue.map f)) :
    (l.enqueue a p).queue.map g = l.waiting (p.queue.map f) ∧
      ∀ j, i ≠ j → ∀ w, r.ports[j]? = some w → w.queue.map g = w.queue.map f := by
  refine PortRow.views found f g _ ?_ (whole.trans ?_)
  · simp only [enqueue, queue, waiting]
    cases h : l.place with
    | none => simp
    | some j =>
      have le := within j h
      rw [List.length_insertIdx_of_le_length le, List.length_insertIdx_of_le_length (by simpa using le),
        List.length_map]
  rw [Row.queue, PortRow.around found, List.map_append, List.map_append]
  simp only [spread, waiting, PortRow.offset]
  cases h : l.place with
  | none => rfl
  | some j =>
    have le := within j h
    simpa only [List.length_map, Option.map_some] using PortRow.insert_local ((PortRow.waiting (r.ports.take i)).map f)
      (p.queue.map f) ((PortRow.waiting (r.ports.drop (i+1))).map f) l.seen
      (i := j) (by simpa using le)

theorem spread_wires (l : Landing Kept) (found : r.ports[i]? = some p)
    (ports : v.ports = r.ports.set i (l.enqueue a p)) :
    v.committed = r.committed ∧ PortRow.marked v.ports = PortRow.marked r.ports := by
  obtain ⟨pre, post, _, split, written⟩ := PortRow.focus found
  rw [v.committed_eq, r.committed_eq, ports, written, split]
  simp [PortRow.committed, PortRow.marked_eq, PortRow.marks, enqueue, List.filterMap_cons]

end DispatchProof.Model.Landing
