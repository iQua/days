import Proof.Dispatch.ReadyPick
import Proof.Dispatch.ReadyWrite

/-! # Spending a switch token in the decoded state -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

variable {bits : SentBits} {x y : Rust} {slot j i id : Nat} {R N L K : Row Kept} {p : PortRow}

theorem Installed.wake (M : Installed bits x y slot j R N p L K) (spent : K.wake = false) :
    N.wake = (R.wake && j != 0) := by
  simp only [Row.wake, M.ports, List.head?_eq_getElem?]
  cases j with
  | zero =>
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp M.found).1]
    simp [fieldsOf, spent]
  | succ j => rw [List.getElem?_set_ne (Nat.succ_ne_zero _)]; simp

theorem Installed.sameRest (M : Installed bits x y slot j R N p L K) (kept : K.rest = L.rest) :
    N.rest = R.rest := by
  rw [M.rest, kept, M.input]
  change putPort R j (atPort R j) = R.rest
  have found := M.found
  obtain ⟨s, rfl⟩ := row_of M.old
  change (s.queues.val.map (portRow bits slot))[j]? = some p at found
  rw [List.getElem?_map] at found
  obtain ⟨q, hit, _⟩ := Option.map_eq_some_iff.mp found
  have same : s.queues.val = s.queues.val.set j q := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hit
    rw [← eq, List.set_getElem_self]
  exact (port_uncharged (bits := bits) (bytes := x.switch_queue_bytes) (orders := x.switch_pfc_orders)
    (net := x.image) (slot := slot) hit same rfl rfl rfl).symm

theorem table_same (bits : SentBits) (same : y.packets = x.packets) :
    (hostStorage bits).table y = (hostStorage bits).table x := by
  have eq : active y = active x := by funext p e; simp only [active, transmitted, same]
  simp only [storage, packets, eq, same]

def snapshot (t : Table) (r : Row Kept) : Private Kept :=
  ⟨r.wake, r.departed, r.cursor, r.queue.map (fun id => (t id).map Resident.seen),
    r.committed.map t.serving, r.rest, r.layout⟩

def marksOf (t : Table) (r : Row Kept) : List Nat :=
  (r.queue.filter fun id => (t id).any Resident.marked) ++ PortRow.marked r.ports

theorem read_switch {H : Type} (t : Table) (r : Row Kept) :
    decode (R := Role H) (k := .switch) t r = ⟨snapshot t r, r.queue, r.committed, marksOf t r⟩ := rfl

theorem Installed.idle {H : Type} (M : Installed bits x y slot j R N p L K)
    (free : L.busy = none)
    (after : K = Row.one L.queue L.busy L.sent false L.departed L.cursor L.rest)
    (same : y.packets = x.packets) :
    let t := (hostStorage bits).table x
    decode (R := Role H) (k := .switch) ((hostStorage bits).table y) N =
      ⟨(snapshot t R).spend j, R.queue, (snapshot t R).occupied, marksOf t R⟩ := by
  dsimp only
  have ports : N.ports = R.ports.set j { p with wake := false } := by rw [M.ports, after, M.input]; rfl
  have wake := M.wake (by rw [after]; rfl)
  have rest := M.sameRest (by rw [after]; rfl)
  have departed : N.departed = R.departed := by rw [M.departed, after, M.input]; rfl
  have cursor : N.cursor = R.cursor := by rw [M.cursor, after, M.input]; rfl
  obtain ⟨l, r, _, split, write⟩ := PortRow.focus M.found
  have queue : N.queue = R.queue := by
    rw [Row.queue, Row.queue, ports, write, split, PortRow.waiting_eq, PortRow.waiting_eq,
      List.flatMap_append, List.flatMap_append]; rfl
  have marks : PortRow.marked N.ports = PortRow.marked R.ports := by
    rw [ports, write, split, PortRow.marked_eq, PortRow.marked_eq, List.flatMap_append, List.flatMap_append]; rfl
  have busy : N.committed = R.committed := by
    rw [Row.committed_eq, Row.committed_eq, ports, write, split, PortRow.committed, PortRow.committed,
      List.filterMap_append, List.filterMap_append]; rfl
  have occ := (M.free free (k := snapshot ((hostStorage bits).table x) R) rfl).1
  rw [table_same bits same, read_switch, ← occ]
  simp only [snapshot, marksOf, queue, busy, marks, departed, cursor, rest, wake, Private.spend]
  by_cases one : R.layout = none
  · simp only [one, (layout_write ports).mpr one, (M.singlePort one).1, spent]; simp
  · rw [Row.layout_some one, Row.layout_some (mt (layout_write ports).mp one)]
    simp only [PortRow.modify_at M.found, ports]

end DispatchProof.SwitchReady
