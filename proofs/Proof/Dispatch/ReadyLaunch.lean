import Proof.Dispatch.ReadySplice

/-! # Recording a service on one port of a switch

The waiting copy disappears. The in-flight copy enters between the
services of earlier and later ports, with the bit recorded at launch. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

variable {bits : SentBits} {x y : Rust} {slot j i id seq : Nat} {R N L K : Row Kept} {p : PortRow}
    {rest : Kept} {bit : Bool} {t u : Table}

theorem marksOf.contains (t : Table) (unique : R.wire.Nodup) (here : id ∈ R.queue) :
    (marksOf t R).contains id = (t id).any Resident.marked := by
  have notServed : id ∉ PortRow.marked R.ports := by
    intro mem
    apply List.disjoint_of_nodup_append unique here
    rw [Row.committed_eq]
    exact PortRow.marks_committed _ mem
  rw [Bool.eq_iff_iff, List.contains_iff_mem, marksOf, List.mem_append, List.mem_filter]
  simp only [here, true_and, notServed, or_false]

theorem Installed.launch {H : Type} (M : Installed bits x y slot j R N p L K)
    (unique : R.wire.Nodup) (free : L.busy = none) (at_i : L.queue[i]? = some id)
    (after : K = Row.one (L.queue.eraseIdx i) (some id) bit false L.departed (seq + 2) rest)
    (other : ∀ q ∈ R.queue, q ≠ id → u q = t q)
    (busy : ∀ q ∈ R.committed, u.serving q = t.serving q)
    (packet : u.serving id = (t id).map Resident.seen)
    (keeps : (marksOf t R).contains id = true → bit = true) :
    let k := snapshot t R
    let pos := PortRow.offset R.ports j + i
    decode (R := Role H) (k := .switch) u N =
      ⟨k.launch (putPort R j rest) j pos id seq bit k.waiting[pos]?.toList, R.queue.eraseIdx pos,
        k.engage j id, k.moveMark j (atService (marksOf t R) id bit) id⟩ := by
  intro k pos
  have posAt : R.queue[pos]? = some id := M.atIndex at_i
  have distinct := (List.nodup_append.mp unique).1
  have leftover : ∀ q ∈ R.queue.eraseIdx pos, u q = t q := by
    intro q inside
    refine other q (List.mem_of_mem_eraseIdx inside) fun eq => ?_
    obtain ⟨fits, val⟩ := List.getElem?_eq_some_iff.mp posAt
    rw [← List.Nodup.erase_getElem distinct pos fits, val] at inside
    exact ((List.Nodup.mem_erase_iff distinct).mp inside).1 eq
  have ports : N.ports = R.ports.set j (p.start i id bit) := by rw [M.ports, after, M.input]; rfl
  have wake := M.wake (by rw [after]; rfl)
  have departed : N.departed = R.departed := by rw [M.departed, after, M.input]; rfl
  have cursor : N.cursor = seq + 2 := by rw [M.cursor, after]; rfl
  have installed : N.rest = putPort R j rest := by rw [M.rest, after]; rfl
  rw [M.input] at at_i free
  change p.busy = none at free
  have queue : N.queue = R.queue.eraseIdx pos := by
    rw [Row.queue, ports]
    exact PortRow.start_waiting M.found (List.getElem?_eq_some_iff.mp at_i).1 _ _
  have waits : (N.queue.map fun q => (u q).map Resident.seen) = k.waiting.eraseIdx pos := by
    rw [queue, List.map_congr_left fun q mem => by rw [leftover q mem], ← List.eraseIdx_map]; rfl
  have send : k.waiting[pos]?.toList = [u.serving id] := by
    simp only [k, snapshot, List.getElem?_map, posAt, Option.map_some, Option.toList_some, packet]
  have marks : marksOf u N = (R.queue.eraseIdx pos).filter (fun q => (t q).any Resident.marked) ++
      PortRow.marked (R.ports.set j (p.start i id bit)) := by
    rw [marksOf, ports, queue, List.filter_congr fun q mem => by rw [leftover q mem]]
  have old : (PortRow.committed R.ports).map u.serving = k.serving := by
    rw [← Row.committed_eq, List.map_congr_left busy]; rfl
  rw [read_switch, marks]
  rw [snapshot]
  rw [wake, departed, cursor, installed, waits, queue, N.committed_eq, ports, send]
  by_cases one : R.layout = none
  · obtain ⟨zero, eq, _⟩ := M.singlePort one
    have simple : R.ports = [p] := by rw [eq, fields_one one]
    have plain : PortRow.marked R.ports = [] := by rw [simple, PortRow.marked_one, free]; rfl
    have marked : PortRow.marked (R.ports.set j (p.start i id bit)) = [id].filter (fun _ => bit) := by
      rw [simple, zero]; rfl
    have alone : PortRow.committed (R.ports.set j (p.start i id bit)) = [id] := by rw [simple, zero]; rfl
    rw [marked, alone, (layout_write ports).mpr one, zero]
    rw [marksOf, plain, List.append_nil] at keeps
    rw [HostArm.remarked_at posAt distinct _ bit keeps]
    simp only [k, snapshot, Private.launch, Private.engage, Private.moveMark, started, one, marksOf, plain, List.append_nil]
    simp
  · have layout : k.layout = some R.ports := Row.layout_some one
    have same := PortRow.start_service layout M.found free i id bit
    have views := PortRow.start_views layout M.found free i id bit u.serving
    rw [old] at views
    have unique' : (R.queue ++ PortRow.committed R.ports).Nodup := by rw [← Row.committed_eq]; exact unique
    rw [PortRow.start_marks layout M.found free posAt unique' _ i bit keeps, views, same,
      Row.layout_some (mt (layout_write ports).mp one), ports]
    have off : pos - (PortRow.waiting (R.ports.take j)).length = i := Nat.add_sub_cancel_left _ _
    simp only [Private.launch, layout, started, off, PortRow.modify_at M.found]
    rfl

end DispatchProof.SwitchReady
