import Proof.QueueOrder.Service

namespace QueueOrderProof

open Aeneas Aeneas.Std Result
open RustQueueOrder.scalar RustQueueOrder.image

/-- A slot returned by the extracted search exists in the physical FIFO and
    is at the front of its own class. The extracted pop removes its key and
    preserves the correspondence for the next service or admission. -/
theorem pop_selected_tracks (q : PfcClassOrder) (p : PfcQueueState) (xs : List Entry)
    (tracks : Tracks q xs) (fits : xs.length ≤ Usize.max)
    (slot : Usize) (selected : q.first_unpaused_position p = ok (some slot)) :
    ∃ (i : Usize) (k : U64) (next : PfcClassOrder),
      xs[slot.val]? = some (i.val, k) ∧ q.pop i = ok (some k, next) ∧
      next.next_seq = q.next_seq ∧ Tracks next (xs.eraseIdx slot.val) ∧
      (Fresh q xs → Fresh next (xs.eraseIdx slot.val)) := by
  obtain ⟨chosen, run, index⟩ := first_by_scan_refines q p xs tracks fits
  rw [selected] at run
  have eq : chosen = some slot := by simpa using run.symm
  rw [eq, Option.map_some] at index
  obtain ⟨bound, allowed, earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp index.symm
  have valid := tracks.valid xs[slot.val] (List.getElem_mem bound)
  let i := Usize.ofNat xs[slot.val].1 (Nat.le_trans (Nat.le_of_lt valid) (by decide))
  let k := xs[slot.val].2
  have first : ∀ x ∈ xs.take slot.val, x.1 ≠ i.val := by
    intro x mem same
    obtain ⟨j, hj, hx⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_take] at hx
    rw [List.length_take] at hj
    apply earlier j (by omega)
    rw [hx, same]
    exact allowed
  have full : Tracks q (xs.take slot.val ++ (i.val, k) :: xs.drop (slot.val + 1)) := by
    have split := List.take_append_drop slot.val xs
    rw [List.drop_eq_getElem_cons bound] at split
    exact split.symm ▸ tracks
  obtain ⟨next, pop, seq, tracked⟩ := pop_tracks q i _ _ k full first
  refine ⟨i, k, next, List.getElem?_eq_getElem bound, pop, seq, ?_, ?_⟩
  · rwa [List.eraseIdx_eq_take_drop_succ]
  · intro fresh x mem
    rw [seq]
    exact fresh x ((List.eraseIdx_sublist xs slot.val).subset mem)

open LeanGuard.Days.MechanismEventLog

/-- One uninterrupted FIFO transmission, including the class-order pop.
    The waiting priorities and key order still correspond after departure.
    Rows and packets are observed values, not an extracted CSV encoding. -/
theorem fifo_service_refines (order : PfcClassOrder) (p : PfcQueueState) (xs : List Entry)
    (q : FifoLog.Queue) (tracks : Tracks order xs) (fits : xs.length ≤ Usize.max)
    (same : FifoPauses p q) (physical : FifoOrder xs q)
    (schedule depart : FifoLog.Row) (slot : Usize) (packet : FifoLog.Packet)
    (selected : order.first_unpaused_position p = ok (some slot))
    (found : q.waiting[slot.val]? = some packet)
    (link : RustTime.image.LinkDescriptor) (start bytes arrival : U64)
    (idle : q.inService = none)
    (reserved : ∀ t line, q.decision = some (t, line) → t ≤ start.val)
    (size : packet.sizeBytes = bytes.val) (rate : q.rate = link.rate_bps.val)
    (clock : link.arrival_time_ns start bytes = ok (.Ok arrival)) :
    ∃ (i : Usize) (k : U64) (next : PfcClassOrder) (due : U64), i.val = packet.priority ∧
      order.pop i = ok (some k, next) ∧ U64.checked_sub arrival link.propagation_ns = some due ∧
      let busy := {q with
        waiting := q.waiting.eraseIdx slot.val, inService := some (packet, due.val), decision := none}
      let after := {busy with inService := none, decision := some (due.val, depart.line)}
      FifoLog.step q (observed q p schedule .schedule start.val packet (some due.val)) = .ok busy ∧
      FifoLog.step busy (observed busy p depart .depart due.val packet (some due.val)) = .ok after ∧
      Tracks next (xs.eraseIdx slot.val) ∧ FifoOrder (xs.eraseIdx slot.val) after ∧
      (Fresh order xs → Fresh next (xs.eraseIdx slot.val)) := by
  obtain ⟨i, k, next, index, pop, _, updated, fresh⟩ :=
    pop_selected_tracks order p xs tracks fits slot selected
  obtain ⟨due, sub, beginService, waiting⟩ := fifo_schedule_refines tracks fits same physical
    schedule slot packet selected found link start bytes arrival idle reserved size rate clock
  have classes := congrArg (fun ys : List Nat => ys[slot.val]?) physical
  simp only [List.getElem?_map, index, found, Option.map_some, Option.some.injEq] at classes
  refine ⟨i, k, next, due, classes, pop, sub, beginService, ?_, updated, waiting, fresh⟩
  exact fifo_depart_refines (q := {q with
      waiting := q.waiting.eraseIdx slot.val, inService := some (packet, due.val), decision := none})
    same depart packet due rfl

end QueueOrderProof
