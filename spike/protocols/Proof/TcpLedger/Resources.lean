import Proof.TcpLedger.Demand

namespace TcpSendProof

open Aeneas.Std Result RustTcp.tcp

variable {r : Request} {x y z : SenderWords} {fill : Bool} {n id cursor : U64}
         {retry : Option U64} {ts : List Segment}

theorem zero_capacity (r : Request) (x : SenderWords) (fill : Bool)
    (stop : fill = true → budget r x = 0) : Capacity r x none fill := by
  have eq : demand r x.next.val x.flight.val fill = (0, 0) := by
    rw [demand, ite_eq_right]
    rintro ⟨go, pos⟩
    exact (Nat.ne_of_lt pos) (stop go).symm
  simp only [Capacity, eq, NeedIds, Option.toList_none, List.length_nil, Nat.add_zero,
    Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true, U64.max_eq]
  exact ⟨U64.le_max _, U64.le_max _, U64.le_max _, U64.le_max _, U64.le_max _⟩

theorem capacity_retry (r : Request) (x : SenderWords) (fill : Bool) (n : U64) :
    Capacity r x (some n) fill ↔
    ∃ id cursor, Acquire r x id cursor ∧
      Capacity r {x with last := id, cursor} none fill := by
  simp only [Capacity, Option.toList_some, Option.toList_none, List.length_singleton,
    List.length_nil, Nat.add_zero, need_ids_cons]
  constructor
  · rintro ⟨⟨cursor, bound, tail⟩, counts⟩
    obtain ⟨id, c, alloc⟩ := acquire_exists r x cursor bound
    exact ⟨id, c, alloc, by rwa [((acquire_iff _ _ _ _).mp alloc).2], counts⟩
  · rintro ⟨id, c, alloc, tail, counts⟩
    obtain ⟨value, cursor⟩ := (acquire_iff _ _ _ _).mp alloc
    rw [cursor] at tail
    rw [← value]
    refine ⟨⟨?_, by rw [U64.max_eq]; exact U64.le_max _, tail⟩, counts⟩
    rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← cursor, U64.max_eq]
    exact U64.le_max _

theorem demand_cons (eq : n.val = budget r x) (positive : 0 < n.val) :
    let rest := demand r (x.next.val + n.val) (x.flight.val + n.val) (continueFill r)
    demand r x.next.val x.flight.val true = (rest.1 + 1, rest.2 + n.val) := by
  unfold budget at eq
  rw [demand.eq_def r x.next.val x.flight.val true]
  dsimp only
  rw [← eq, ite_eq_left ⟨rfl, positive⟩]

theorem capacity_fresh (eq : n.val = budget r x) (positive : 0 < n.val) :
    Capacity r x none true ↔
    ∃ y, Advance r x n y ∧ Capacity r y none (continueFill r) := by
  simp only [Capacity, Option.toList_none, List.length_nil, Nat.add_zero,
    Advance, checked_iff, show (1#u64).val = 1 from rfl]
  rw [demand_cons eq positive]
  dsimp only
  rw [need_ids_cons]
  constructor
  · rintro ⟨⟨cursor, bound, tail⟩, np, nb, nn, nf⟩
    obtain ⟨id, c, alloc⟩ := acquire_exists r x cursor bound
    obtain ⟨next, nextEq⟩ := TimeProof.word (n := x.next.val + n.val) (by omega)
    obtain ⟨flight, flightEq⟩ := TimeProof.word (n := x.flight.val + n.val) (by omega)
    obtain ⟨packets, packetsEq⟩ := TimeProof.word (n := x.packets.val + 1) (by omega)
    obtain ⟨bytes, bytesEq⟩ := TimeProof.word (n := x.bytes.val + n.val) (by omega)
    refine ⟨⟨next, flight, packets, bytes, id, c⟩,
      ⟨alloc, nextEq, flightEq, packetsEq, bytesEq⟩, ?_⟩
    simp only [nextEq, flightEq, packetsEq, bytesEq, ((acquire_iff _ _ _ _).mp alloc).2]
    exact ⟨tail, by omega, by omega, by omega, by omega⟩
  · rintro ⟨y, ⟨alloc, next, flight, packets, bytes⟩, rest⟩
    obtain ⟨value, cursor⟩ := (acquire_iff _ _ _ _).mp alloc
    rw [next, flight, packets, bytes, cursor] at rest
    obtain ⟨tail, np, nb, nn, nf⟩ := rest
    refine ⟨⟨?_, ?_, tail⟩, by omega, by omega, by omega, by omega⟩
    · rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← cursor, U64.max_eq]; exact U64.le_max _
    · rw [← value, U64.max_eq]; exact U64.le_max _

end TcpSendProof
