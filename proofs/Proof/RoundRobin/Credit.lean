import Proof.RoundRobin.Service

/-! On a credit-controlled egress the scheduler first runs on a copy
with the entire physical queue visible. This result describes the
proposal, and what committing it after a grant would write. The grant
predicate and the park and credit-return transitions belong to Q5. -/

namespace RoundProof

open Aeneas Aeneas.Std Result LeanGuard.Days.Semantics
open Aeneas.Std.alloc.vec (Vec)
open RustTime.event RustTime.scalar RustTime.image
open PfcControl.PortQueue

variable {Q T : Type} {ops : pfc.host.Queue Q} {ids : Q → List PayloadId}
  {queue : Q} {find : Lookup T} {ctx : T}

theorem credit_candidate_refines (Fair : Type) (kind : RoundSpec.Kind)
    (e : Event) (full : Bool) (q d : Vec U64) (u : U64) (xs : Slice PacketDescriptor)
    (live : xs.val ≠ []) (wf : Shape q d u) (room : Capacity kind q d u xs)
    (deque : ∀ r, Deque ops ids r) (same : ids queue = xs.val.map PacketDescriptor.id)
    (unique : ((ids queue).map UScalar.val).Nodup) (read : Reads find ctx (xs.val.map packet)) :
    ∃ saved rank steps x paid u',
      round_robin.snapshot (wrap Fair kind q d u) full = ok saved ∧
      scheduler_select_position (wrap Fair kind q d u) xs e.target =
        ok (.Ok (some (rank, steps)), wrap Fair kind q paid u') ∧
      xs.val[rank.val]? = some x ∧
      ∃ rest d' row, ops.remove queue rank = ok (some x.id, rest) ∧
        ids rest = (ids queue).eraseIdx rank.val ∧
        round_robin.drain ops find (wrap Fair kind q paid u') rest ctx =
          ok (wrap Fair kind q d' u') ∧
        round_robin.record e 0#u64 saved (wrap Fair kind q d' u') xs x.id steps = ok row ∧
        (let result : RoundSpec.Service := ⟨packet x, profile kind q d' u', steps.val⟩
         RoundSpec.choose (profile kind q d u) (xs.val.map packet) (xs.val.map packet) =
           .ok (some result) ∧
         Reports row (RoundSpec.observation full (EventProof.key e.key) e.target.val 0
           (profile kind q d u) (xs.val.map packet) result)) := by
  obtain ⟨rank, steps, x, paid, u', run, pos, live', agree⟩ :=
    scheduler_select_position_refines Fair kind q d u e.target xs live wf room
  have get : (ids queue)[rank.val]? = some x.id := by rw [same, List.getElem?_map, pos]; rfl
  obtain ⟨rest, remove, erase⟩ := (deque queue).remove rank x.id get
  let waiting := xs.val.map packet
  have present : waiting[rank.val]? = some (packet x) := by
    rw [show waiting = xs.val.map packet from rfl, List.getElem?_map, pos]; rfl
  have allIds : (ids queue).map UScalar.val = waiting.map Packet.id := by
    simp [waiting, same, packet, Function.comp_def]
  obtain ⟨d', drain, after⟩ := drain_refines Fair kind q paid u' live' read
    (by rwa [← allIds]) present (deque rest) (by rw [erase, ← List.eraseIdx_map, allIds, List.eraseIdx_map])
  obtain ⟨row, record, reports⟩ := record_refines Fair kind full e 0#u64 q d d' u u' xs x steps
  refine ⟨_, _, _, _, _, _, snapshot_refines _ _ _ _ _ _, run, pos, _, _, _, remove, erase,
    drain, record, ?_, reports⟩
  rw [after]
  exact agree waiting

/-- The physical test alone decides whether to retain a debit. No
eligibility premise is needed for the other member of the class. -/
theorem retained_if_waiting (q d : Vec U64) (u : U64) (x y : Packet) (xs : List Packet)
    (waiting : y ∈ xs) (other : y.id ≠ x.id) (same : packetClass y q.len.val = u.val) :
    retained .drr q d u x xs = values d := by
  have live : Drr.nonempty q.len.val u.val x xs :=
    List.any_eq_true.mpr ⟨y, waiting, by simp only [bne_iff_ne.mpr other, same, beq_self_eq_true, Bool.true_and]⟩
  simp only [retained, live, ↓reduceIte]

end RoundProof
