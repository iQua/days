import Proof.Pfc.SwitchWitnessSelect

/-! Complete packet 73 behind the active mask and issue the exact
ready token that the following service consumes. -/

namespace PfcControl.Switch.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole HostRole Reception Reception.Witness
open Reception.Witness.Fifo (flow0 flow1)
open LeanGuard.Days.Semantics

open EventProof (Children wire)

def finish : Finish Unit := ⟨fun _ () => ok (.Ok ())⟩
def empty : Children := alloc.vec.Vec.new _

private def before :=
  port (mask held) (trafficOf bypassQueue) (some 73#u64) false 32#u64

private theorem token : completion before = some 91 := by
  simp [before, completion, port, mask, trafficOf, bypassQueue, thirdQueue, Fifo.pause,
    Host.eligible, Pfc.eligible, held, Std.HashMap.getD_insert, inputB, Fifo.data,
    Traffic.waiter, traffic, show Admission.packetClass flow0 .Data = 3 from rfl,
    show Admission.packetClass flow1 .Data = 0 from rfl]

def Reserved (ks : Keys) : Prop :=
  ∃ hit reads after,
    pfc.order.first Storage.bounded PhysicalQueue.ops OrderedSet.ops PhysicalQueue.read kinds
      completionEvent.target bypass.queue (sets held) ks bypass.packets
      [flow0, flow1] = ok (.Ok (hit, reads)) ∧
    pfc.egress.complete finish completionEvent (hit.map Prod.snd) (some 73#u64) false 9#u64 () =
      ok (.Ok (some 91#u64), none, true, 10#u64) ∧
    pfc.egress.Suffix.emit (.Wake (some 91#u64)) completionEvent 32#u64 empty =
      ok (.Ok (), 33#u64, after) ∧
    Appended empty after [wire bypassEvent false]

theorem reserved : ∃ ks : Keys, ks.isSome ∧ Reserved ks ∧
    BufferView Slice.val (blocked ks) (trafficOf bypassQueue) 33#u64 := by
  obtain ⟨ks, present, pre⟩ := at_bypass
  obtain ⟨i, reads, ⟨status, busy, ready, n⟩, found, run, view⟩ :=
    release_refines (hop := incoming) (classes := kinds) (finish := finish) (ctx := ())
      pre (PhysicalQueue.model bypass.queue) (supplied (c := bypass) (.inr rfl)).1 (counts held)
      Storage.bounded_rings (classified (supplied (c := bypass) (.inr rfl)).1) completionEvent (some 73#u64) false 9#u64 (.Ok ()) (fun _ => rfl)
  change CompletionView completionEvent before (some 73#u64) 9#u64 (.Ok ())
    (status, busy, ready, n) at view
  have actual := view
  simp only [CompletionView, show (73#u64) = completionEvent.payload from rfl, ↓reduceIte,
    release, token, show (9#u64).val ≠ maxWord by decide, Option.map_eq_none_iff] at actual
  obtain ⟨rfl, rfl, t, rfl, value, next⟩ := actual
  have number : n = 10#u64 := UScalar.eq_of_val_eq next
  have same : t = some 91#u64 := by
    cases t
    · cases value
    · exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj value))
  subst t n
  obtain ⟨result, cursor, after, emit, issued⟩ :=
    view.emit rfl 32#u64 empty (by change 0 + 2 ≤ Usize.max; scalar_tac)
  rw [token] at issued
  have done : result = .Ok () := issued.verdict
  have seq : cursor = 33#u64 := UScalar.eq_of_val_eq issued.cursor
  subst result cursor
  exact ⟨ks, present, ⟨i, reads, after, found, run, emit, issued.append⟩, pre.total,
    pre.health, pre.order.advance (by decide)⟩

end PfcControl.Switch.Witness
