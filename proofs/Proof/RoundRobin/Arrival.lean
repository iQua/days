import Proof.RoundRobin.Offer
import Proof.Queue.Role

/-! The Q1 tail placement is shared by both disciplines. The physical
position is fixed on arrival, but a class competes only when the port
mask at the later service opportunity permits it. -/

namespace RoundProof

open Aeneas Aeneas.Std RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics PfcControl PortQueue

def appended (xs : Packets) (x : Switch.Packet) (keep : Bool) : Packets :=
  if keep then xs ++ [x] else xs

theorem offered_after (xs : Packets) (x : Switch.Packet) (keep : Bool)
    (m : Pfc.PauseMask) (hop : Switch.Hop) :
    RoundSpec.offered m ((appended xs x keep).map (Switch.traffic hop)) =
      RoundSpec.offered m (xs.map (Switch.traffic hop)) ++
        (if keep && Pfc.eligible m (Switch.waiter x).priority then [packet x.2] else []) := by
  rw [offered_eq, offered_eq]
  cases keep <;> cases gate : Pfc.eligible m (Switch.waiter x).priority <;>
    simp [appended, Switch.offered, List.filter_append, gate]

/-- The physical order passed to the next descriptor reads, including
a drop or a monitor veto. The hypothesis is the final conjunct of
`QueueRole.arrive_monitored`. -/
theorem monitored_tail {xs : Packets} {x : Switch.Packet} {ids ids' : List PayloadId}
    {o : pfc.egress.Admission} (same : ids = xs.map (fun p => p.2.id))
    (write : ids' = QueueRole.after .Tail ids x.2.id (.Ok o)) :
    ids' = (appended xs x o.kept).map (fun p => p.2.id) := by
  cases keep : o.kept <;> simp [write, QueueRole.after, QueueRole.placed, appended, same, keep]

/-- Unmonitored tail placement uses the same order even when marking
alters a descriptor's CE bit. Only the payload projection is needed. -/
theorem plain_tail {xs : Packets} {x : Switch.Packet} {ids ids' : List PayloadId}
    {e : Event} {pending pending' attached : Bool} {busy : Option PayloadId}
    {drops bytes bytes' drops' : U64} {o : pfc.egress.Admission}
    {waiting : List QueueSpec.Packet} {arrival : QueueSpec.Packet} {action : QueueSpec.Action}
    (same : ids.map UScalar.val = waiting.map QueueSpec.Packet.payload)
    (physical : ids = xs.map (fun p => p.2.id))
    (id : arrival.payload = e.payload.val) (fresh : e.payload = x.2.id)
    (depth : bytes.val = (QueueRole.portOf waiting busy pending drops).depth)
    (arrived : QueueRole.Arrived e pending drops bytes arrival.bytes attached busy ids .Tail
      (some action) (.Ok o, bytes', pending', drops', ids')) :
    ids'.map UScalar.val =
      (appended xs x (QueueSpec.kept action)).map (fun p => p.2.id.val) := by
  have placed := (QueueRole.arrived_agrees same id depth arrived).1
  rw [QueueRole.accept_payloads] at placed
  simp only [QueueRole.portOf, ← same, physical, id, fresh] at placed
  cases k : QueueSpec.kept action <;> simpa [appended, k, Function.comp_def] using placed

end RoundProof
