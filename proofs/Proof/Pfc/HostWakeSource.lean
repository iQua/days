import Proof.Pfc.HostWakePending
import Proof.Pfc.ForecastDelivery
import Proof.Pfc.ThresholdLink
import Proof.Pfc.ReceptionChildren
import Proof.Pfc.HostRoleQueue

/-! From the committed origin check, sender transmission and receiver
views to the occurrences used by the host's reservation argument. -/

namespace PfcControl.HostWake

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open Reception HostRole

variable {a : Item}

/-- An imported child is before the lane's initial next-origin cursor.
The maximum ranges over *all* pending events for that node. -/
theorem Sent.of_imported {route : Lane} {node : NodeDescriptor} {nodes next controls : U64}
    {maximum : Option U64} {owned : Slice U64} {transmissions emissions : U128}
    {events : List Event} {e : Event}
    (run : RustTime.validate.pfc.reserve.origin node nodes next maximum owned
      (transmissions, emissions) controls = ok (.Ok ()))
    (read : maximum.map UScalar.val = (Validated.Forecast.sequences events node.id).max?)
    (pending : e ∈ events) (owner : e.key.origin_node = node.id)
    (wire : EventProof.wire e false = a.frame.event) (old : a.parent = none)
    (controller : route.controller = node.id.val) (first : route.first = next.val) :
    Sent route a := by
  have source : e.key.origin_node.val = a.frame.controller :=
    congrArg (fun e : DaysExecutor.Event => e.key.originNode) wire
  have cursor : e.key.origin_seq.val = a.frame.seq :=
    congrArg (fun e : DaysExecutor.Event => e.key.originSeq) wire
  refine .imported old ?_ ?_
  · rw [← source, owner, controller]
  · rw [← cursor, first]
    exact Validated.Forecast.advanced run read pending owner

/-- The receiver sees the child and descriptor produced on this
channel. Transport of the unchanged child is a scheduler obligation. -/
theorem Sent.of_transmission {routes : Nat → Lane}
    {t : Threshold.Trigger} {r : Threshold.Request} {lane : Threshold.Lane}
    {inventory : Threshold.Inventory} {child : Event} {header : PfcHeader} {count i : Nat}
    (index : r.channel = a.lane)
    (edge : Triggered t r) (source : a.parent = some t.key)
    (delay : (routes r.channel).delay = DaysExecutor.linkDelayNs lane.reverse 64)
    (sent : Threshold.Transmission inventory child header
      (Threshold.deliver r lane (routes r.channel).controller count t.key.timeNs
        ((routes r.channel).first + i)))
    (received : Threshold.FrameView child header a.frame) :
    Sent (routes a.lane) a := by
  have frame := received.unique.unique received sent.frame
  rw [← index]
  refine .generated source ?_ ?_ ?_ ?_ edge <;>
    rw [frame] <;> simp [Threshold.deliver, DaysExecutor.linkArrivalTimeNs, delay]

/-- The child belongs to the actual newly appended suffix. A returned
empty service choice is evaluated on the physical queue and controller
sets after the intervening controls. -/
theorem Missed.of_calls {before out : EventProof.Children} {last : U64} {child : Event}
    {Q C P F : Type} {ops : pfc.host.Queue Q} {controllers : pfc.reception.Controllers C}
    {read : PacketRead P} {flows : FlowRead F} {classes : Switch.KindRead F} {packets : P} {image : F}
    {values : Q → List PayloadId} {q final : Q} {sets : Sets C}
    {mask : LeanGuard.Days.Semantics.Pfc.PauseMask} {xs : HostRole.Packets} {cursor : Nat}
    {node : NodeId} {link : LinkId} {middle rest : List Item}
    (numbered : Numbered a.input a.plan before out last)
    (issued : child ∈ out.val.drop before.val.length) (ready : child.kind = .TxReady)
    (events : Until (EventProof.key child.key) a.after middle
      ⟨mask, xs.map Switch.waiter, none, true, cursor⟩)
    (queue : Deque ops values q)
    (d : Descriptors read flows packets image (values q) xs)
    (labels : Switch.Classified classes image xs) (counts : Counts controllers sets mask)
    (run : pfc.host.ready ops controllers read classes node link q none true
      (some sets) none packets image = ok (.Ok none, final, none, false, none)) :
    Missed a (middle ++ rest) := by
  obtain ⟨suffix, split, same⟩ := numbered.children
  rw [split, List.drop_left] at issued
  have recorded : EventProof.wire child false ∈ a.children := by
    rw [Item.children, ← same]
    exact List.mem_map_of_mem issued
  refine .selection recorded (by simp [EventProof.wire, ready, EventProof.kind]) rfl events ?_
  obtain ⟨_, picked, _, service, selected, _, _⟩ :=
    ready_refines queue d labels counts node link none true cursor
  rw [run] at service
  refine selected.symm.trans ?_
  cases picked with
  | none => rfl
  | some _ => simp [HostRole.ready] at service

end PfcControl.HostWake
