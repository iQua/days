import Proof.Dispatch.SwitchMetered
import Proof.Dispatch.ReadyInput

/-! # A monitored queue written back to its switch

Only the PFC state of each queue matters for publication. In particular
queueing a packet, updating a scheduler and moving the side records do
not change the count used to decide whether to publish a frame. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open AdaptiveProof.Publication (publishPlan requests)
open PfcControl (queuePfc)
open scoped HostArm

theorem publish_same {a b : List image.SwitchQueueState}
    (same : a.map queuePfc = b.map queuePfc) (plan : Option scalar.PfcFramePlan) :
    publishPlan a plan = publishPlan b plan := by
  have size : a.length = b.length := by simpa using congrArg List.length same
  have count (f : scalar.PfcFramePlan) : requests a f = requests b f := by
    let ask := fun (p : Option image.PfcQueueState) =>
      (p.bind fun p => p.ingresses.val.find? (fun m => m.controlled_link == f.header.controlled_link)).any
        fun m => (PfcControl.Admission.monitors m f.header.priority.val).asserted
    have eq := congrArg (List.countP ask) same
    rw [List.countP_map, List.countP_map] at eq
    exact eq
  cases plan <;> simp only [publishPlan, Option.bind_none, Option.bind_some, size, count]

theorem publish_kept {s s' : image.SwitchState} {i : Nat} {q q' : image.SwitchQueueState}
    {p : image.PfcQueueState} (write : s'.queues.val = s.queues.val.set i q')
    (changed : q'.pfc = withPfc q.pfc p) (plan : Option scalar.PfcFramePlan) :
    publishPlan s'.queues.val plan = meteredPlan (s.queues.val.map erase) i (erase q) p plan := by
  apply publish_same
  have erased : (s.queues.val.map erase).map queuePfc = s.queues.val.map queuePfc := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => pfcOf_unrecorded _
  rw [write, List.map_set, List.map_set, erased]
  change (s.queues.val.map queuePfc).set i (pfcOf q'.pfc) =
    (s.queues.val.map queuePfc).set i (pfcOf (withPfc (unrecorded q.pfc) p))
  rw [changed, ← unrecorded_withPfc, pfcOf_unrecorded]

theorem kept_plan {qs : List image.SwitchQueueState} {plan : Option scalar.PfcFramePlan}
    {f : scalar.PfcFramePlan} (sent : publishPlan qs plan = some f) : plan = some f := by
  cases plan with
  | none => cases sent
  | some p =>
    simp only [publishPlan, Option.bind_some] at sent
    split at sent
    · cases sent
    · exact sent

theorem Rooted.homed_at {im : SimulationImage (family (Role H))} {net : image.SimulationImage}
    (rooted : Rooted im net) {bits : SentBits} {x : Rust} (still : HostArm.Still net x)
    {id : event.NodeId} {slot i : Nat} {R : Row Kept} {p : PortRow}
    (mem : (⟨id.val, .switch, slot⟩ : NodeDescriptor) ∈ im.nodes)
    (old : ((hostStorage bits).rows x .switch)[slot]? = some R) (found : R.ports[i]? = some p) :
    Homed net id (atPort R i) := by
  intro q one control
  obtain ⟨ws, at', member⟩ := port_tuning still old found one
  rw [HostArm.wires, List.getElem?_map] at at'
  obtain ⟨s, read, rfl⟩ := Option.map_eq_some_iff.mp at'
  obtain ⟨r, inside, same⟩ := List.mem_map.mp member
  obtain ⟨link, on⟩ := Prod.mk.inj same
  obtain ⟨egress, l, out, look, source⟩ := rooted id slot s mem read r inside ((Prod.mk.inj on).1.trans control)
  exact ⟨egress, l, link.symm.trans out, look, source⟩

end DispatchProof.SwitchArrive
