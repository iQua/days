import Proof.Dispatch.OnSpec.PfcRow
import Proof.Dispatch.OnSpec.PfcTable

/-! # Every routing sample reads the same PFC port

Pausing changes eligibility, never the amount contributed by a
waiting copy. In service use the size of the transmitted descriptor. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Site)
open RailSpec (Node)

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {slot owner j : Nat} {id : event.LinkId} {n : Node}
    {x : Rust} {before : MachineState Rows} {v : View} {q : image.SwitchQueueState}
    {s : image.SwitchState} {a : Arrival} {m i k p : U32} {next : adaptive.AdaptiveState}

def loadOf (port : QueueSpec.Port) := port.depth + (port.busy.map (·.bytes)).getD 0

theorem Snapshot.load (snap : Snapshot x q v) (s : image.SwitchState) :
    loadOf (queue (erase q) v) = loadOf (view x s q) := by
  have len : v.privateState.waiting.length = v.serviceQueue.length := by
    simp only [snap.copies, snap.ids, seenOf, List.length_map]
  have depth : (queue (erase q) v).depth = (view x s q).depth := by
    rw [(lengths (q := erase q) (via := fun _ => none) len).2.1, snap.copies, seen_volume]
    rfl
  rw [loadOf, loadOf, depth]
  congr 1
  simp only [queue, AdaptiveArm.view, snap.serving, snap.busy]
  cases q.in_service with
  | none => rfl
  | some id =>
    cases read : packets x id.val <;> simp only [Option.map_some, Option.toList_some, List.head?_cons,
      List.map_singleton, Option.join_some, Option.bind_some, inFlight, read] <;> rfl

theorem Poll.label (poll : Poll a i k p next) (shape : Shape a.plan.fabric)
    (joined : Completion.Joined a.x.image a.plan.fabric)
    (asked : Asked a i k m) (link : Cable a m id) :
    portName a.plan.fabric (endsOf a.x.image) a.node.state_slot.val id = .switch m.val := by
  obtain ⟨_, l, _, _, edge, ends⟩ := uplink_refines (p := m) (s := a.node.state_slot) (d := a.ends.last)
    (wiring shape joined.wired) poll.many (poll.candidate asked)
  cases Completion.same (link.1.symm.trans edge)
  exact named ends

end DispatchProof.OnSpec.Adaptive.Pause
