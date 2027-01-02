import Proof.Dispatch.OnSpec.PfcSite
import Proof.Dispatch.OnSpec.AdaptiveAir

/-! # The same ports throughout the run

The order of the queues in the decoded switch is exactly the order
of the outgoing links. This also covers the implicit single queue. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Site)
open RailSpec (Node)
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {slot owner j : Nat} {id : event.LinkId} {n : Node}
    {x : Rust} {before : MachineState Rows} {v : View} {q : image.SwitchQueueState}

def WiredAt (im : image.SimulationImage) (slot : Nat) (v : View) : Prop :=
  v.privateState.rest.queues.map (·.egress_link) = (outputs im slot).map some

theorem wired_at (net : Network r plan) (sync : Synced r.image r.shape x before)
    (member : (⟨owner, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes)
    (state : v = before.localState ⟨owner, .switch, slot⟩) :
    WiredAt r.net slot v := by
  obtain ⟨s, read, queues, _⟩ := switch_at sync member
  have real : Real (hostStorage r.values.sent) x := sync.valid.2.2.1
  have all := real.single
  have trace : r.During x before := sync.valid.2.2.2.2.2.2.2.2.2
  have still : HostArm.Still r.net x := trace.still
  rw [still.image] at all
  have inventory := (Routing.Inventory.ports net.on).mp all slot s read
  rw [WiredAt, state, queues, List.map_map]
  exact inventory

theorem WiredAt.length (row : WiredAt r.net slot v) (plan : spray.SprayImage) (owner : Nat) :
    v.privateState.rest.queues.length = (siteOf r plan owner slot).ports.length := by
  have len := congrArg List.length row
  simpa only [List.length_map, siteOf, names] using len

theorem WiredAt.link {im : image.SimulationImage} (row : WiredAt im slot v)
    (found : v.privateState.rest.queues[j]? = some q) :
    ∃ l, (outputs im slot)[j]? = some l ∧ q.egress_link = some l := by
  have at' := congrArg (·[j]?) row
  simp only [List.getElem?_map, found, Option.map_some] at at'
  obtain ⟨l, hit, same⟩ := Option.map_eq_some_iff.mp at'.symm
  exact ⟨_, hit, same.symm⟩

theorem WiredAt.named (row : WiredAt r.net slot v)
    (found : v.privateState.rest.queues[j]? = some q) (out : q.egress_link = some id) :
    (siteOf r plan owner slot).ports[j]? = some (portName plan.fabric (endsOf r.net) slot id) := by
  obtain ⟨l, link, which⟩ := row.link found
  cases which.symm.trans out
  exact port_at link

theorem WiredAt.control (row : WiredAt r.net slot v)
    (found : v.privateState.rest.queues[j]? = some q) (out : q.egress_link = some id)
    (port : (siteOf r plan owner slot).ports[j]? = some n) :
    (siteOf r plan owner slot).port id.val = some n := by
  obtain ⟨l, link, which⟩ := row.link found
  cases which.symm.trans out
  exact sitePort link port

end DispatchProof.OnSpec.Adaptive.Pause
