import Proof.Dispatch.OnSpec.PfcLoad

/-! # Comparing sampled and remembered ports before admission -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Site)
open RailSpec (Node)

variable {H M A Y : Type} {r : Setting H M A Y} {a : Arrival}
    {before : MachineState Rows} {v : View} {owner : Nat}
    {m i k p : U32} {next : adaptive.AdaptiveState} {ports : Node → QueueSpec.Port}

theorem measured_ports (net : Network r a.plan) (point : Point r.net a.plan a.node)
    (sync : Synced r.image r.shape a.x before)
    (member : (⟨owner, .switch, a.node.state_slot.val⟩ : NodeDescriptor) ∈ r.image.nodes)
    (state : v = before.localState ⟨owner, .switch, a.node.state_slot.val⟩)
    (slot : a.slot.val = a.node.state_slot.val)
    (poll : Poll a i k p next) (compared : Comparison a i k p next ports) :
    let site := siteOf r a.plan owner a.node.state_slot.val
    Measures a i k (a.sw (readAt site v queue AdaptiveSpec.emptyPort)).load := by
  intro site m asked n read
  obtain ⟨l, sw, j, q, cable, atSlot, found, out, _, port⟩ := compared.measured m asked
  rw [slot] at atSlot
  have trace : r.During a.x before := sync.valid.2.2.2.2.2.2.2.2.2
  have still : HostArm.Still r.net a.x := trace.still
  have label := Poll.label poll point.shape (show Completion.Joined a.x.image a.plan.fabric by
    rw [still.image]; exact net.woven.joined) asked cable
  rw [still.image] at label
  obtain ⟨snap, _⟩ := snapshot net.switching sync member state atSlot found
  obtain ⟨s, row, queues, _⟩ := switch_at sync member
  cases row.symm.trans atSlot
  have hit : v.privateState.rest.queues[j]? = some (erase q) := by
    rw [state, queues, List.getElem?_map, found]; rfl
  have here : site.ports[j]? = some (.switch m.val) := by
    rw [← label]
    exact (wired_at net sync member state).named hit (id := l) out
  have distinct := ports_distinct net.ids point.shape net.woven.joined owner a.node.state_slot.val
  rw [← compared.reads m asked n read]
  change loadOf (readAt site v queue AdaptiveSpec.emptyPort (.switch m.val)) =
    loadOf (ports (.switch m.val))
  rw [port, read_here distinct here hit]
  exact snap.load _

end DispatchProof.OnSpec.Adaptive.Pause
