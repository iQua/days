import Proof.Dispatch.OnSpec.PfcMeasures

/-! # The memory and route of the actual arrival

Use the same switch state for the comparison and admission. Read
the updated memory even when the arrival is subsequently dropped. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Site)
open RailSpec (Node)

def engineAt (x : Rust) (slot : U32) : Option adaptive.AdaptiveState :=
  (memories x).bind fun table => table.val[slot.val]?

variable {H M A Y : Type} {r : Setting H M A Y} {a : Arrival}
    {before : MachineState Rows} {v : View} {owner : Nat} {out : Node}
    {old value : U32} {x w y : Rust} {plan : spray.SprayImage} {n : image.NodeDescriptor}

theorem engine_present (net : Network r plan) (point : Point r.net plan n)
    (sync : Synced r.image r.shape x before) :
    ∃ st, engineAt x n.state_slot = some st ∧
      ∀ ports, (asSwitch n.state_slot ports st).valid (model plan.fabric) := by
  have trace : r.During x before := sync.valid.2.2.2.2.2.2.2.2.2
  have still : HostArm.Still r.net x := trace.still
  have active := still.sprays
  rw [net.checked.present] at active
  obtain ⟨rt, here⟩ := Option.isSome_iff_exists.mp active
  obtain ⟨ss, row⟩ := point.state
  obtain ⟨st, found, valid⟩ := still.choosing.memory plan rt n.state_slot ss
    (by rw [still.image]; exact net.checked) here (by rw [still.image]; exact row)
  exact ⟨st, by simp only [engineAt, memories, here, Option.map_some, Option.bind_some, found], valid⟩

theorem route_at (net : Network r a.plan) (point : Point r.net a.plan a.node)
    (sync : Synced r.image r.shape a.x before)
    (member : (⟨owner, .switch, a.node.state_slot.val⟩ : NodeDescriptor) ∈ r.image.nodes)
    (state : v = before.localState ⟨owner, .switch, a.node.state_slot.val⟩)
    (slot : a.slot.val = a.node.state_slot.val)
    (runtime : a.x.spray = some a.runtime)
    (row : a.runtime.switches.val[a.node.state_slot.val]? = some a.st)
    (rule : Steering a w old value out) (kept : memories y = memories w) :
    let site := siteOf r a.plan owner a.node.state_slot.val
    let ports := readAt site v queue AdaptiveSpec.emptyPort
    engineAt a.x a.node.state_slot = some a.st ∧
      ∃ next, engineAt y a.node.state_slot = some next ∧
        (a.sw ports).route (model a.plan.fabric) r.net.seed.val (target a) =
          some (out, asSwitch a.node.state_slot ports next) := by
  intro site ports
  have trace : r.During a.x before := sync.valid.2.2.2.2.2.2.2.2.2
  have still : HostArm.Still r.net a.x := trace.still
  have here : engineAt a.x a.node.state_slot = some a.st := by
    simp only [engineAt, memories, runtime, Option.map_some, Option.bind_some, row]
  refine ⟨here, ?_⟩
  cases rule with
  | direct _ route _ same =>
    exact ⟨a.st, by rw [engineAt, kept, same]; exact here, by rw [← still.image]; exact route ports⟩
  | @compared i j p next _ eq compare write =>
    refine ⟨next, ?_, ?_⟩
    · obtain ⟨ps, _, _, same⟩ := write.changed
      rw [engineAt, kept, same, memories]
      simp only [Option.map_some, Option.bind_some, alloc.vec.Vec.set_val_eq, ← slot,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp write.record).1]
    · rw [eq, ← still.image]
      exact write.toPoll.route (measured_ports net point sync member state slot write.toPoll compare)

end DispatchProof.OnSpec.Adaptive.Pause
