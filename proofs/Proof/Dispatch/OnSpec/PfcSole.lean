import Proof.Dispatch.OnSpec.PfcIngress

/-! # The path egress at a switch with a single queue -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Site)
open RailSpec (Node)

theorem output_of_passage {im : image.SimulationImage} {pick : Arrival}
    {old value : U32} {u z : Trip.Path} {k : Nat} {id : event.LinkId} {out : Node}
    (pass : Passage im pick old value u z k id out)
    (point : Point im pick.plan pick.node) (joined : Completion.Joined im pick.plan.fabric) :
    id ∈ outputs im pick.node.state_slot.val := by
  obtain ⟨l, found, home⟩ := egress_of_passage pass point joined
  obtain ⟨mem, label⟩ := Wiring.link_known found
  rw [Start.slice_val] at mem
  have row := point.placing.at' point.member
  have index : (UScalar.cast .Usize pick.node.id).val = pick.node.id.val := by
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    have low := (List.getElem?_eq_some_iff.mp row).1
    have bound := (Slice.len im.nodes.deref).hBounds
    have len : (Slice.len im.nodes.deref).val = im.nodes.deref.val.length := Slice.len_val _
    rw [len, Start.slice_val] at bound
    exact low.trans bound
  refine List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨mem, ?_⟩, label⟩
  rw [AdaptiveProof.Leaves, home, index, row]
  have switch := point.switch
  generalize pick.node = n at switch ⊢
  obtain ⟨_, k, _⟩ := n
  change k = .Switch at switch
  simp [switch]

theorem sole_egress {im : image.SimulationImage} {slot : Nat} {s : View} {id : event.LinkId}
    (wired : WiredAt im slot s) (one : s.privateState.rest.queues.length = 1)
    (member : id ∈ outputs im slot) :
    ∃ q, s.privateState.rest.queues[0]? = some q ∧ q.egress_link = some id := by
  obtain ⟨q, sole⟩ := List.length_eq_one_iff.mp one
  have has : some id ∈ s.privateState.rest.queues.map (·.egress_link) := by
    rw [wired]; exact List.mem_map_of_mem member
  rw [sole] at has ⊢
  exact ⟨q, rfl, (List.mem_singleton.mp has).symm⟩

end DispatchProof.OnSpec.Adaptive.Pause
