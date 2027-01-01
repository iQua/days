import Proof.Dispatch.OnSpec.PfcServed
import Proof.Dispatch.OnSpec.PfcRoute
import Proof.Dispatch.OnSpec.AdaptivePath

/-! # The selected descriptor belongs to a waiting copy in this visit -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof ControlFrame
open AdaptivePfcSpec (Site State)
open PfcControl
open PfcControl.SwitchRole (Traffic children)
open RailSpec (Node)
open AdaptiveArm

variable {H M A Y : Type} {r : Setting H M A Y}
    {v w : View} {qs : List image.SwitchQueueState} {j : Nat} {a : Raw} {seq : U64}
    {events : List DaysExecutor.Event} {b : Transmission} {q : image.SwitchQueueState}
    {st : State} {site : Site} {n : Node} {via : HostArm.Paths} {u : Threshold.Update}
    {x : Rust} {s : View} {before : MachineState Rows} {owner slot : Nat}
    {plan : spray.SprayImage}

theorem local_member {id : Nat} (ok : Aligned s) (mem : id ∈ (localAt s j).serviceQueue) :
    id ∈ s.serviceQueue := by
  unfold localAt at mem
  cases layout : s.privateState.layout with
  | none => rw [layout] at mem; exact mem
  | some ps =>
    simp only [layout] at mem
    cases found : ps[j]? with
    | none => rw [found] at mem; exact mem
    | some p =>
      rw [found] at mem
      rw [(ok ps layout).1, PortRow.around found]
      exact List.mem_append_right _ (List.mem_append_left _ (show id ∈ p.queue from mem))

theorem Launched.stored (go : Launched r qs j v w a seq events b) (snap : Snapshot x q v) :
    ∃ e, packets x b.service.payload.val = some e ∧
      b.descriptor = { e.descriptor with ecn_marked := false } := by
  have at' := go.atIndex
  have wait := go.packet
  rw [snap.ids, List.getElem?_map] at at'
  obtain ⟨id, read, payload⟩ := Option.map_eq_some_iff.mp at'
  rw [snap.copies, seenOf, List.getElem?_map, read, Option.map_some, payload] at wait
  cases stored : packets x b.service.payload.val with
  | none => rw [stored] at wait; cases wait
  | some e =>
    rw [stored] at wait
    exact ⟨e, rfl, (Prod.mk.inj (Option.some.inj (Option.some.inj wait))).2.symm⟩

theorem Launched.live (go : Launched r qs j (localAt s j) w a seq events b)
    (net : Network r plan) (sync : Synced r.image r.shape x before)
    (member : (⟨owner, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes)
    (state : s = before.localState ⟨owner, .switch, slot⟩)
    (found : s.privateState.rest.queues[j]? = some q) :
    ∃ e, packets x b.service.payload.val = some e ∧
      b.descriptor = { e.descriptor with ecn_marked := false } ∧
      Trip.Follows (Trip.Shares r.net) (.outgoing owner) (chosenPath true x b.service.payload.val)
        (r.values.chosen b.service.payload.val) := by
  obtain ⟨sw, row, queues, _⟩ := switch_at sync member
  rw [state, queues, List.getElem?_map] at found
  obtain ⟨p, hit, _⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨snap, _⟩ := snapshot net.switching sync member state row hit
  obtain ⟨e, stored, same⟩ := go.stored snap
  refine ⟨_, stored, same, (net.onPath sync).waiting _ member _ ?_⟩
  rw [← state]
  exact local_member (state ▸ aligned sync member) (List.mem_of_getElem? go.atIndex)

end DispatchProof.OnSpec.Adaptive.Pause
