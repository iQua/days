import Proof.Adaptive.Completions
import Proof.Dispatch.Owners

/-! # The completions of an adaptive switch, from the checks of the validator alone -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof

/-- No packet is served at two ports of a switch, from a successful `ownership::unique_payloads`. -/
theorem busy_apart {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState}
    {switches : Slice image.SwitchState} {events : Slice event.Event}
    (run : validate.ownership.unique_payloads nodes hosts switches events = ok (.Ok ()))
    {n : image.NodeDescriptor} (mem : n ∈ nodes.val) (kind : n.kind = .Switch) {ss : image.SwitchState}
    (state : switches.val[n.state_slot.val]? = some ss) : (busy ss).Nodup := by
  have once := (Owners.unique_payloads run).1
  have one : ((Owners.switchHeld ss).map Prod.fst).Nodup := by
    unfold Owners.allHeld at once
    rw [List.map_flatMap, List.nodup_flatMap] at once
    simpa [Owners.nodeHeld, kind, state] using once.1 n mem
  have part : ((busy ss).map (·.val)).Sublist ((Owners.switchHeld ss).map Prod.fst) := by
    unfold busy Owners.switchHeld
    generalize ss.queues.val = queues
    induction queues with
    | nil => simp
    | cons q queues ih =>
      rw [List.flatMap_cons, List.map_append]
      cases serving : q.in_service with
      | none =>
        rw [List.filterMap_cons_none serving]
        exact ih.trans (List.sublist_append_right _ _)
      | some p =>
        rw [List.filterMap_cons_some serving, List.map_cons, ← List.singleton_append]
        refine List.Sublist.append ?_ ih
        simp [Owners.held]
  exact (one.sublist part).of_map _

/-- **A busy port of an accepted adaptive switch has exactly one completion, and an idle port has none.** -/
theorem accepted_port_completions {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState}
    {switches : Slice image.SwitchState} {events : Slice event.Event}
    (services : validate.placement.switch_service_events nodes hosts switches events = ok (.Ok ()))
    (owners : validate.ownership.unique_payloads nodes hosts switches events = ok (.Ok ()))
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), nodes.val[i]? = some d → d.id.val = i)
    (declared : ∀ e ∈ events.val, e.target.val < nodes.val.length)
    {n : image.NodeDescriptor} (mem : n ∈ nodes.val) (kind : n.kind = .Switch) {ss : image.SwitchState}
    (state : switches.val[n.state_slot.val]? = some ss) :
    (∀ q ∈ ss.queues.val, ∀ p, q.in_service = some p →
      ∃ e, (completionsAt events.val n.id).filter (·.payload = p) = [e]) ∧
    ∀ e ∈ completionsAt events.val n.id,
      ∃! i : Nat, (ss.queues.val[i]?).bind image.SwitchQueueState.in_service = some e.payload :=
  have apart := busy_apart owners mem kind state
  port_completions (completions_ports services dense declared mem kind state apart).1 apart

end AdaptiveProof
