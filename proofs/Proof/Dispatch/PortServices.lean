import Proof.Dispatch.Placed
import Proof.Dispatch.PortInventory
import Proof.Dispatch.Slots
import Proof.Adaptive.Served

/-! # The service-event check actually run by the validator

The host part is common to both checks. An adaptive switch can have any
number of simultaneous services, identified by payload. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime Start Owners SwitchArm

namespace Placed

private theorem pending_at {events : List Ev} {e : Ev} {n : event.NodeId} :
    e ∈ AdaptiveProof.completionsAt events n ↔
      e ∈ events ∧ e.kind = .TxComplete ∧ e.target.val = n.val := by
  have eq : e.target = n ↔ e.target.val = n.val := ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  cases kind : e.kind <;> simp [AdaptiveProof.completionsAt, AdaptiveProof.completes, kind, eq]

theorem switch_service_events {nodes : Slice image.NodeDescriptor} {hosts : Slice image.HostState}
    {switches : Slice image.SwitchState} {events : Slice Ev}
    (run : validate.placement.switch_service_events nodes hosts switches events = ok (.Ok ()))
    (owners : validate.ownership.unique_payloads nodes hosts switches events = ok (.Ok ()))
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), nodes.val[i]? = some d → d.id.val = i)
    (declared : ∀ e ∈ events.val, e.target.val < nodes.val.length)
    (slots : Slots.Exact .Switch nodes.val switches.val.length)
    {d : image.NodeDescriptor} (own : d ∈ nodes.val) (p : Nat) :
    (p, false) ∈ nodeHeld hosts.val switches.val d ↔
      ∃ e ∈ events.val, e.kind = .TxComplete ∧ e.target.val = d.id.val ∧ e.payload.val = p := by
  cases kind : d.kind with
  | Host =>
    unfold validate.placement.switch_service_events at run
    dsimp only at run
    obtain ⟨counts, build, run⟩ := bound run
    obtain ⟨_, atHosts, run⟩ := bound run
    obtain ⟨_, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem own
    have found := List.getElem?_eq_getElem inside
    obtain ⟨h, s, read, count, serves⟩ := host_ports _ rfl atHosts j _ (by simp) found kind
    simp only [nodeHeld, kind, read, Option.elim_some, hostHeld, served_iff]
    exact (services build).served (nodes := nodes) (events := events) inside
      (by simpa [alloc.vec.Vec.deref, Slice.from_val] using count) serves (dense _ _ found) declared p
  | Switch =>
    have inside : d.state_slot.val < switches.val.length :=
      (slots.2 _).mp (List.mem_filterMap.mpr ⟨d, own, by rw [kind]; rfl⟩)
    have at_s := List.getElem?_eq_getElem inside
    have both := AdaptiveProof.accepted_port_completions run owners dense declared own kind at_s
    simp only [nodeHeld, kind, at_s, Option.elim_some, switchHeld, List.mem_flatMap, served_iff]
    constructor
    · rintro ⟨q, member, v, has, rfl⟩
      obtain ⟨e, sole⟩ := both.1 q member v has
      obtain ⟨pending, same⟩ := List.mem_filter.mp (sole.symm ▸ List.mem_singleton_self e)
      obtain ⟨mem, done, target⟩ := pending_at.mp pending
      exact ⟨e, mem, done, target, congrArg (·.val) (of_decide_eq_true same)⟩
    · rintro ⟨e, mem, done, target, rfl⟩
      obtain ⟨i, found, _⟩ := both.2 e (pending_at.mpr ⟨mem, done, target⟩)
      obtain ⟨q, at_q, has⟩ := Option.bind_eq_some_iff.mp found
      exact ⟨q, List.mem_of_getElem? at_q, _, has, rfl⟩

end Placed

namespace Start

/-- Rust selects the service check by policy, including when a particular
    switch has exactly one port in an adaptive image. -/
def Services (im : Image) : Prop :=
  (if Routing.adaptive im then validate.placement.switch_service_events else validate.placement.service_events)
    im.nodes.deref im.host_states.deref im.switch_states.deref im.initial_events.deref = ok (.Ok ())

theorem Services.one {im : Image} (ordinary : Routing.adaptive im = false) :
    Services im ↔ validate.placement.service_events im.nodes.deref im.host_states.deref
      im.switch_states.deref im.initial_events.deref = ok (.Ok ()) := by simp [Services, ordinary]

theorem Services.ports {im : Image} (adaptive : Routing.adaptive im = true) :
    Services im ↔ validate.placement.switch_service_events im.nodes.deref im.host_states.deref
      im.switch_states.deref im.initial_events.deref = ok (.Ok ()) := by simp [Services, adaptive]

end Start

end DispatchProof
