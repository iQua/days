import Proof.Dispatch.TcpTimeoutArm
import Proof.Dispatch.TickSenders

/-! # The host of a sender

A flow has one sender in the whole image, so its host and its row are determined by the flow. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std RustTime

/-- The host of a sender is the only one with its flow. -/
theorem OneSender.at_host {net : image.SimulationImage} (one : OneSender net) {s s' : image.HostState} {g g' : image.FlowGeneratorState}
    (host : s ∈ net.host_states.val) (gen : g ∈ s.generators.val) (host' : s' ∈ net.host_states.val) (gen' : g' ∈ s'.generators.val)
    (flow : g.flow = g'.flow) : s = s' ∧ g = g' := by
  obtain ⟨i, hostI⟩ := List.mem_iff_getElem?.mp host
  obtain ⟨j, hostJ⟩ := List.mem_iff_getElem?.mp host'
  obtain ⟨p, atP⟩ := List.mem_iff_getElem?.mp gen
  obtain ⟨q, atQ⟩ := List.mem_iff_getElem?.mp gen'
  obtain ⟨rfl, rfl⟩ := one hostI hostJ atP atQ flow
  obtain rfl := Option.some.inj (hostI.symm.trans hostJ)
  exact ⟨rfl, Option.some.inj (atP.symm.trans atQ)⟩

end DispatchProof.HostArm
