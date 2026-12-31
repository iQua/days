import Proof.Accept.Flags
import Proof.Accept.FalconBoot

/-! # A Falcon table activates the shared Swift handlers

The packet-only scan looks for Swift. The host scan detects the outer
table even when its only entries are the Falcon endpoints. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open HostArm (flowOf receiversOf fixedOf)
open FalconProof (senderAt receiverAt)

variable {im : Image} {s : image.HostState} {g : image.FlowGeneratorState}
  {h : image.FalconHandle} {f : image.FlowDescriptor} {tx : falcon.FalconSender}
  {rx : falcon.FalconReceiver} {id : event.FlowId}


theorem empty_tables (run : scalar.image_has_swift im = ok false) :
    ∀ s ∈ im.host_states.val, s.swift_receivers = none := by
  unfold scalar.image_has_swift scalar.swift.image_has_swift at run
  obtain ⟨b, hosts, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  refine fun s ms => scanned (l := im.host_states.deref) (loop := scalar.swift.hosts_have_swift_loop _)
    (P := fun s => s.swift_receivers = none) (fun i check => ?_) hosts s (by simpa using ms)
  rw [scalar.swift.hosts_have_swift_loop] at check
  split at check
  · obtain ⟨x, read, check⟩ := bound check
    obtain ⟨b, flag, check⟩ := bound check
    cases b with
    | true => simp at check
    | false =>
    obtain ⟨j, add, check⟩ := bound check
    refine .inr ⟨x, j, read, ?_, add, check⟩
    cases found : x.swift_receivers with
    | none => rfl
    | some table => simp [scalar.swift.host_has_swift, found, core.option.Option.is_some] at flag
  · exact .inl ‹_›

theorem FalconRows.requires_swift (rows : FalconRows im) (run : scalar.image_has_swift im = ok false)
    (active : OnSpec.Falcon.Active im) : False := by
  obtain ⟨s, ms, g, mg, h, tag⟩ := active
  obtain ⟨i, at'⟩ := List.getElem?_of_mem mg
  obtain ⟨_, _, _, _, found, _⟩ := rows.pairs s ms i g at' h tag
  rw [empty_tables run s ms] at found
  cases found

theorem FalconRows.no_packets (rows : FalconRows im) (lone : Start.Lone im)
    (run : scalar.image_has_swift im = ok false) (q : Packet) (mq : q ∈ im.initial_packets.val) :
    SwitchArm.falconPacket q.kind = false := by
  cases is : SwitchArm.falconPacket q.kind with
  | false => rfl
  | true =>
    obtain ⟨s, ms, g, mg, _, fal⟩ := rows.senders lone q mq is
    exact (rows.requires_swift run ⟨s, ms, g, mg, fal⟩).elim

end DispatchProof.Accept
