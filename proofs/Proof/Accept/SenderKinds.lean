import Proof.Accept.Accepted

/-! # The timer packet of a queue pair gives its transport

The timer packet of a queue pair is a packet of the image (`Tokens`). `packets::packet` asks for each timer packet who owns it (`ownToken`): a
RoCE or HPCC sender, or one of the endpoints of a Swift or Falcon pair. So the kind of the packet
gives the transport of the pair (`Accepted.kinds`). In particular, a timer packet of Swift belongs to no sender of another transport
(`Accepted.swift_typed`). The multicore engine needs this: a worker without Swift handles its timers with the common handlers. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open DispatchProof.Start Model Completion SwitchArm HostArm

variable {im : Image} {last : Notes}

/-- The premises that all runs need of the image. -/
theorem Accepted.passed {HPCC SPRAY SWIFT TRIM : Bool} (a : Accepted HPCC SPRAY SWIFT TRIM im last) : ∃ via, Start.Passed im via := by
  have p := a.premises.1
  cases SWIFT with
  | false => exact ⟨_, p.toPassed⟩
  | true => obtain ⟨rfl, p⟩ := p; exact ⟨_, p.toPassed⟩

/-- **The timer packet of a queue pair is of the kind of its transport.** -/
theorem Accepted.kinds {HPCC SPRAY SWIFT TRIM : Bool} (a : Accepted HPCC SPRAY SWIFT TRIM im last) {via : Wiring.Choices} (p : Start.Passed im via)
    {s : image.HostState} (hs : s ∈ im.host_states.val) {g : image.FlowGeneratorState} (mg : g ∈ s.generators.val) {token : event.PayloadId}
    (is : Start.tokenOf g = some token) : ∃ d ∈ im.initial_packets.val, d.id = token ∧ kindOf d.kind = .rocePacingTimer ∧
      ((∃ r, d.kind = .RocePacingTimer ∧ g.kind = .Roce r) ∨ (∃ q, d.kind = .HpccPacingTimer ∧ g.kind = .Hpcc q) ∨
        (∃ q, (d.kind = .SwiftPacingTimer ∨ d.kind = .SwiftDrainTimer) ∧ g.kind = .Swift q) ∨
        (∃ h, d.kind = .FalconPacingTimer ∧ g.kind = .Falcon h)) := by
  obtain ⟨d, md, label, flow, timer, correct⟩ := p.tokens s hs g mg token is
  refine ⟨d, md, label, timer, ?_⟩
  rcases a.timer_transport hs mg md flow timer with one | two | three | ⟨h, _, tag⟩ | ⟨_, _, tcp⟩
  · exact .inl one
  · exact .inr (.inl two)
  · exact .inr (.inr (.inl three))
  · exact .inr (.inr (.inr ⟨h, correct h tag, tag⟩))
  · simp [Start.tokenOf, tcp] at is

/-- **A queue pair whose timer packet is of the kind of Swift is a Swift sender**, in the state that `new` returns. -/
theorem Accepted.swift_typed {HPCC SPRAY SWIFT TRIM : Bool} (a : Accepted HPCC SPRAY SWIFT TRIM im last) {mode : scalar.ObservationMode} {x : Start.State} (start : Start.Starts im mode x) {s : image.HostState} (hs : s ∈ im.host_states.val) {g : image.FlowGeneratorState} (mg : g ∈ s.generators.val)
    {token : event.PayloadId} (is : Start.tokenOf g = some token) {u : Option Nat × Packet} (held : SwitchArm.content x token.val = some u)
    (swift : u.2.kind = .SwiftPacingTimer) : ∃ q, g.kind = .Swift q := by
  obtain ⟨_, p⟩ := a.passed
  obtain ⟨d, md, label, _, kinds⟩ := a.kinds p hs mg is
  obtain ⟨e, stored, held⟩ := Option.bind_eq_some_iff.mp held
  obtain ⟨mem, same, _⟩ := start.entry stored
  split at held
  · cases held
  cases held
  have eq : e.descriptor = d := List.inj_on_of_nodup_map p.packets (image_packet mem) md (same.trans (congrArg UScalar.val label).symm)
  subst eq
  obtain ⟨_, kind, _⟩ | ⟨_, kind, _⟩ | ⟨q, _, is⟩ | ⟨_, kind, _⟩ := kinds
  · cases swift.symm.trans kind
  · cases swift.symm.trans kind
  · exact ⟨q, is⟩
  · cases swift.symm.trans kind

/-- **The pacing token of Falcon belongs to a Falcon sender**, in the state that `new` returns. -/
theorem Accepted.falcon_typed {HPCC SPRAY SWIFT TRIM : Bool} (a : Accepted HPCC SPRAY SWIFT TRIM im last) {mode : scalar.ObservationMode} {x : Start.State} (start : Start.Starts im mode x) {s : image.HostState} (hs : s ∈ im.host_states.val) {g : image.FlowGeneratorState} (mg : g ∈ s.generators.val)
    {token : event.PayloadId} (is : Start.tokenOf g = some token) {u : Option Nat × Packet} (held : SwitchArm.content x token.val = some u)
    (falcon : u.2.kind = .FalconPacingTimer) : ∃ h, g.kind = .Falcon h := by
  obtain ⟨_, p⟩ := a.passed
  obtain ⟨d, md, label, _, kinds⟩ := a.kinds p hs mg is
  obtain ⟨e, stored, held⟩ := Option.bind_eq_some_iff.mp held
  obtain ⟨mem, same, _⟩ := start.entry stored
  split at held
  · cases held
  cases held
  have eq : e.descriptor = d := List.inj_on_of_nodup_map p.packets (image_packet mem) md (same.trans (congrArg UScalar.val label).symm)
  subst eq
  obtain ⟨_, kind, _⟩ | ⟨_, kind, _⟩ | ⟨_, kind | kind, _⟩ | ⟨h, _, is⟩ := kinds
  · cases falcon.symm.trans kind
  · cases falcon.symm.trans kind
  · cases falcon.symm.trans kind
  · cases falcon.symm.trans kind
  · exact ⟨h, is⟩

end DispatchProof.Accept
