import Proof.Accept.Accepted

/-! # The timer packet of a queue pair gives its transport

The timer packet of a queue pair is a packet of the image (`Tokens`). `packets::packet` asks for each timer packet who owns it (`ownToken`): a
RoCE sender, a Swift sender, a Swift receiver, or an HPCC sender for a packet of the kind `HpccPacingTimer`. So the kind of the packet
gives the transport of the pair (`Accepted.kinds`). In particular, a timer packet of Swift belongs to no sender of another transport
(`Accepted.swift_typed`). The multicore engine needs this: a worker without Swift handles its timers with the common handlers. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open DispatchProof.Start Model Completion SwitchArm HostArm

variable {im : Image} {last : Notes}

/-- **Each timer packet of the image has an owner**, or it is of the kind of a compute stage. -/
theorem Noted.owned (noted : Noted im last) : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer →
    ∃ f : image.FlowDescriptor, f.id = d.flow ∧ ownToken im (d, f) = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, run, _⟩ := noted
  intro d mem timer
  obtain ⟨x, y, _, _, _, here, _⟩ := (packets_run run).each d mem
  have token : image.PacketKind.is_timer_token d.kind = ok true := by cases k : d.kind <;> rw [k] at timer <;> first | rfl | cases timer
  unfold Judged validate.packets.packet at here
  obtain ⟨own, _, here⟩ := Completion.bound here
  cases own with
  | true =>
    obtain ⟨data, is, here⟩ := Completion.bound here
    cases data with
    | false => simp at here
    | true =>
    unfold validate.senders.compute_token at is
    obtain ⟨_, _, is⟩ := Completion.bound is
    split at is
    · split at is
      · obtain ⟨plain, kind, is⟩ := Completion.bound is
        cases plain with
        | false => simp at is
        | true => cases k : d.kind with
          | Data => rw [k] at timer; cases timer
          | _ => rw [k] at kind; exact nomatch Completion.same kind
      · simp at is
    · simp at is
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at here
  obtain ⟨odd, _, here⟩ := Completion.bound here
  cases odd with
  | true => simp at here
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, token, bind_ok, reads] at here
  split at here
  all_goals
    obtain ⟨o, look, here⟩ := Completion.bound here
    cases o with
    | none => simp at here
    | some f =>
    refine ⟨f, (Wiring.flow_known (flow_at_iff look rfl)).2, ?_⟩
    cases owns : ownToken im (d, f) with
    | true => rfl
    | false =>
    exfalso
    simp only [owns, Bool.false_eq_true, ↓reduceIte] at here
    split at here
    · obtain ⟨may, _, here⟩ := Completion.bound here
      split at here <;> simp_all
    · simp_all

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
        ∃ q, (d.kind = .SwiftPacingTimer ∨ d.kind = .SwiftDrainTimer) ∧ g.kind = .Swift q) := by
  obtain ⟨d, md, label, flow, timer⟩ := Senders.tokens a.tokened s hs g mg token is
  obtain ⟨f, id, owns⟩ := a.packets.owned d md timer
  refine ⟨d, md, label, timer, ?_⟩
  have single : ∀ t ∈ im.host_states.val, ∀ g' ∈ t.generators.val, g'.flow = f.id → g' = g := fun t ht g' mg' eq => by
    obtain ⟨i, hs⟩ := List.getElem?_of_mem hs
    obtain ⟨j, ht⟩ := List.getElem?_of_mem ht
    obtain ⟨m, mg⟩ := List.getElem?_of_mem mg
    obtain ⟨n, mg'⟩ := List.getElem?_of_mem mg'
    obtain ⟨rfl, rfl⟩ := Senders.lone p.ids p.exact.1 p.sends hs ht mg mg' (flow.symm.trans (id.symm.trans eq.symm))
    cases Option.some.inj (hs.symm.trans ht)
    exact Option.some.inj (mg'.symm.trans mg)
  have sent : ∀ {k : image.FlowGeneratorKind}, (senderOf im f.id).map (·.1.kind) = some k → g.kind = k := fun {k} found => by
    obtain ⟨sender, look, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨t, ht, _, mg', rfl, eq⟩ := sender_found look
    exact single t ht _ mg' eq ▸ rfl
  unfold ownToken at owns
  cases kind : d.kind <;> rw [kind] at timer <;> simp only [kind] at owns <;> cases timer
  case SwiftDrainTimer =>
    obtain ⟨r, mr, eq⟩ := List.any_eq_true.mp owns
    obtain ⟨t, ht, mr⟩ := List.mem_flatMap.mp mr
    obtain ⟨u, hu, g', mg', q', own, swift, _⟩ := a.vetted.receivers t ht r mr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
    exact .inr (.inr ⟨q', .inr rfl, single u hu g' mg' (own.trans eq.1) ▸ swift⟩)
  all_goals
    cases found : (senderOf im f.id).map (·.1.kind) with
    | none => simp [found] at owns
    | some k => cases k <;> simp [found] at owns; simp [sent found]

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
  obtain ⟨_, kind, _⟩ | ⟨_, kind, _⟩ | ⟨q, _, is⟩ := kinds
  · cases swift.symm.trans kind
  · cases swift.symm.trans kind
  · exact ⟨q, is⟩

end DispatchProof.Accept
