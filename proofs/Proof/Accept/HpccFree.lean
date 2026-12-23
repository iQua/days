import Proof.Accept.Accepted
import Proof.Dispatch.OnSpec.SwiftTimers

/-! # An accepted image for a run with Swift has no HPCC sender

The token of an HPCC sender is a packet of the image (`Tokens`). `packets::packet` asks for each timer packet who owns it (`ownToken`): a
RoCE sender, a Swift sender, a Swift receiver, or an HPCC sender for a packet of the kind `HpccPacingTimer`. A run with Swift has no packet
of that kind. So `accepted_swift_on_spec` has no premise about HPCC senders of its own. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open DispatchProof.Start Model Completion SwitchArm HostArm

variable {im : Image} {last : Notes}

/-- **Each timer packet of the image has an owner**, or it is of the kind of a compute stage. -/
theorem Noted.owned (noted : Noted im last) : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer →
    ∃ f : image.FlowDescriptor, f.id = d.flow ∧ ownToken im (d, f) = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, run, _⟩ := noted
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

/-- **The image of a run with Swift has no HPCC sender.** -/
theorem Accepted.hpcc_free {HPCC SPRAY : Bool} (a : Accepted HPCC SPRAY true im last) : OnSpec.HpccFree im := by
  obtain ⟨_, _, p⟩ := a.premises.1
  intro s hs g mg q is
  obtain ⟨d, md, _, flow, timer⟩ := a.tokens s hs g mg q.pacing_timer_payload (by simp only [Start.tokenOf, is])
  obtain ⟨f, id, owns⟩ := a.packets.owned d md timer
  have single : ∀ t ∈ im.host_states.val, ∀ g' ∈ t.generators.val, g'.flow = f.id → g'.kind = .Hpcc q := fun t ht g' mg' eq => by
    obtain ⟨i, hs⟩ := List.getElem?_of_mem hs
    obtain ⟨j, ht⟩ := List.getElem?_of_mem ht
    obtain ⟨m, mg⟩ := List.getElem?_of_mem mg
    obtain ⟨n, mg'⟩ := List.getElem?_of_mem mg'
    obtain ⟨rfl, rfl⟩ := Senders.lone p.toPassed.ids p.toPassed.exact.1 p.toPassed.sends hs ht mg mg' (flow.symm.trans (id.symm.trans eq.symm))
    cases Option.some.inj (hs.symm.trans ht)
    cases Option.some.inj (mg.symm.trans mg')
    exact is
  have sent : ∀ {k : image.FlowGeneratorKind}, (senderOf im f.id).map (·.1.kind) = some k → k = .Hpcc q := fun {k} found => by
    obtain ⟨sender, look, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨t, ht, _, mg', rfl, eq⟩ := sender_found look
    exact single t ht _ mg' eq
  unfold ownToken at owns
  cases kind : d.kind <;> rw [kind] at timer <;> simp only [kind] at owns <;> cases timer
  · cases found : (senderOf im f.id).map (·.1.kind) with
    | none => simp [found] at owns
    | some k => obtain rfl := sent found; simp [found] at owns
  · cases found : (senderOf im f.id).map (·.1.kind) with
    | none => simp [found] at owns
    | some k => obtain rfl := sent found; simp [found] at owns
  · obtain ⟨r, mr, eq⟩ := List.any_eq_true.mp owns
    obtain ⟨t, ht, mr⟩ := List.mem_flatMap.mp mr
    obtain ⟨u, hu, g', mg', q', own, swift, _⟩ := a.vetted.receivers t ht r mr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
    exact nomatch swift.symm.trans (single u hu g' mg' (own.trans eq.1))
  · exact p.unpaced d md kind

end DispatchProof.Accept
