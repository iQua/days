import Proof.Dispatch.OnSpec.FalconOtherSource
import Proof.Dispatch.TickSenders
import Proof.Dispatch.OnSpec.PairReplies

/-! # Feedback for another transport at a host with Falcon -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Attempts (Origin Writes)
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

theorem fixed_falcon (same : fixedOf g' = fixedOf g) (kind : g.kind = .Falcon h) :
    ∃ h', g'.kind = .Falcon h' := by
  cases tag : g'.kind <;> simp [fixedOf, tag, kind] at same ⊢

theorem separate_feedback (one : OneSender net) (separate : SeparatePackets net)
    (told : Told net content a) (there : OccursAt net slot input.privateState.rest)
    (brings : Brings content a d) (feedback : kindOf d.kind = .feedback)
    (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (own : g.flow = d.flow) (kind : g.kind = .Falcon h) : falconPacket d.kind = true := by
  obtain ⟨s, host⟩ := there.host
  obtain ⟨b, pos, fixed⟩ := there.fixed_at host at'
  have host := List.mem_of_getElem? host
  have sender := List.mem_of_getElem? pos
  obtain ⟨k, tag⟩ := fixed_falcon fixed kind
  have named : b.flow = d.flow := (congrArg Prod.fst fixed).trans own
  have arrived := told _ brings
  have shape : (factsOf d).kind = .feedback := feedback
  rw [Facts.intact (by rw [shape]; decide)] at arrived
  rcases arrived with ⟨⟨p, mem, eq⟩, _⟩ | ⟨_, _, fits⟩
  · have intact : (factsOf p).kind ≠ .roceTrimmed := by
      intro cut
      have bad := (congrArg Facts.kind eq).trans shape
      simp [Facts.original, cut] at bad
    rw [Facts.intact intact] at eq
    exact (congrArg Facts.falcon eq).symm.trans (separate p mem (.inl ((congrArg Facts.kind eq).trans shape))
      s host b sender (named.trans (congrArg Facts.flow eq).symm) k tag)
  · dsimp only at fits
    rw [shape] at fits
    rcases fits.1 with ⟨s', mem, g', gen, flow, _, same⟩ | ⟨p, mem, flow, forward, same⟩
    · cases one.single _ mem _ gen _ host _ sender (flow.trans named.symm)
      exact same.symm.trans (by simp [fixedOf, tag, Transport.isFalcon])
    · exact same.symm.trans (separate _ mem (.inr forward) _ host _ sender (named.trans flow.symm) _ tag)

theorem plain_feedback {hpcc : Bool} (one : OneSender net) (separate : SeparatePackets net)
    (told : Told net content a) (there : OccursAt net slot input.privateState.rest)
    (does : feedbackReplies hpcc content .host input a plan timer) :
    Ordinary input a plan := by
  obtain ⟨packet, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
  rcases how with ⟨_, g, found, at', _, rfl, _⟩ | ⟨_, _, rfl, _⟩
  · refine ⟨?_, rfl⟩
    refine Apart.set (g' := {g with feedback := {g.feedback with arrivals := count}}) at' ?_
      (fun p c => .inl ⟨rfl, c⟩) (by simp [quietly, resend]) rfl rfl (.refl _)
    intro h kind
    have yes := separate_feedback one separate told there brings tallied.feedback.1 at'
      (there.occurs.named index found at') kind
    generalize packet.kind = k at tallied yes
    cases k <;> first | exact False.elim tallied | cases yes
  · exact ⟨.same rfl rfl rfl (.refl _), rfl⟩

theorem pair_other (pair : QueuePair g) : (∀ h, g.kind ≠ .Falcon h) ∧ (∀ t, g.kind ≠ .Tcp t) := by
  rcases pair with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, eq⟩ <;> simp [eq]

theorem pair_reply (does : PairPlans net content carried a input plan timer) :
    Ordinary input a plan := by
  obtain ⟨_, _, g, o, _, _, _, _, _, at', _, _, left, _, rfl, _, rfl, _, how⟩ := does
  have plain := pair_other left.stands.pair
  rcases how with ⟨_, rfl⟩ | ⟨_, i, c, ms, _, feeds, _, rfl⟩
  · exact ⟨Apart.set at' plain.1 (.no plain.2) (by simp [quietly, resend]) rfl rfl (.refl _), rfl⟩
  · exact Apart.fed ⟨Apart.set at' plain.1 (.no plain.2) (by simp [quietly, resend]) rfl rfl (.refl _), rfl⟩ feeds

end DispatchProof.OnSpec.Falcon
