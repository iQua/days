import Proof.Dispatch.OnSpec.FalconOtherReplies
import Proof.Dispatch.OnSpec.HostSteps
import Proof.Dispatch.AnswerFits

/-! # Receiver plans that leave the Falcon table alone -/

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

theorem Preserved.answered {out : Option (image.PacketDescriptor × Bool)} {ids : List Nat}
    (good : ∀ d wake, out = some (d, wake) → falconPacket d.kind = false) :
    Preserved q (HostArm.line now (ids, q) (out.map (·.1)).toList).2 := by
  refine .line fun d mem => ?_
  obtain ⟨⟨_, wake⟩, is, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  exact good _ wake is

theorem header (does : headerReplies content .host input a plan timer) : Ordinary input a plan := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call, rfl, _⟩ := does
  obtain ⟨_, _, _, _, _, step⟩ := trimmed_reply call
  refine ⟨?_, rfl⟩
  refine Apart.same rfl rfl rfl (.answered ?_)
  rintro d wake rfl
  obtain ⟨reply, spec, made⟩ := step default
  cases reply with
  | none => exact made.elim
  | some nack =>
    obtain ⟨hdr, named, eq, _⟩ := made
    rw [eq]; rfl

variable (there : OccursAt net slot input.privateState.rest) (one : OneSender net)
  (joined : Joined net) (old : HostStands net input.privateState.rest)
include there one joined old

theorem tcpData (does : tcpDataReplies content .host input a plan timer)
    : Ordinary input a plan := by
  obtain ⟨packet, header, i, advance, first, ms, b, takes, arrived, rfl⟩ := does
  rw [there.occurs.image] at arrived
  cases takes with
  | takes _ _ _ index _ _ _ _ _ _ attached =>
    have feeds := arrived.feeds (hosted_after there one joined index rfl rfl) old.senders rfl
    refine Apart.fed ⟨.same rfl rfl rfl (.answered ?_), rfl⟩ feeds
    intro d wake made
    cases made
    cases attached <;> rfl

theorem roceData (does : roceDataReplies content .host input a plan timer)
    : Ordinary input a plan := by
  obtain ⟨_, _, _, _, _, _, _, _, _, answer, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, carries, index, rfl, starts, rfl, _⟩ := does
  rw [there.occurs.image] at starts
  have feeds := starts.feeds (hosted_after there one joined index rfl rfl) old.senders rfl
  refine Apart.fed ⟨.same rfl rfl rfl (.answered ?_), rfl⟩ feeds
  intro d wake made
  cases answer with
  | none => cases carries; cases made
  | some answer =>
    obtain ⟨_, reply, rfl⟩ := carries
    cases made
    exact edge_ordinary (Edges.roce_reply reply).2

theorem hpccData (does : hpccDataReplies content carried .host input a plan timer)
    : Ordinary input a plan := by
  obtain ⟨_, _, _, _, _, _, _, _, step, _, _, _, _, _, _, _, _, _, _, kind, _, _, _, _, _, received, _, index, rfl, starts, rfl, _⟩ := does
  rw [there.occurs.image] at starts
  have feeds := starts.feeds (hosted_after there one joined index rfl rfl) old.senders rfl
  refine Apart.fed ⟨.same rfl rfl rfl (.answered ?_), rfl⟩ feeds
  intro d wake made
  obtain ⟨_, reply, same'⟩ := Option.map_eq_some_iff.mp made
  cases same'
  exact edge_ordinary (Edges.hpcc_reply kind received reply)

theorem selective (does : selectiveDataReplies content .host input a plan timer) :
    Ordinary input a plan := by
  obtain ⟨packet, hdr, counted, counted', _, r, r', _, _, arrival, answer, _, _, _, _, _, out, i, ms, b, _, brings, data, look,
    _, _, arrive, respond, returned, index, rfl, starts, rfl, _⟩ := does
  obtain ⟨table, pos, has, chosen, count, put⟩ := selective_lent look
  obtain ⟨next, wrote, changed⟩ := put r' counted' (answer_packed respond).1
  rw [there.occurs.image, wrote] at starts
  rw [wrote]
  have senders := old.senders
  rw [has] at senders
  have feeds := starts.feeds (hosted_after there one joined index rfl rfl) (senders.received changed) rfl
  refine Apart.fed ⟨.same rfl rfl rfl (.answered ?_), rfl⟩ feeds
  intro d wake made
  have packed := (selective_answered respond).2.2
  split at packed
  · rw [packed.1] at returned
    cases returned
    cases made
  obtain ⟨_, _, k, sent, _, how⟩ := packed
  rw [sent] at returned
  obtain ⟨_, reply, rfl⟩ := returned
  cases made
  cases same reply
  change falconPacket k = false
  unfold Packed at how
  split at how
  · rw [how.2]; rfl
  · obtain ⟨_, _, _, _, rfl, _⟩ := how; rfl

theorem notice (does : noticeReplies content .host input a plan timer) : Ordinary input a plan := by
  obtain ⟨packet, i, stages, index, causes, c, ms, _, _, has, counts, starts, rfl, _⟩ := does
  rw [there.occurs.image] at starts
  have feeds := Arrived.feeds (there.hosted one joined has (portIn input)) old.senders rfl ⟨stages, index, causes, counts, starts⟩
  exact ⟨⟨rfl, (beside_feeds feeds).1, (Attempts.feeds feeds).1, (beside_feeds feeds).2⟩, rfl⟩

end DispatchProof.OnSpec.Falcon
