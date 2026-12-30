import Proof.Dispatch.OnSpec.NsccHear

/-! # The two selective receiver cases of a host event -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}
    {id slot : Nat} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {seq : U64} {timer : Option ArmedTimer} {plan : Plan HostArm.Kept}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

theorem waiting : Queued p u h.copies input.privateState.waiting :=
  c.old.queue.later c.step (List.suffix_refl _)

/-- Deliver to the selected row, write back its counter, queue the reply
    and account for dependent stages. This includes a receiver on a host
    that also carries the sender. -/
theorem data (remote : a.kind = .RemoteArrival)
    (does : selectiveDataReplies run.values.content .host input a plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨packet, hdr, counted, counted', _, r, r', _, _, arrival, answer, _, _, _, _, _, out, i, ms, b, _, brings, data, look,
    _, _, arrive, respond, returned, index, rfl, starts, rfl, _⟩ := does
  obtain ⟨table, pos, has, chosen, count, put⟩ := selective_lent look
  obtain ⟨next, wrote, changed⟩ := put r' counted' (answer_packed respond).1
  rw [c.now.occurs.image, wrote] at starts
  rw [wrote] at loc ⊢
  have old := c.old.receiver
  have senders := c.stands.senders
  rw [has] at old senders
  have feeds := starts.feeds (hosted_after c.now c.position.one c.joined index rfl rfl) (senders.received changed) rfl
  obtain ⟨peer, queued⟩ := old.data (a := a) chosen count changed c.step.later (c.arrived remote brings) data arrive respond returned
  refine c.fed loc feeds fun _ => ⟨_, .still, fun home => ?_, peer, c.waiting.answered queued⟩
  have sender := c.old.sender home
  rw [has] at sender
  exact (sender.received changed).moves c.step

/-- A cut header delivers no bytes. Its targeted NACK names exactly the
    copy from the link, including its retransmission flag and send time. -/
theorem header (remote : a.kind = .RemoteArrival)
    (does : headerReplies run.values.content .host input a plan timer) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨packet, header, _, _, out, _, brings, kind, _, _, call, rfl, _⟩ := does
  obtain ⟨_, _, _, _, _, step⟩ := trimmed_reply call
  refine ⟨_, .still, fun home => (c.old.sender home).moves c.step, c.old.receiver, c.waiting.answered ?_⟩
  rintro d wake rfl
  obtain ⟨reply, spec, made⟩ := step default
  cases reply with
  | none => exact made.elim
  | some nack =>
    obtain ⟨hdr, named, eq, _⟩ := made
    rw [eq]
    intro own
    have copy := c.arrived remote brings own
    rw [kind] at copy
    have echoes : nack.target.targetPsn = header.psn.val ∧ nack.retransmission = header.retransmission := by
      unfold TrimSpec.onTrimmed at spec
      split at spec
      · cases spec
      have said := congrArg TrimSpec.ReceiverResult.reply (Option.some.inj spec)
      dsimp only at said
      split at said <;> cases said
      exact ⟨rfl, rfl⟩
    change Words p h.copies (some u) (.RoceSelectiveNack hdr)
    simp only [Words, named.1.psn, named.2.2.1, named.1.retransmission, echoes.1, echoes.2]
    exact ⟨copy, by rw [named.1.reason]; cases nack.reason <;> intro eq <;> cases eq⟩

end AtCall

end DispatchProof.OnSpec.Nscc
