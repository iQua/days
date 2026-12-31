import Proof.Dispatch.OnSpec.NsccHost

/-! # The NSCC history is independent of a Falcon call -/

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

private theorem issued {node nodes flow busy pending next sourced label reply next' sourced' wake ack}
    (does : IssuesAck node nodes flow busy pending next sourced label reply next' sourced' wake ack) :
    ∀ d ∈ (ackPacket ack).toList, Waits p u h.copies d := by
  intro d mem _
  obtain ⟨o, present, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  rcases (does.fields.2 o present).1.replies with ⟨_, kind⟩ | ⟨_, kind⟩ | ⟨_, kind⟩ <;>
    exact irrelevant (by rw [kind]; simp [Watched])

namespace AtCall
variable (c : AtCall run p m u h id slot a mark input res)
include c

theorem falcon_ack (does : falconAck run.image .host input a plan) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, post, rfl, rfl⟩, rfl⟩ := does
  exact c.unchanged rfl rfl rfl (c.waiting.line (issued post))

theorem falcon_alarm (call : FalconRings run.image arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u h id slot a mark input res := by
  apply c.finish
  · intro e mem remote
    rcases (call.children e mem).1 with ⟨k | k, _⟩ | ⟨k, _⟩ <;> cases k.symm.trans remote
  have loc := c.post
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, step, _, _, _, _, rfl⟩ := call
  obtain ⟨_, _, _, _, _, o, _, _, _, at', _, kind, _, placed⟩ := step
  cases o with
  | none => obtain ⟨rfl, _⟩ := placed; exact c.quiet
  | some new =>
    obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _, spares, _⟩ := placed
    obtain ⟨_, last⟩ := falcon_changed kind spares.fixed
    exact c.others loc (.at at' (.falcon last)) rfl rfl c.waiting

theorem falcon_replies (does : falconRepliesOf run .host input a plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  rcases does with data | reply
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, first, _, _, _, _, _, _, post, index, made, arrived, rfl, _⟩ := data
    rw [c.now.occurs.image] at arrived
    refine c.fed loc (arrived.feeds (hosted_after c.now c.position.one c.joined index
      (by rw [made]; rfl) (by rw [made]; rfl)) (by rw [made]; exact c.stands.senders) rfl) fun _ => ?_
    subst made
    refine c.unchanged rfl rfl rfl (c.waiting.line ?_)
    intro d mem
    exact issued post _ (by simpa [ackPacket, ackWake, Function.comp_def] using mem)
  · obtain ⟨packet, place, i, g, out, ends, after, token, board, ms, first, _, index, finds, at', heard,
        ⟨_, _, port, _, _, seat, rfl⟩, _, made, starts, rfl, _⟩ := reply
    rw [c.now.occurs.image] at heard starts
    obtain ⟨flow, ⟨_, kind⟩, sel, link⟩ := falcon_heard_fields c.heeds.time heard
    have mid : Located p ⟨id, .host, slot⟩ first.rest.state.generators.val →
        MovedTo run p u h id slot a first.rest first.waiting := by
      subst made
      exact fun prev => c.others prev (.at at' (.falcon kind)) rfl sel c.waiting
    have stands := c.stands.senders.others (.set at' (.falcon kind))
    rcases follows_feeds c.now c.position.one c.joined index finds at' flow (fun _ is => by cases is.symm.trans kind)
        (by rw [made]) (by rw [made]) c.stands.within stands starts with ⟨_, rfl, rfl⟩ | ⟨_, feeds⟩
    · rw [withStarts_quiet (by rw [made]; exact index) (by rw [made])] at loc ⊢
      exact mid loc
    · exact c.fed loc feeds mid

end AtCall
end DispatchProof.OnSpec.Nscc
