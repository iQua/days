import Proof.Dispatch.OnSpec.NsccData

/-! # Arrivals that leave the selected rows intact -/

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
theorem Waits.feedback {H : Nscc.Sent} {d : image.PacketDescriptor} {n : Nat}
    (kind : kindOf d.kind = .feedback) (edge : edgeOf d = some n) : Waits p m H d := by
  intro _
  unfold edgeOf at edge
  cases k : d.kind <;> rw [k] at edge kind <;> trivial

/-- Feedback without a transport rule may increment a statistic of an
    active sender. It cannot affect the recovery or controller state. -/
theorem Sender.count {stop i} (old : Sender p stop m h sel gens stages) (at' : gens[i]? = some g)
    (on : QueuePair g → ¬OnSpec.Dormant stages i) (count : U64) :
    Sender p stop m h sel (gens.set i (RoceProof.note g count)) stages := by
  by_cases eq : i = p.place
  · subst i
    obtain ⟨_, r, s, n, there, flow, kind, recd, ctrl, cfg, k, phase⟩ := old
    cases there.symm.trans at'
    cases phase with
    | sleeping off => exact absurd off (on (.inl ⟨r, kind⟩))
    | active awake known clock =>
      exact ⟨_, r, s, n, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1, flow, kind, recd, ctrl, cfg, k,
        .active awake { known with holds := known.holds.noted count } clock⟩
  exact old.retain (fun _ _ there _ => by rw [List.getElem?_set_ne eq, there]) rfl rfl Iff.rfl

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

theorem unchanged {k : HostArm.Kept} {w : List Seen}
    (gens : k.state.generators = input.privateState.rest.state.generators)
    (stages : k.state.stages = input.privateState.rest.state.stages)
    (sel : k.state.roce_selective = input.privateState.rest.state.roce_selective)
    (queue : Queued p u h.copies w) : MovedTo run p u h id slot a k w := by
  unfold MovedTo
  rw [gens, stages, sel]
  exact ⟨_, .still, fun home => (c.old.sender home).moves c.step, c.old.receiver, queue⟩

theorem feedback {hpcc} (remote : a.kind = .RemoteArrival)
    (does : feedbackReplies hpcc run.values.content .host input a plan timer) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨_, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
  rcases how with ⟨i, g, found, at', _, rfl, _⟩ | ⟨_, _, rfl, _⟩
  · have active := c.heeds.quiet remote _ brings tallied.feedback.1 _ _ at' (c.now.occurs.named index found at')
    refine ⟨_, .still, fun home => ?_, c.old.receiver, c.waiting⟩
    simpa only [resend, quietly, RoceProof.note, alloc.vec.Vec.set_val_eq] using ((c.old.sender home).count at' active count).moves c.step
  · exact c.quiet

theorem tcpData (does : tcpDataReplies run.values.content .host input a plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨packet, header, i, advance, first, ms, b, takes, arrived, rfl⟩ := does
  rw [c.now.occurs.image] at arrived
  cases takes with
  | takes _ _ _ index _ _ _ _ _ _ attached =>
    have feeds := arrived.feeds (hosted_after c.now c.position.one c.joined index rfl rfl) c.stands.senders rfl
    refine c.fed loc feeds fun _ => c.unchanged rfl rfl rfl (c.waiting.answered ?_)
    intro d wake made
    cases made
    cases attached <;> exact fun _ => trivial

theorem roceData (does : roceDataReplies run.values.content .host input a plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨_, _, _, _, _, _, _, _, _, answer, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, carries, index, rfl, starts, rfl, _⟩ := does
  rw [c.now.occurs.image] at starts
  have feeds := starts.feeds (hosted_after c.now c.position.one c.joined index rfl rfl) c.stands.senders rfl
  refine c.fed loc feeds fun _ => c.unchanged rfl rfl rfl (c.waiting.answered ?_)
  intro d wake made
  cases answer with
  | none => cases carries; cases made
  | some answer =>
    obtain ⟨_, reply, rfl⟩ := carries
    cases made
    exact .feedback (reply_made reply).2.2.1 (Edges.roce_reply reply).2

theorem hpccData (does : hpccDataReplies run.values.content run.values.carried .host input a plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨_, _, _, _, _, _, _, _, step, _, _, _, _, _, _, _, _, _, _, kind, _, _, _, _, _, received, _, index, rfl, starts, rfl, _⟩ := does
  rw [c.now.occurs.image] at starts
  have feeds := starts.feeds (hosted_after c.now c.position.one c.joined index rfl rfl) c.stands.senders rfl
  refine c.fed loc feeds fun _ => c.unchanged rfl rfl rfl (c.waiting.answered ?_)
  intro d wake made
  obtain ⟨_, reply, same'⟩ := Option.map_eq_some_iff.mp made
  cases same'
  have sent := (hpcc_received received).2
  rw [reply] at sent
  exact .feedback sent.2.2.2.1 (Edges.hpcc_reply kind received reply)

theorem notice (does : noticeReplies run.values.content .host input a plan timer)
    (loc : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val) :
    MovedTo run p u h id slot a plan.rest plan.waiting := by
  obtain ⟨packet, i, stages, index, causes, b, ms, _, _, has, counts, starts, rfl, _⟩ := does
  rw [c.now.occurs.image] at starts
  have feeds := Arrived.feeds (c.now.hosted c.position.one c.joined has (portIn input)) c.stands.senders rfl
    ⟨stages, index, causes, counts, starts⟩
  exact Progress.fed (t' := tablesOf b) c.quiet c.step.later loc feeds

end AtCall

end DispatchProof.OnSpec.Nscc
