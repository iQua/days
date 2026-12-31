import Proof.Dispatch.OnSpec.BbrBeside
import Proof.Dispatch.OnSpec.NsccBeside

/-! # The events of the other transports, seen from a flow with BBR -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Nscc (hostFrame)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {b : Book}
  {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g : image.FlowGeneratorState}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {arm : model.TransitionHandler}

/-- Feedback of another transport says nothing about a TCP flow. -/
theorem Quiet.feedback {awake : Prop} {d : image.PacketDescriptor} {row : Option image.SackReply} {n : Nat}
    (kind : kindOf d.kind = .feedback) (edge : edgeOf d = some n) : Quiet p awake d row := by
  refine .other fun tells => ?_
  unfold edgeOf at edge
  cases k : d.kind <;> rw [k] at edge kind tells <;> first | cases kind; done | exact tells.elim | cases edge

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

/-- **A receiver of another transport answers.** -/
theorem settled (other : Else run p id slot a input) {st : image.HostState} {wake echoes : Bool} {out : Option (image.PacketDescriptor × Bool)} {hops : Option Hops}
    {place : Option stage_index.HostStageSlot} {ends : Option scalar.ArrivalDisposition} {bitmap : Option image.SackReply}
    (gens : st.generators = input.privateState.rest.state.generators) (stages : st.stages = input.privateState.rest.state.stages)
    (tables : st.tcp_receivers = input.privateState.rest.state.tcp_receivers)
    (answer : ∀ d w, out = some (d, w) → ∀ row, Quiet p b.awake d row) :
    MovedTo run p u b id slot a input (settles input a st wake out echoes hops place ends none bitmap).rest
      (settles input a st wake out echoes hops place ends none bitmap).waiting (settles input a st wake out echoes hops place ends none bitmap).ops := by
  refine c.beside other (fun _ => ?_) (fun _ => ?_) stages (congrArg receiverSide tables) (fun _ _ _ => rfl) rfl (fun d mem => ?_) fun _ => calm_wakes
  · change Stays p _ st.generators.val; rw [gens]; exact .refl
  · change Aside _ _ (scores st.tcp_receivers); rw [tables]; exact .refl
  · obtain ⟨⟨_, w⟩, is, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
    exact answer _ w is _

theorem feedback {hpcc : Bool} (other : Else run p id slot a input) (does : feedbackReplies hpcc run.values.content .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨_, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
  rcases how with ⟨i, g, found, at', _, rfl, _⟩ | ⟨_, _, rfl, _⟩
  · refine c.beside (ids := []) (ds := []) other (fun _ g₀ there => ?_) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (by simp) (by simp [quietly])
    change ∃ g', (input.privateState.rest.state.generators.set i _).val[p.place]? = _ ∧ _
    rw [alloc.vec.Vec.set_val_eq]
    by_cases eq : i.val = p.place
    · rw [eq] at at' ⊢
      cases at'.symm.trans there
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1, rfl, rfl, rfl⟩
    · exact ⟨g₀, by rw [List.getElem?_set_ne eq, there], rfl, rfl, rfl⟩
  · exact c.beside (ids := []) (ds := []) other (fun _ => .refl) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (by simp) (by simp [quietly])

variable (loc : Rests p ⟨id, .host, slot⟩ plan.rest) (ops : ∀ op ∈ plan.ops, Arises u op)
include loc ops

theorem roceData (other : Else run p id slot a input) (does : roceDataReplies run.values.content .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨_, _, _, _, _, _, _, _, _, answer, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, respond, carries, index, rfl, starts, rfl, _⟩ := does
  rw [c.now.occurs.image] at starts
  have feeds := starts.feeds (hosted_after c.now c.position.one c.joined index rfl rfl) c.stands.senders rfl
  have grows := made_grows (out := answer) (by
    have made := answer_made respond
    cases answer with
    | none => exact made
    | some _ => exact made.2)
  refine c.fed loc ops feeds (by exact grows) fun _ _ => c.settled other rfl rfl rfl fun d wake made row => ?_
  cases answer with
  | none => cases carries; cases made
  | some answer =>
    obtain ⟨_, reply, rfl⟩ := carries
    cases made
    exact .feedback (reply_made reply).2.2.1 (Edges.roce_reply reply).2

theorem hpccData (other : Else run p id slot a input) (does : hpccDataReplies run.values.content run.values.carried .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨_, _, _, _, _, _, _, _, step, _, _, _, _, _, _, _, _, _, _, kind, _, _, _, _, _, received, _, index, rfl, starts, rfl, _⟩ := does
  rw [c.now.occurs.image] at starts
  have feeds := starts.feeds (hosted_after c.now c.position.one c.joined index rfl rfl) c.stands.senders rfl
  refine c.fed loc ops feeds (made_grows (out := step.feedback) ?_) fun _ _ => c.settled other rfl rfl rfl fun d wake made row => ?_
  · have made := (hpcc_received received).2
    split at made
    · rename_i none'; rw [none']; exact made
    · rename_i some'; rw [some']; exact made.2.1
  obtain ⟨_, reply, same'⟩ := Option.map_eq_some_iff.mp made
  cases same'
  have sent := (hpcc_received received).2
  rw [reply] at sent
  exact .feedback sent.2.2.2.1 (Edges.hpcc_reply kind received reply)

theorem selectiveData (other : Else run p id slot a input) (does : selectiveDataReplies run.values.content .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨packet, hdr, counted, counted', _, r, r', _, _, arrival, answer, _, _, _, _, _, out, i, ms, board, _, brings, data, look,
    _, _, arrive, respond, returned, index, rfl, starts, rfl, _⟩ := does
  obtain ⟨table, pos, has, chosen, count, put⟩ := selective_lent look
  obtain ⟨next, wrote, changed⟩ := put r' counted' (answer_packed respond).1
  rw [c.now.occurs.image, wrote] at starts
  rw [wrote] at loc ops ⊢
  have senders := c.stands.senders
  rw [has] at senders
  have feeds := starts.feeds (hosted_after c.now c.position.one c.joined index rfl rfl) (senders.received changed) rfl
  refine c.fed loc ops feeds ?_ fun _ _ => c.settled other rfl rfl rfl fun d wake made row => .other ?_
  · have made := (selective_answered respond).2.2
    split at made
    · exact (congrArg UScalar.val made.2.2.1).ge
    · obtain ⟨_, fresh, _⟩ := made; exact fresh.2.1 ▸ Nat.le_succ _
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
  change ¬Tells k
  unfold Packed at how
  split at how
  · rw [how.2]; exact fun x => x
  · obtain ⟨_, _, _, _, rfl, _⟩ := how; exact fun x => x

theorem notice (other : Else run p id slot a input) (does : noticeReplies run.values.content .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨packet, i, stages, index, causes, board, ms, _, _, has, counts, starts, rfl, _⟩ := does
  rw [c.now.occurs.image] at starts
  have feeds := Arrived.feeds (c.now.hosted c.position.one c.joined has (portIn input)) c.stands.senders rfl
    ⟨stages, index, causes, counts, starts⟩
  exact c.started (first := quietly input input.privateState.rest) loc ops feeds le_rfl fun _ => c.quiet other

omit loc ops in
theorem header (other : Else run p id slot a input) (does : headerReplies run.values.content .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call, rfl, _⟩ := does
  obtain ⟨_, _, _, _, _, step⟩ := trimmed_reply call
  refine c.settled other rfl rfl rfl fun d wake made row => ?_
  subst made
  obtain ⟨reply, spec, made⟩ := step default
  cases reply with
  | none => exact made.elim
  | some nack =>
    obtain ⟨hdr, named, eq, _⟩ := made
    exact .other (by rw [eq]; exact fun x => x)

end AtCall

end DispatchProof.OnSpec.Bbr
