import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.OnSpec.FalconEvent

/-! # Queued ACKs and stage starts at Falcon receivers -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {slot id : Nat} {a : Raw} {input : RoleState Rows .host}
  {h : model.TransitionHandler} {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}

variable {res : TransitionResult Rows .host} {W : event.FlowId → Prop}


theorem tame_issued {node nodes flow busy pending next sourced label reply next' sourced' wake ack}
    (issued : IssuesAck node nodes flow busy pending next sourced label reply next' sourced' wake ack)
    (free : ¬W flow) : ∀ d ∈ (ackPacket ack).toList, ¬W d.flow := by
  intro d mem
  obtain ⟨o, holds, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  rw [(issued.fields.2 o holds).1.sent]; exact free

theorem Adds.falcon_ack {net : image.SimulationImage} {image : SimulationImage Rows} {plan : Plan HostArm.Kept}
    (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (sources : FalconSources net)
    (waiting : WaitingPairs net W) (tame : Tame W input.privateState.waiting)
    (does : falconAck image .host input a plan) : Adds W input.privateState.rest plan.rest plan.waiting := by
  obtain ⟨f, _, _, _, ⟨_, _, _, _, _, _, _, _, ⟨_, put, _⟩, _, _, _, issued, rfl, rfl⟩, rfl⟩ := does
  constructor
  · refine Tame.line tame fun d mem _ => tame_issued issued (fun asleep => ?_) d mem
    obtain ⟨t, there, r', inside⟩ := now.rx (ack_slot put)
    obtain ⟨s, host, g, gen, own, kind⟩ := sources t there _ inside
    obtain ⟨s', host', g', gen', own', pair⟩ := waiting f asleep
    cases one.single s host g gen s' host' g' gen' (own.trans own'.symm)
    rcases pair with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> simp [fixedOf, k, Transport.isFalcon] at kind
  · change (reindex input.privateState.rest.index none).map (·.index.generators_by_flow) = _
    unfold finder
    cases input.privateState.rest.index <;> rfl

theorem Adds.falcon_alarm (tame : Tame W input.privateState.waiting)
    (call : FalconRings r.image h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, step, _, _, _, _, rfl⟩ := call
  obtain ⟨_, _, _, _, _, o, _, _, _, _, _, _, _, placed⟩ := step
  cases o with
  | none => obtain ⟨rfl, _⟩ := placed; exact ⟨tame, rfl⟩
  | some new => obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _⟩ := placed; exact ⟨tame, rfl⟩

theorem Adds.falcon_replies {net : image.SimulationImage} {content : Sent} {carried : Carried} {label nodes spray}
    {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} (now : OccursAt net slot input.privateState.rest)
    (one : OneSender net) (joined : Joined net) (old : HostStands net input.privateState.rest)
    (awake : Awake W input.privateState.rest) (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (came : ∀ packet, Brings content a packet → Carrying (kindOf packet.kind) → ¬W packet.flow)
    (tame : Tame W input.privateState.waiting)
    (does : falconAnswers content carried label nodes spray .host input a plan timer) :
    Adds W input.privateState.rest plan.rest plan.waiting := by
  rcases does with data | reply
  · obtain ⟨p, _, _, _, _, _, _, _, _, _, _, _, o, _, _, _, first, brings, kind, _, _, _, _, issued, index, made, arrived, rfl, _⟩ := data
    rw [now.occurs.image] at arrived
    refine .fed index ?_ (by rw [made]; exact awake.tcps) (arrived.feeds (hosted_after now one joined index
      (by rw [made]; rfl) (by rw [made]; rfl)) (by rw [made]; exact old.senders) rfl) (arrived_table arrived)
    rw [made]
    refine Tame.line tame fun d mem _ => tame_issued issued (came _ brings (.inl (by rw [kind]; rfl))) d ?_
    simpa [ackWake, ackPacket, Function.comp_def] using mem
  · obtain ⟨packet, place, i, g, out, ends, after, token, c, ms, first, _, index, finds, at', heard,
        ⟨_, _, port, _, _, seat, rfl⟩, _, made, starts, rfl, _⟩ := reply
    rw [now.occurs.image] at heard starts
    obtain ⟨flow, ⟨_, kind⟩, sel, link⟩ := falcon_heard_fields time heard
    have stands := old.senders.others (.set at' (.falcon kind))
    rcases follows_feeds now one joined index finds at' flow (fun _ is => by cases is.symm.trans kind)
        (by rw [made]) (by rw [made]) old.within stands starts with ⟨_, rfl, rfl⟩ | ⟨_, feeds⟩
    · rw [withStarts_quiet (by rw [made]; exact index) (by rw [made])]
      subst made; exact ⟨tame, rfl⟩
    · refine .fed index (by rw [made]; exact tame) ?_ feeds (follows_table starts)
      subst made
      change Tcps W (input.privateState.rest.state.generators.set _ _).val
      rw [alloc.vec.Vec.set_val_eq]
      exact awake.tcps.set _ fun _ is => by cases is.symm.trans kind

end DispatchProof.OnSpec
