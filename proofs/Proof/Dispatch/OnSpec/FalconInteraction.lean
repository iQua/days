import Proof.Dispatch.OnSpec.FalconPrefix
import Proof.Dispatch.OnSpec.FalconOtherPlans
import Proof.Dispatch.OnSpec.NoTraffic

/-! # What a dispatcher call can do to a Falcon pair

Only the card can start service. The source arm also has to account for
the packet it was given. An ordinary reply, timer or completion can only
release a sender at its stage. -/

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

open FelProof
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m u v : MachineState Rows} {id : Nat} {frame : Frame Rows} {frames : List (Frame Rows)}
  {arm : model.TransitionHandler} {rows : List Recorded} {req : Option scalar.SupersededTimer}

abbrev Unchanged (input : RoleState Rows .host) (a : Raw) (res : TransitionResult Rows .host) : Prop :=
  Apart a.key.time_ns input.privateState.rest.state res.nextState.privateState.rest.state
    input.privateState.waiting res.nextState.privateState.waiting ∧
    res.nextState.privateState.rest.bitmaps = input.privateState.rest.bitmaps

def OtherTimer (r : Setting HeapT M A Y) (a : Raw) : Prop :=
  (a.kind = .RetransmissionTimeout → ¬TimedBy r.image r.values.loaded .FalconPacingTimer a) ∧
  (a.kind = .PacingTimer → ¬FalconTimed r.image r.values.loaded a)

inductive Interaction (r : Setting HeapT M A Y) (id slot : Nat) (a : Raw) (mark : Bool) (seq : U64)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop
  | beside (off : OtherTimer r a) (no : NoTraffic r res) (effect : Unchanged input a res)
  | source {plan : Plan HostArm.Kept} (no : NoTraffic r res) (kind : a.kind = .PacketArrival)
      (does : Injects r.brings r.values.marks r.values.carried .host input a plan)
      (follows : Follows input a mark seq plan res)
  | wake {h : model.TransitionHandler} {records request}
      (does : Wakes r.image stamped (pathsOf r.values.chosen) (writing stamped r.port) h
        (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq records request res)
  | endpoint (no : NoTraffic r res) (step : FalconCall r id slot a mark seq input res)

theorem Interaction.of_plan {k : Plan HostArm.Kept} (off : OtherTimer run a) (no : NoTraffic run res)
    (follows : Follows input a mark seq k res timer) (effect : Ordinary input a k) :
    Interaction run id slot a mark seq input res := by
  apply Interaction.beside off no
  unfold Unchanged
  rw [follows.rest, follows.waiting]
  exact effect

theorem other_alarm (off : OtherTimer run a) (c : Input run slot a input)
    (call : Alarm.Alarms run.image (Renews (tokenFlow run.image) tickQp) arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res ∨
      Alarm.Alarms run.image (Renews (tokenFlow run.image) anyQp) arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Interaction run id slot a mark seq input res := by
  refine .beside off (call.elim (fun u => .alarm u) (fun u => .alarm u)) ?_
  unfold Unchanged
  rcases call with tick | timeout
  · obtain ⟨i, g, cls, new, at', _, _, _, _, left, _, _, _, _, rfl, fires⟩ := pair_tick c.now c.stands tick
    rw [fires.state]
    have plain := pair_other left.stands.pair
    exact ⟨Apart.set at' plain.1 (.no plain.2) (by simp) rfl rfl (.refl _), rfl⟩
  · rcases pair_timeout c.now c.stands timeout with
      ⟨i, g, new, at', _, _, _, left, _, _, _, _, rfl, fires⟩ | ⟨_, _, _, _, _, _, fires⟩
    · rw [fires.state]
      have plain := pair_other left.stands.pair
      exact ⟨Apart.set at' plain.1 (.no plain.2) (by simp) rfl rfl (.refl _), rfl⟩
    · rw [fires.state]; exact ⟨.same rfl rfl rfl (.refl _), rfl⟩

theorem remote_call (p : Premises run) (c : Input run slot a input)
    (no : NoTraffic run res) (remote : a.kind = .RemoteArrival)
    (does : arrivalsOf run .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    Interaction run id slot a mark seq input res := by
  obtain ⟨packet, _, does⟩ := does
  have off : OtherTimer run a := by simp [OtherTimer, remote]
  have data : swiftDataReplies run.values.content .host input a plan timer →
      Interaction run id slot a mark seq input res := fun d => .of_plan off no follows (swift_data d)
  have pairs : pairReplies run.values.content run.values.carried swiftHears .host input a plan timer →
      Interaction run id slot a mark seq input res := fun d => .of_plan off no follows
    (pair_reply (pair_plans c.now p.one p.first.stages.joined (c.heeds.told remote) c.stands
      (c.heeds.quiet remote) (.inr ∘ .inr ∘ .inr) d))
  have rest : hostReplies false run.values.content run.values.carried .host input a plan timer →
      Interaction run id slot a mark seq input res := fun d => .of_plan off no follows
    (replies c.now p.one p.first.stages.joined p.bound.controlled p.separate (c.heeds.told remote)
      (c.heeds.quiet remote) c.stands d)
  cases kind : packet.kind <;> rw [kind] at does <;> first
    | exact data does
    | exact pairs does
    | exact rest does
    | exact .endpoint no (.packet remote does follows)

theorem interaction (p : Premises run) (c : Input run slot a input)
    (branch : handler arm = (NodeKind.host, EventProof.kind a.kind))
    (call : swiftBodies run arm arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Interaction run id slot a mark seq input res := by
  have kind := congrArg Prod.snd branch
  cases arm with
  | HostTxReady => exact .wake call
  | HostTxComplete =>
    obtain ⟨pr, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := (Completes.one (completes_host call)).mp call
    have done : a.kind = .TxComplete := kind_injective kind.symm
    refine .beside (by simp [OtherTimer, done]) ?_ ⟨.same rfl rfl rfl (.refl _), rfl⟩
    intro e mem remote
    change e ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; cases remote
    · cases mem
  | HostPacketArrival =>
    obtain ⟨_, _, _, _, _, _, _, call⟩ := call
    exact .source (.joins call.joins (by rw [call.result, call.wires]; rfl))
      (kind_injective kind.symm) call.does (queued_follows call)
  | HostRemoteArrival =>
    obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call
    exact remote_call p c (.joins call.joins (by rw [call.result, call.wires]; rfl)) call.remote call.does
      (answered_follows call)
  | HostRetransmissionTimeout =>
    have time : a.kind = .RetransmissionTimeout := kind_injective kind.symm
    rcases call with ⟨timed, call⟩ | ⟨outside, call⟩
    · exact .endpoint (.alarm call) (.alarm (.inr time) timed call)
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact other_alarm (by simp [OtherTimer, time, outside]) c (.inr call)
    · exact .of_plan (by simp [OtherTimer, time, outside]) (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call)
        (tcp_timeout c.now.occurs p.one call.does)
  | HostPacingTimer =>
    have time : a.kind = .PacingTimer := kind_injective kind.symm
    rcases call with ⟨⟨_, w, held, due⟩, call⟩ | ⟨_, call⟩
    · have outside : ¬FalconTimed run.image run.values.loaded a := by
        rintro (⟨_, w', held', other⟩ | ⟨_, w', held', other⟩) <;>
        · obtain rfl := Option.some.inj (held.symm.trans held')
          cases due.symm.trans other
      obtain ⟨_, _, _, _, turn, follows⟩ := bbr_departs call
      obtain ⟨_, r0, ⟨_, _, _, _, _, _, _, call⟩, rfl, _, _⟩ := call
      exact .of_plan (by simp [OtherTimer, time, outside]) (.joins call.joins (by
        change r0.children = _
        rw [call.result, call.wires]; rfl)) follows (departure c.now.occurs turn)
    rcases call with ⟨timed, call⟩ | ⟨outside, call⟩
    · rcases call with ⟨sender, call⟩ | ⟨off, _, _, _, _, _, _, _, call⟩
      · exact .endpoint (.alarm call) (.alarm (.inl time) sender call)
      · exact .endpoint (.joins call.joins (by rw [call.result, call.wires]; rfl))
          (.ack time (Or.resolve_left timed off) call.does (queued_follows call))
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact other_alarm (by simp [OtherTimer, time, outside]) c (.inl call)
    refine .of_plan (by simp [OtherTimer, time, outside]) (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) ?_
    obtain ⟨own, b, mark, does, rfl⟩ := call.does
    cases does with
    | sender does =>
      exact paces c.now p.one p.first.stages.joined p.first.stages.staffed (c.heeds.noticed time)
        c.stands ⟨own, b, mark, does, rfl⟩
    | drain _ _ does =>
      obtain ⟨_, _, _, _, _, table, _, _, _, _, rfl⟩ := does
      exact ⟨.same rfl rfl (by rw [table]; rfl) (.refl _), rfl⟩
  | _ => cases congrArg Prod.fst branch

end DispatchProof.OnSpec.Falcon
