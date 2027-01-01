import Proof.Dispatch.OnSpec.Service
import Proof.Dispatch.OnSpec.Stageless
import Proof.Dispatch.HostReplies
import Proof.Dispatch.Open

/-! # Only data writes a receiver

A host keeps a table of its TCP receivers, a table of its Go-back-N receivers, which RoCE and HPCC share, and a table of its Swift
receivers. `host_untold` says that each call of a run without Swift leaves the three tables as they are, except for the data of TCP, RoCE
and HPCC. `wakes_unheard` says the same of a wake-up in every run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {slot : Nat} {input : RoleState Rows .host}

/-- The TCP receiver rows and SACK receiver map, independent of sender scoreboards, the rows of BBR and live ACK options. -/
def receiverSide : image.TcpReceivers → image.TcpReceivers
  | .Plain rows => .Plain rows
  | .WithSack table => .WithSack { table with senders := ⟨[]⟩, live := ⟨[]⟩, bbr := none }

@[simp] theorem receiverSide_rescored (boards : Scores) (t : image.TcpReceivers) :
    receiverSide (rescored boards t) = receiverSide t := by cases t <;> rfl

@[simp] theorem receiverSide_withoutOptions (t : image.TcpReceivers) :
    receiverSide (withoutOptions t) = receiverSide t := by cases t <;> rfl

@[simp] theorem tcpRows_receiverSide (t : image.TcpReceivers) :
    tcpRows (receiverSide t) = tcpRows t := by cases t <;> rfl

/-- The three tables of receivers do not change. -/
def Untold (s s' : image.HostState) : Prop :=
  receiverSide s'.tcp_receivers = receiverSide s.tcp_receivers ∧ s'.roce_receivers = s.roce_receivers ∧ s'.swift_receivers.map (·.receivers) = s.swift_receivers.map (·.receivers)

theorem Untold.tcp {s s' : image.HostState} (same : Untold s s') :
    tcpRows s'.tcp_receivers = tcpRows s.tcp_receivers := by
  simpa only [tcpRows_receiverSide] using congrArg tcpRows same.1

/-- Starts can write sender scoreboards even when the event itself does not use TCP. -/
theorem after_unheard (k : HostArm.Kept) (i : stage_index.HostStageSlot) (b : Board) :
    Untold k.state (k.after i b).state := ⟨receiverSide_rescored .., rfl, rfl⟩

/-- Every return from a SACK sender preserves the receiver tables, including ACKs that consume live options. -/
private theorem sack_unheard (src : scalar.tcp.Source) (h : image.HostState) (pos : Usize) (action : scalar.sack.Input) :
    Sizes.Holds (scalar.sack.step src h pos action) fun out => Untold h out.2 := by
  unfold scalar.sack.step
  refine Sizes.Holds.bind fun ⟨g, put⟩ _ => ?_
  cases kind : g.kind with
  | Tcp t =>
    simp only [uncurry, kind]
    cases rows : h.tcp_receivers <;> simp only [image.TcpReceivers.sack_mut, bind_ok] <;> unwind
    all_goals exact ⟨by simp only [rows, receiverSide], rfl, rfl⟩
  | _ => simp only [uncurry, kind]; exact Sizes.Holds.pure ⟨rfl, rfl, rfl⟩

/-- The blocks of an acknowledgment leave the table of the blocks and change nothing else. -/
private theorem read_ack_live (table : image.SackHost) (p : image.PacketDescriptor) :
    Sizes.Holds (scalar.host.bbr.read_ack table p) fun out => out.2 = { table with live := out.2.live } := by
  unfold scalar.host.bbr.read_ack
  cases p.kind <;> unwind <;> rfl

/-- The same for a sender with BBR. -/
theorem bbr_unheard (src : scalar.tcp.Source) (h : image.HostState) (pos : Usize) (action : scalar.host.bbr.Input) :
    Sizes.Holds (scalar.host.bbr.step src h pos action) fun out => Untold h out.2 := by
  unfold scalar.host.bbr.step
  refine Sizes.Holds.bind fun ⟨g, put⟩ _ => ?_
  cases kind : g.kind with
  | Tcp t =>
    simp only [uncurry, kind]
    cases rows : h.tcp_receivers with
    | Plain _ => simp only [image.TcpReceivers.sack_mut, bind_ok]; unwind <;> exact ⟨by simp only [rows, receiverSide], rfl, rfl⟩
    | WithSack table =>
    simp only [image.TcpReceivers.sack_mut, bind_ok]
    unwind
    all_goals refine ⟨?_, rfl, rfl⟩; simp only [rows, receiverSide]
    all_goals try (have eq : table = _ := Option.some.inj ‹(some table, _).1 = some _›; subst eq)
    all_goals try rfl
    all_goals try (have same := read_ack_live _ _ _ ‹scalar.host.bbr.read_ack _ _ = ok _›; dsimp only at same; rw [same])
  | _ => simp only [uncurry, kind]; exact Sizes.Holds.pure ⟨rfl, rfl, rfl⟩

/-- Feedback at a queue pair writes no receiver. -/
theorem pair_unheard {sent : Sent} {carried : Carried} {hears : Hears} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}
    (does : pairReplies sent carried hears .host input a plan timer) :
    Untold input.privateState.rest.state plan.rest.state := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, rfl⟩, _, rfl, _, rfl, _⟩ := does; exact ⟨receiverSide_rescored .., rfl, rfl⟩

/-- The timer of a queue pair writes no receiver. -/
theorem alarm_unheard {image : SimulationImage Rows} {flowOf : Raw → Nat} {qp : Qp} {h : model.TransitionHandler} {id : Nat} {mark : Bool}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    (call : Alarm.Alarms image (Renews flowOf qp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Untold input.privateState.rest.state res.nextState.privateState.rest.state := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, _, _, _, renews, _, _, _, _, rfl⟩ := call
  obtain ⟨_, _, _, _, out, _, _, _, _, _, how⟩ := renews
  cases out with
  | none => obtain ⟨rfl, _⟩ := how; exact ⟨rfl, rfl, rfl⟩
  | some new => obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _⟩ := how; exact ⟨rfl, rfl, rfl⟩

/-- A wake-up writes no receiver. -/
theorem wakes_unheard {image : SimulationImage Rows} {write} {paths} {h : model.TransitionHandler} {id : Nat} {mark : Bool}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    (call : Wakes image write paths (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Untold input.privateState.rest.state res.nextState.privateState.rest.state := by
  rcases call with ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ | ⟨_, service⟩
  · rw [call.result]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sends, _, rfl⟩ := call.does
    exact ⟨rfl, rfl, sends.swift⟩
  · have one := serves_host service
    obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one one).mp service
    change p.layout = none at one
    split at pick
    · obtain ⟨_, rfl⟩ := pick; simp only [idleFrame, Private.spend, one]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; exact ⟨rfl, rfl, rfl⟩

/-- **Only data writes a receiver**: a TCP segment, or a packet of RoCE or HPCC. -/
theorem host_untold {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Untold input.privateState.rest.state res.nextState.privateState.rest.state ∨
      a.kind = .RemoteArrival ∧ ∃ (kind : Kind) (plan : Plan HostArm.Kept) (timer : Option ArmedTimer),
        (kind = .tcpData ∨ kind = .roceData ∨ kind = .hpccData) ∧
        kind.replies r.HPCC r.values.content r.values.carried .host input a plan timer ∧ res.nextState.privateState.rest = plan.rest := by
  have complete : Completes r.image (ports finishing) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Untold input.privateState.rest.state res.nextState.privateState.rest.state := by
    intro done
    rw [(ends_host done).rest]
    exact ⟨rfl, rfl, rfl⟩
  cases h with
  | HostTxReady => exact .inl (wakes_unheard (r := r) (write := fun _ d => d) (by rw [writing_none]; exact call))
  | SwitchTxReady => exact .inl (wakes_unheard (r := r) (write := fun _ d => d) (by rw [writing_none]; exact call))
  | HostTxComplete => exact .inl (complete call)
  | SwitchTxComplete => exact .inl (complete call)
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    obtain ⟨_, _, b, _, does, eq⟩ := call.does
    rw [call.result, eq]
    cases does with
    | preloaded => exact .inl ⟨rfl, rfl, rfl⟩
    | constant | tcp => exact .inl ⟨rfl, rfl, rfl⟩
    | sack _ _ _ _ _ _ _ _ steps _ => exact .inl (sack_unheard _ _ _ _ _ steps)
    | paced _ _ _ _ _ _ _ _ steps _ _ => exact .inl (bbr_unheard _ _ _ _ _ steps)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .inl (alarm_unheard call)
    · rw [call.result]
      cases call.does with
      | stale => exact .inl ⟨rfl, rfl, rfl⟩
      | due => exact .inl ⟨rfl, rfl, rfl⟩
      | repairs _ R _ => exact .inl (sack_unheard _ _ _ _ _ R.steps)
      | paced R _ _ => exact .inl (bbr_unheard _ _ _ _ _ R.steps)
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    obtain ⟨kind, does⟩ := call.does
    cases kind with
    | plain => obtain ⟨_, _, _, _, _, rfl, _⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
    | tcpData => exact .inr ⟨call.remote, .tcpData, plan, timer, .inl rfl, does, rfl⟩
    | tcpAck =>
      obtain ⟨_, _, _, _, _, _, b', _, _, _, credits, ends, starts, rfl⟩ := does
      cases credits <;> exact .inl ⟨receiverSide_rescored .., rfl, rfl⟩
    | sackAck =>
      obtain ⟨packet, i, position, nodes, _, _, _, _, next, ready, first, b, ms, c, _, _, _, _, _, _, heard, _, rfl, _, _, rfl, _⟩ := does
      have same : receiverSide next.tcp_receivers = receiverSide (withReply input.privateState.rest.state packet.id (r.values.carried a.payload.val a.target.val).2).tcp_receivers := by
        cases heard with
        | plain _ steps => exact (sack_unheard _ _ _ _ _ steps).1
        | paced _ steps => exact (bbr_unheard _ _ _ _ _ steps).1
      refine .inl ⟨(receiverSide_rescored ..).trans ((receiverSide_withoutOptions _).trans (same.trans ?_)), rfl, rfl⟩
      unfold withReply
      cases input.privateState.rest.state.tcp_receivers <;> rfl
    | header =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does
      exact .inl ⟨rfl, rfl, rfl⟩
    | roceData => exact .inr ⟨call.remote, .roceData, plan, timer, .inr (.inl rfl), does, rfl⟩
    | plainFeedback =>
      obtain ⟨_, _, count, _, _, _, _, _, how, rfl, _⟩ := does
      rcases how with ⟨_, g, _, at', one, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact .inl ⟨rfl, rfl, rfl⟩
    | roceFeedback | selectiveFeedback => exact .inl (pair_unheard does)
    | selectiveData =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
      exact .inl ⟨receiverSide_rescored .., rfl, rfl⟩
    | hpccData => exact .inr ⟨call.remote, .hpccData, plan, timer, .inr (.inr rfl), does, rfl⟩
    | hpccFeedback => exact .inl (pair_unheard does.2)
    | pause => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
    | credit => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
    | notice => obtain ⟨_, _, _, _, _, _, _, _, _, _, counts, starts, rfl, _⟩ := does; exact .inl ⟨receiverSide_rescored .., rfl, rfl⟩
  | HostPacingTimer =>
    rcases call with ⟨_, _, _, ⟨_, _, _, _, _, _, _, call⟩, rfl, _⟩ | ⟨_, call⟩
    · obtain ⟨_, _, _, _, _, _, _, _, T, _, _, _, rfl⟩ := call.does
      rw [call.result]
      exact .inl (bbr_unheard _ _ _ _ _ T.steps)
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .inl (alarm_unheard call)
    · obtain ⟨own, b, mark, does, eq⟩ := call.does
      rw [call.result, eq]
      cases does with
      | compute _ _ _ does | message _ _ _ does =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact .inl ⟨receiverSide_rescored .., rfl, rfl⟩
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

/-- No call of a run without Swift writes a Swift receiver. -/
theorem common_swift {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    res.nextState.privateState.rest.state.swift_receivers.map (·.receivers) = input.privateState.rest.state.swift_receivers.map (·.receivers) := by
  rcases host_untold call with same' | ⟨_, kind, plan, timer, rfl | rfl | rfl, does, eq⟩
  · exact same'.2.2
  · obtain ⟨_, _, _, _, _, _, _, takes, starts, rfl⟩ := does
    rw [eq]; cases takes; rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    rw [eq]; rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    rw [eq]; rfl

end DispatchProof.OnSpec
