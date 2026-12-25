import Proof.Dispatch.OnSpec.State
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

/-- The three tables of receivers do not change. -/
def Untold (s s' : image.HostState) : Prop :=
  s'.tcp_receivers = s.tcp_receivers ∧ s'.roce_receivers = s.roce_receivers ∧ s'.swift_receivers = s.swift_receivers

/-- Feedback at a queue pair writes no receiver. -/
theorem pair_unheard {sent : Sent} {carried : Carried} {hears : Hears} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}
    (does : pairReplies sent carried hears .host input a plan timer) :
    Untold input.privateState.rest.state plan.rest.state := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, rfl⟩, _, rfl, _, rfl, _⟩ := does; exact ⟨rfl, rfl, rfl⟩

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
  rcases call with ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ | ⟨_, p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩
  · rw [call.result]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call.does
    exact ⟨rfl, rfl, rfl⟩
  · split at pick
    · obtain ⟨_, rfl⟩ := pick; exact ⟨rfl, rfl, rfl⟩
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
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  cases h with
  | HostTxReady => exact .inl (wakes_unheard (r := r) (write := fun _ d => d) (by rw [writing_none rfl]; exact call))
  | SwitchTxReady => exact .inl (wakes_unheard (r := r) (write := fun _ d => d) (by rw [writing_none rfl]; exact call))
  | HostTxComplete => exact .inl (complete call)
  | SwitchTxComplete => exact .inl (complete call)
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    obtain ⟨_, _, b, _, does, eq⟩ := call.does
    rw [call.result, eq]
    cases does with
    | preloaded => exact .inl ⟨rfl, rfl, rfl⟩
    | constant _ _ _ _ _ _ stored => simp only [stored]; exact .inl ⟨rfl, rfl, rfl⟩
    | tcp _ _ _ _ _ _ _ _ stored => simp only [stored]; exact .inl ⟨rfl, rfl, rfl⟩
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .inl (alarm_unheard call)
    · rw [call.result]
      cases call.does with
      | stale => exact .inl ⟨rfl, rfl, rfl⟩
      | due R => exact .inl ⟨rfl, rfl, rfl⟩
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    obtain ⟨kind, does⟩ := call.does
    cases kind with
    | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
    | dcqcn =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
    | tcpData => exact .inr ⟨call.remote, .tcpData, plan, timer, .inl rfl, does, rfl⟩
    | tcpAck =>
      obtain ⟨_, _, _, _, _, _, b', _, _, credits, ends, starts, rfl⟩ := does
      cases credits <;> exact .inl ⟨rfl, rfl, rfl⟩
    | roceData => exact .inr ⟨call.remote, .roceData, plan, timer, .inr (.inl rfl), does, rfl⟩
    | plainFeedback =>
      obtain ⟨_, _, count, _, _, _, _, _, how, rfl, _⟩ := does
      rcases how with ⟨_, g, _, at', one, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact .inl ⟨rfl, rfl, rfl⟩
    | cnp => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
    | roceFeedback | selectiveFeedback => exact .inl (pair_unheard does)
    | selectiveData =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
      exact .inl ⟨rfl, rfl, rfl⟩
    | hpccData => exact .inr ⟨call.remote, .hpccData, plan, timer, .inr (.inr rfl), does, rfl⟩
    | hpccFeedback => exact .inl (pair_unheard does.2)
    | pause => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
    | credit => obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
    | notice => obtain ⟨_, _, _, _, _, _, _, _, _, _, counts, starts, rfl, _⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact .inl (alarm_unheard call)
    · obtain ⟨own, b, mark, does, eq⟩ := call.does
      rw [call.result, eq]
      cases does with
      | source _ _ _ does => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
      | compute _ _ _ _ does | message _ _ _ does =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact .inl ⟨rfl, rfl, rfl⟩
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

/-- No call of a run without Swift writes a Swift receiver. -/
theorem common_swift {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    res.nextState.privateState.rest.state.swift_receivers = input.privateState.rest.state.swift_receivers := by
  rcases host_untold call with same' | ⟨_, kind, plan, timer, rfl | rfl | rfl, does, eq⟩
  · exact same'.2.2
  · obtain ⟨_, _, _, _, _, _, _, takes, starts, rfl⟩ := does
    rw [eq]; cases takes; rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    rw [eq]; rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    rw [eq]; rfl

end DispatchProof.OnSpec
