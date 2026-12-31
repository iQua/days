import Proof.Dispatch.OnSpec.FalconDataAct

/-! # The receiver's ACK pulse

A pulse that finds a due ACK answers exactly at its deadline. A pulse
that arrives early can arm the next timer but cannot make a packet.
The conclusions hold with a finished sender as well. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Protocols FelProof
open FalconProof (senderAt receiverAt endsOf)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {m u : MachineState Rows}
  {p : Pair} {frame : Frame Rows} {stop T at_ : Nat}
  {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle} {gs : List image.FlowGeneratorState}
  {stages : Records} {tx tx' : falcon.FalconSender} {rx rx' : falcon.FalconReceiver}
  {ends ends' : Option image.SwiftHostReceivers} {sender : FalconSpec.Sender}
variable {id slot i : Nat} {b b' : Book} {x x' : Phase} {l l' : Listening}
  {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {f : event.FlowId} {d : image.PacketDescriptor}
  {s s' : image.HostState} {k : HostArm.Kept} {owner : NodeDescriptor} {now : U64}

variable {o : Option Ack} {hdr : falcon.FalconDataHeader} {label : U32}
  {arrival : falcon.FalconArrival} {reply : Option falcon.FalconReply}
  {sourced next count : U64} {wake : Bool}

abbrev onPulse (p : Pair) (l : Listening) (time : Nat) :=
  FalconSpec.onAckTimer p.config (FalconProof.Receiver.before p.config time l.state) time

def PulseEffect (p : Pair) (b : Book) (stop time : Nat) (rx rx' : falcon.FalconReceiver)
    (ready : Bool) (o : Option Ack) : Prop :=
  b.source.awake ∧ Hears b.target.time stop rx p.config b.target.state (some time) ∧
    FalconProof.ackTimer rx' = (rx.ack_timer_payload, false) ∧
    Responds p time ready o (onPulse p b.target time).2 ∧
    if b.target.state.ackDueNs.any (· ≤ time) then
      b.target.state.ackDueNs = some time ∧ rx'.ack_due_ns = none ∧
      Hears time stop rx' p.config (onPulse p b.target time).1 none
    else o = none ∧ rx' = { rx with ack_timer_armed := false } ∧
      Hears b.target.time stop (armedReceiver rx' stop) p.config b.target.state (pendingAck stop rx' none)

theorem pulse_due (yes : l.state.ackDueNs.any (· ≤ T) = true) :
    (onPulse p l T).1.ackDueNs = none := by
  unfold onPulse FalconSpec.onAckTimer
  rw [ite_eq_left (show (FalconProof.Receiver.before p.config T l.state).ackDueNs.any _ = true from yes)]
  rfl

theorem pulse_early (off : l.state.ackDueNs.any (· ≤ T) = false) :
    (onPulse p l T).2 = none := by
  unfold onPulse FalconSpec.onAckTimer
  rw [ite_eq_right (show ¬(FalconProof.Receiver.before p.config T l.state).ackDueNs.any _ = true by
    change ¬l.state.ackDueNs.any (· ≤ T) = true; rw [off]; decide)]

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem pulse_effect
    (read : receiverAt input.privateState.rest.state.swift_receivers p.flow = some rx)
    (armed : rx.ack_timer_armed = true) (called : falcon.on_ack_timer rx a.key.time_ns = ok (reply, rx'))
    (issued : IssuesAck a.target run.net.nodes.val.length p.flow (HostArm.occupied input) input.privateState.wake
      input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets rx'.label
      reply next sourced wake o) :
    PulseEffect p b run.net.stop_time_ns.val a.key.time_ns.val rx rx'
      (FalconProof.wakes (HostArm.occupied input) input.privateState.wake) o := by
  have old := (c.listener read).2
  obtain ⟨awake, hears⟩ := old.called c.step armed
  have time : b.target.time ≤ a.key.time_ns.val := old.since _ c.step.live
  have early : a.key.time_ns.val ≤ SwiftSpec.maxSwiftTimeNs := c.step.early.trans hears.early
  obtain ⟨value, again, answer, due, rests, token⟩ := Protocols.success
    (FalconProof.on_ack_timer_spec hears.config hears.waits.receives a.key.time_ns time early)
  cases CardProof.same (called.symm.trans again)
  dsimp only at answer due rests token
  have idle : rx'.ack_timer_armed = false := congrArg Prod.snd token
  have after := Hears.held (now := a.key.time_ns.val) hears time due rests idle
  refine ⟨awake, hears, token, ?_⟩
  by_cases on : b.target.state.ackDueNs.any (· ≤ a.key.time_ns.val) = true
  · rw [ite_eq_left on] at after ⊢
    obtain ⟨at', post, made⟩ := after
    have label : ∀ e ∈ (onPulse p b.target a.key.time_ns.val).2, e.label = rx'.label.val := by
      intro e mem
      rw [(due on).label, FalconProof.timer_label e mem]
      unfold FalconSpec.onAckTimer
      split <;> rfl
    have none_ := (due on).ackDue
    rw [pulse_due (p := p) on] at none_
    exact ⟨responds issued answer label made, at', by simpa using none_, post⟩
  · rw [ite_eq_right on] at after ⊢
    have off := Bool.eq_false_iff.mpr on
    have no := pulse_early (p := p) off
    rw [no] at answer ⊢
    cases reply with
    | some _ => contradiction
    | none =>
      obtain ⟨_, _, _, rfl⟩ := issued
      exact ⟨trivial, rfl, rests off, after⟩

theorem pulse_step {ready}
    (read : receiverAt input.privateState.rest.state.swift_receivers p.flow = some rx)
    (done : PulseEffect p b run.net.stop_time_ns.val a.key.time_ns.val rx rx' ready o)
    (pulse : PulseSent a rx'.ack_timer_payload (ackDue rx' run.net.stop_time_ns.val) res)
    (written : receiverAt ends p.flow = some (armedReceiver rx' run.net.stop_time_ns.val)) :
    HeardStep run p u b id slot a ends ∧ Answers p b.source.awake a.key.time_ns.val p.flow o := by
  obtain ⟨on, _, timer, response, next⟩ := done
  have token : rx'.ack_timer_payload = rx.ack_timer_payload := congrArg Prod.fst timer
  obtain ⟨home, old⟩ := c.listener read
  have home' : a.target.val = p.target.id :=
    Eq.trans (show a.target.val = id from c.step.owner) (congrArg NodeDescriptor.id home)
  refine ⟨fun _ => ?_, response.answers on⟩
  split at next
  · obtain ⟨due, clear, post⟩ := next
    have no : armedReceiver rx' run.net.stop_time_ns.val = rx' := by
      simp [armedReceiver, FalconProof.armedBy, clear]
    rw [no] at written
    exact ⟨_, .held due, _, written, post, c.step.later, token.symm ▸ old.token, fun _ mem => nomatch mem⟩
  · rename_i early
    refine ⟨_, .early (due := pendingAck run.net.stop_time_ns.val rx' none) (Bool.eq_false_iff.mpr early), _, written, next.2.2, old.since.moves c.step, ?_, ?_⟩
    · rw [armedReceiver.token, token]; exact old.token
    · exact fun t mem => ⟨on, pulse_pending (pending := none) c.step home' pulse (fun _ no => nomatch no) t mem⟩

end AtCall

end DispatchProof.OnSpec.Falcon
