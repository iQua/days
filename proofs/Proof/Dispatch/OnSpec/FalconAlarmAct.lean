import Proof.Dispatch.OnSpec.FalconAct

/-! # Both live calls on a Falcon sender's token

The pacing call can replace the old timeout. At a live expiry the
timeout has just been consumed, so the call only posts the next one. -/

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

variable {change : FalconChange}

def AlarmEffect (p : Pair) (stop : Nat) (a : Raw) (g : image.FlowGeneratorState) (h : image.FalconHandle)
    (ends : Option image.SwiftHostReceivers) (change : FalconChange)
    (_ : Nat) (last : Nat) (s : FalconSpec.Sender) (tx : falcon.FalconSender) : Prop :=
  ∃ h' tx' s', Known a.key.time_ns.val stop last change.generator h' tx' p.config p.power s' ∧
    FalconProof.Moved g h change.generator h' ∧ FalconProof.PutSender g.flow tx' ends change.ends ∧
    change.generator.feedback.arrivals = g.feedback.arrivals ∧
    ((a.kind = .PacingTimer ∧ tx' = tx ∧ h.pacer_armed = true ∧ h.pacing_timer_payload = a.payload ∧
      g.next_emission.departure_time_ns = a.key.time_ns ∧ s' = FalconSpec.onTick p.config s stop a.key.time_ns.val ∧
      FalconProof.Replaces h.timer_ns h'.timer_ns change.timers ∧ change.timers.tick_ns.map (·.val) = s'.pacer.due) ∨
    (a.kind = .RetransmissionTimeout ∧ OnTime a h ∧ s' = FalconSpec.onTimer p.config s stop a.key.time_ns.val ∧
      change.timers.superseded_ns = none ∧ change.timers.timer_ns = h'.timer_ns ∧
      change.timers.tick_ns.map (·.val) = s.pacer.scheduled s'.pacer))

theorem alarm_other (does : FalconAlarm k a g h (some change)) :
    (f ≠ g.flow → senderAt change.ends f = senderAt k.state.swift_receivers f) ∧
      receiverAt change.ends f = receiverAt k.state.swift_receivers f := by
  cases does with
  | tick => exact ⟨fun _ => rfl, rfl⟩
  | expire _ _ put =>
    exact ⟨fun ne => (put.changed.2.senders _).trans (if_neg ne), put.changed.2.receivers _⟩

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem alarmed (get : input.privateState.rest.state.generators.val[i]? = some g) (flow : g.flow = p.flow)
    (kind : g.kind = .Falcon h) (does : FalconAlarm input.privateState.rest a g h (some change)) :
    Acts run p m b input.privateState.rest g h
      (AlarmEffect p run.net.stop_time_ns.val a g h input.privateState.rest.state.swift_receivers change) := by
  have early : a.key.time_ns.val ≤ run.net.stop_time_ns.val := c.step.early
  cases does with
  | tick time _ call _ =>
    rw [c.localFacts.now.occurs.image] at call
    have armed := (tick_endpoint kind early call).2.2.2.2.1.armed
    apply c.acts get flow kind (.inr (.inr (.inl armed)))
    intro T last s tx _ _ read current
    have was := current.known
    obtain ⟨due, _, _, h', stands, moved, replaces, arrivals, tick⟩ :=
      FalconProof.tick_spec was.stands was.config read (current.since _ c.step.live) early was.early call
    exact ⟨h', tx, _, was.tick stands, moved, knows_same read, arrivals,
      .inl ⟨time, rfl, due.armed, due.token, due.time, rfl, replaces, tick⟩⟩
  | expire time due put onTimer settle _ =>
    rw [c.localFacts.now.occurs.image] at settle
    apply c.acts get flow kind (.inr (.inr (.inr (by rw [due.1]; rfl))))
    intro T last s tx _ _ read current
    cases read.symm.trans put.changed.1
    have was := current.known
    obtain ⟨h', stands, moved, none_, timer, arrivals, tick⟩ :=
      FalconProof.timer_spec was.stands was.config (current.since _ c.step.live) early was.early onTimer settle
    exact ⟨h', _, _, was.timeout stands, moved, put.changed.2, arrivals,
      .inr ⟨time, due, rfl, none_, timer, tick⟩⟩

theorem alarm_sent (get : input.privateState.rest.state.generators.val[i]? = some g) (flow : g.flow = p.flow)
    (kind : g.kind = .Falcon h) (does : FalconAlarm input.privateState.rest a g h (some change)) :
    ∃ x, SendRule p run.net.stop_time_ns.val a.key.time_ns.val b.source x ∧
      Sending p run.net.stop_time_ns.val u x (input.privateState.rest.state.generators.val.set i change.generator)
        input.privateState.rest.state.stages.val change.ends := by
  obtain ⟨_, last, _, _, start, _, live, current, _, _, s', known, moved, put, _, how⟩ :=
    c.alarmed get flow kind does
  have rule : SendRule p run.net.stop_time_ns.val a.key.time_ns.val b.source
      (.active a.key.time_ns.val last s') := by
    rw [start]
    rcases how with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact .tick
    · exact .timeout
  have saved := sent_by rule flow moved put known c.step.later (current.card.moves c.step)
  obtain ⟨_, rfl⟩ := c.loc.unique get flow
  exact saved.row get live

end AtCall

end DispatchProof.OnSpec.Falcon
