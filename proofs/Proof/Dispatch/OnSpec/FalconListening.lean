import Proof.Dispatch.OnSpec.FalconService

/-! # The event of the receiver's delayed ACK

A delayed ACK has an event at or before the time the receiver must answer.
A pacing event cannot be erased by timeout replacement. If a different
event is dispatched first, this one is still in the pending list. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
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


open Protocols
variable {tx tx' : falcon.FalconSender} {ends ends' : Option image.SwiftHostReceivers}
  {k stop : Nat} {h' : image.FalconHandle} {f : event.FlowId} {time : U64}
  {owner : NodeDescriptor} {node : event.NodeId}


variable {rx rx' : falcon.FalconReceiver} {T at_ : Nat} {cfg : FalconSpec.Config}
  {sender sender' : FalconSpec.Sender} {receiver receiver' : FalconSpec.Receiver} {pending : Option Nat}
  {P Q : Nat → Prop} {awake awake' : Prop} {row row' : Option image.SackReply}
  {reply : FalconSpec.Reply} {e : DaysExecutor.Event} {hdr : falcon.FalconDataHeader}
  {bits : Nat → Option image.SackReply}

variable {p : Pair} {o : Option Ack} {ack : Ack} {bits' : Nat → Option image.SackReply}
  {j : event.PayloadId} {ready : Bool} {stamp : Option Nat}

/-- A token can be identified even at a cut with no pending event. -/
structure AckPin (r : Setting HeapT M A Y) (p : Pair) (j : event.PayloadId) : Prop where
  ticks : (r.image.packetIdentity j.val).kind = .rocePacingTimer
  named : (r.image.packetIdentity j.val).flow = p.flow.val
  loaded : ∃ x, r.values.loaded j.val = some x ∧ x.2.kind = .FalconAckTimer

/-- True of an event that does not take this pair's ACK. -/
def Other (run : Setting HeapT M A Y) (p : Pair) (e : DaysExecutor.Event) : Prop :=
  e.target = p.target.id → e.kind = .pacingTimer → ∀ j, AckPin run p j → e.payload ≠ j.val

theorem Other.notPacing (off : e.kind ≠ .pacingTimer) : Other run p e :=
  fun _ eq => (off eq).elim

theorem Other.plain (off : OtherTimer run a) : Other run p (wire a mark) := by
  intro _ pacing j pin same
  have timer : a.kind = .PacingTimer := by
    change kind a.kind = _ at pacing
    cases k : a.kind <;> rw [k] at pacing <;> first | rfl | cases pacing
  exact off.2 timer (.inr (show TimedBy run.image run.values.loaded .FalconAckTimer a from
    by rw [TimedBy, HostArm.Ticks, show a.payload = j from UScalar.eq_of_val_eq same]; exact ⟨pin.ticks, pin.loaded⟩))

theorem Other.atSender (tag : TimedBy run.image run.values.loaded .FalconPacingTimer a) :
    Other run p (wire a mark) := by
  intro _ _ j pin same
  obtain ⟨x, get, tag⟩ := tag.2
  obtain ⟨y, get', tag'⟩ := pin.loaded
  rw [show a.payload.val = j.val from same, get'] at get
  cases get
  cases tag.symm.trans tag'

theorem Other.atReceiver (flow : f.val = tokenFlow run.image a) (apart : f ≠ p.flow) :
    Other run p (wire a mark) := by
  intro _ _ j pin same
  apply apart
  apply UScalar.eq_of_val_eq
  rw [flow, tokenFlow, show a.payload.val = j.val from same, pin.named]

def Alert (p : Pair) (m : MachineState Rows) (j : event.PayloadId) (t : Nat) : Prop :=
  ∃ e ∈ m.pending, e.target = p.target.id ∧ e.kind = .pacingTimer ∧ e.payload = j.val ∧ e.key.timeNs = t

theorem Alert.moves (has : Alert p m j T) (pin : AckPin run p j) (step : Crossing run m frame u)
    (off : Other run p frame.parent) : Alert p u j T := by
  obtain ⟨e, mem, home, kind, same, rfl⟩ := has
  have ne : e ≠ frame.parent := by
    rintro rfl
    exact off home kind _ pin same
  refine ⟨e, ?_, home, kind, same, rfl⟩
  rw [step.pending]
  exact non_timer_stays mem ne (by rw [kind]; decide)

theorem Alert.bound (has : Alert p m j T) (step : Crossing run m frame u) :
    frame.parent.key.timeNs ≤ T := by
  obtain ⟨e, mem, _, kind, _, rfl⟩ := has
  by_cases eq : e = frame.parent
  · rw [eq]
  apply step.later
  rw [step.pending]
  exact non_timer_stays mem eq (by rw [kind]; decide)

/-- This book records the receiver clock and the current bound on its next ACK event. -/
structure Listening where
  time : Nat
  state : FalconSpec.Receiver
  due : Option Nat

variable {l : Listening}

structure ListeningAt (run : Setting HeapT M A Y) (p : Pair) (awake : Prop) (m : MachineState Rows)
    (l : Listening) (rx : falcon.FalconReceiver) : Prop where
  hears : Hears l.time run.net.stop_time_ns.val rx p.config l.state l.due
  since : Since m l.time
  token : AckPin run p rx.ack_timer_payload
  event : ∀ t ∈ l.due, awake ∧ Alert p m rx.ack_timer_payload t

theorem ListeningAt.moves (old : ListeningAt run p awake m l rx)
    (step : Crossing run m frame u) (off : Other run p frame.parent) (more : awake → awake') :
    ListeningAt run p awake' u l rx :=
  ⟨old.hears, old.since.moves step, old.token, fun t mem =>
    ⟨more (old.event t mem).1, (old.event t mem).2.moves old.token step off⟩⟩

theorem ListeningAt.called (old : ListeningAt run p awake m l rx)
    (step : Crossing run m frame u) (armed : rx.ack_timer_armed = true) :
    awake ∧ Hears l.time run.net.stop_time_ns.val rx p.config l.state (some frame.parent.key.timeNs) := by
  obtain ⟨t, ev⟩ := Option.isSome_iff_exists.mp (old.hears.armed.symm.trans armed)
  obtain ⟨on, live⟩ := old.event _ ev
  have le := live.bound step
  have earlier := old.hears.soon _ ev
  refine ⟨on, old.hears.waits, old.hears.config, old.hears.early, old.hears.heard, armed,
    ?_, old.hears.due, ?_⟩
  · intro _ mem; cases mem
    exact ⟨le.trans earlier.1, fun d mem => le.trans (earlier.2 d mem)⟩
  · intro _ mem; cases mem
    exact le.trans (old.hears.set_ _ ev)

/-- The posted pulse, if any, occurs in the actual output of this frame. -/
def PulseSent (a : Raw) (j : event.PayloadId) (due : Option U64) (res : TransitionResult Rows .host) : Prop :=
  ∀ t ∈ due, ∃ e ∈ res.children, e.target = a.target.val ∧ e.kind = .pacingTimer ∧
    e.payload = j.val ∧ e.key.timeNs = t.val

theorem pulse_sent {due : Option U64} (follow : Follows input a mark seq plan res timer)
    (sends : ∀ x ∈ drainOps a.target j due, x ∈ plan.ops) : PulseSent a j due res := by
  intro t mem
  have op : (⟨a.target, .PacingTimer, j, t⟩ : scalar.ChildEmission) ∈ plan.ops :=
    sends _ (by cases due <;> cases mem; exact .head _)
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp op
  rw [follow.sends]
  have member := List.mem_of_getElem? (show (emits a seq.val plan.ops)[i]? = some
      ⟨⟨t.val, eventPhase .pacingTimer, a.target.val, seq.val + i⟩, a.target.val, .pacingTimer, j.val, false⟩ from by
    rw [emits, List.getElem?_mapIdx, at']; rfl)
  exact ⟨_, member, rfl, rfl, rfl, rfl⟩

theorem pulse_pending (step : Crossing run m (hostFrame id slot a mark input res) u)
    (home : a.target.val = p.target.id)
    (sent : PulseSent a rx.ack_timer_payload (ackDue rx stop) res)
    (kept : ∀ t ∈ pending, Alert p u rx.ack_timer_payload t) :
    ∀ t ∈ pendingAck stop rx pending, Alert p u (armedReceiver rx stop).ack_timer_payload t := by
  rw [armedReceiver.token]
  unfold pendingAck
  split
  · rename_i yes
    intro t mem
    obtain ⟨v, due, rfl⟩ := Option.map_eq_some_iff.mp mem
    obtain ⟨e, child, target, rest⟩ := sent v (by rw [ackDue, if_pos yes]; exact due)
    exact ⟨e, step.child child, target.trans home, rest⟩
  · exact kept

end DispatchProof.OnSpec.Falcon
