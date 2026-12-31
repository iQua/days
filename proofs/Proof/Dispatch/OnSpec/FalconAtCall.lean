import Proof.Dispatch.OnSpec.FalconStage

/-! # One host step of a pair in the run -/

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

structure AtCall (r : Setting HeapT M A Y) (p : Pair) (m u : MachineState Rows) (b : Book)
    (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop where
  step : Crossing r m (hostFrame id slot a mark input res) u
  before : (history r p).At m b
  pos : PlacedPair r p
  pr : Premises r
  initial : Boot r.net
  small : id < r.image.nodes.length
  localFacts : Input r slot a input

abbrev Handled (run : Setting HeapT M A Y) (p : Pair) (u : MachineState Rows) (b : Book)
    (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ b', (history run p).Advances u b (hostFrame id slot a mark input res) b'

def SentStep (run : Setting HeapT M A Y) (p : Pair) (u : MachineState Rows) (b : Book)
    (id slot : Nat) (a : Raw) (s : image.HostState) : Prop :=
  (⟨id, .host, slot⟩ : NodeDescriptor) = p.source → ∃ x,
    SendRule p run.net.stop_time_ns.val a.key.time_ns.val b.source x ∧
    Sending p run.net.stop_time_ns.val u x s.generators.val s.stages.val s.swift_receivers

def HeardStep (run : Setting HeapT M A Y) (p : Pair) (u : MachineState Rows) (b : Book)
    (id slot : Nat) (a : Raw) (ends : Option image.SwiftHostReceivers) : Prop :=
  (⟨id, .host, slot⟩ : NodeDescriptor) = p.target → ∃ l,
    ReceiveRule p a.key.time_ns.val b.target l ∧ Receiving run p b.source.awake u l ends

theorem Receiving.later {on on' : Prop} (old : Receiving run p on m l ends) (more : on → on') :
    Receiving run p on' m l ends := by
  obtain ⟨rx, read, was⟩ := old
  exact ⟨rx, read, was.hears, was.since, was.token, fun t mem =>
    ⟨more (was.event t mem).1, (was.event t mem).2⟩⟩

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem old : Together run p m b ⟨id, .host, slot⟩ input := c.before.input c.step

theorem loc : Located p ⟨id, .host, slot⟩ input.privateState.rest.state.generators.val :=
  c.pos.located c.pr c.step.member c.localFacts.now

theorem post : Located p ⟨id, .host, slot⟩ res.nextState.privateState.rest.state.generators.val := by
  obtain ⟨_, sync⟩ := c.step.result
  have same : u.localState ⟨id, .host, slot⟩ = res.nextState := c.step.here
  rw [← same]
  exact c.pos.located c.pr c.step.member (occurs sync c.step.member)

theorem incoming (remote : a.kind = .RemoteArrival) (came : Brings run.values.content a d) :
    Travels p b.source.awake (· ≤ a.key.time_ns.val) d (run.values.carried a.payload.val a.target.val).bitmap :=
  c.before.arrives c.step.live remote came

theorem silent (no : NoTraffic run res) : Departures p b.source.awake run res :=
  fun e child remote _ carried =>
    Travels.control (fun body => no _ child remote ((c.step.identity c.pr.listed child remote carried).2.mpr body))

theorem waiting :
    Outbox p b.source.awake u input.privateState.rest.bitmaps input.privateState.waiting :=
  c.old.queue.later c.step (fun a => a)

theorem finish
    (source : SentStep run p u b id slot a res.nextState.privateState.rest.state)
    (target : HeardStep run p u b id slot a res.nextState.privateState.rest.state.swift_receivers)
    (queue : Outbox p b.source.awake u res.nextState.privateState.rest.bitmaps res.nextState.privateState.waiting)
    (leaves : Departures p b.source.awake run res) :
    Handled run p u b id slot a mark input res := by
  let n : NodeDescriptor := ⟨id, .host, slot⟩
  have tx : ∃ x, SendRule p run.net.stop_time_ns.val a.key.time_ns.val b.source x ∧
      (n ≠ p.source → x = b.source) ∧ (n = p.source → Sending p run.net.stop_time_ns.val u x
        res.nextState.privateState.rest.state.generators.val res.nextState.privateState.rest.state.stages.val
        res.nextState.privateState.rest.state.swift_receivers) := by
    by_cases home : n = p.source
    · obtain ⟨x, rule, sent⟩ := source home
      exact ⟨x, rule, fun off => (off home).elim, fun _ => sent⟩
    · exact ⟨_, .still, fun _ => rfl, fun hit => (home hit).elim⟩
  have rx : ∃ l, ReceiveRule p a.key.time_ns.val b.target l ∧
      (n ≠ p.target → l = b.target) ∧ (n = p.target → Receiving run p b.source.awake u l
        res.nextState.privateState.rest.state.swift_receivers) := by
    by_cases home : n = p.target
    · obtain ⟨l, rule, heard⟩ := target home
      exact ⟨l, rule, fun off => (off home).elim, fun _ => heard⟩
    · exact ⟨_, .still, fun _ => rfl, fun hit => (home hit).elim⟩
  obtain ⟨x, send, keep, here⟩ := tx
  obtain ⟨l, hear, stay, there⟩ := rx
  have change : Change run p (hostFrame id slot a mark input res) b ⟨x, l⟩ :=
    ⟨send, hear, keep, fun off => ⟨stay off, c.pos.other c.pr c.step off⟩⟩
  refine ⟨⟨x, l⟩, change, ?_, fun e child remote d carried =>
    (leaves e child remote d carried).later send.awake (fun _ x => x)⟩
  change Together run p u _ _ _
  refine ⟨here, fun home => (there home).later send.awake, ?_⟩
  intro stamp d mem flow kind
  obtain ⟨awake, rest⟩ := queue stamp d mem flow kind
  exact ⟨send.awake awake, rest⟩

theorem follows (no : NoTraffic run res) (follow : Follows input a mark seq plan res timer)
    (source : Located p ⟨id, .host, slot⟩ plan.rest.state.generators.val →
      SentStep run p u b id slot a plan.rest.state)
    (target : HeardStep run p u b id slot a plan.rest.state.swift_receivers)
    (queue : Outbox p b.source.awake u plan.rest.bitmaps plan.waiting) :
    Handled run p u b id slot a mark input res := by
  have post := c.post
  rw [follow.rest] at post
  apply c.finish _ _ _ (c.silent no)
  · rw [follow.rest]; exact source post
  · rw [follow.rest]; exact target
  · rw [follow.rest, follow.waiting]; exact queue

theorem beside (loc : Located p ⟨id, .host, slot⟩ s.generators.val)
    (batch : BesidePair p a.key.time_ns input.privateState.rest.state.generators.val s.generators.val
      input.privateState.rest.state.stages.val s.stages.val)
    (same : senderAt s.swift_receivers p.flow = senderAt input.privateState.rest.state.swift_receivers p.flow) :
    SentStep run p u b id slot a s := by
  intro home
  obtain ⟨_, move, post⟩ := ((c.old.sending home).moves c.step).batch loc home c.step.early c.step.later batch same
  exact ⟨_, move.follows .still, post⟩

theorem unaltered (off : Other run p (wire a mark))
    (same : receiverAt ends p.flow = receiverAt input.privateState.rest.state.swift_receivers p.flow) :
    HeardStep run p u b id slot a ends := by
  intro home
  obtain ⟨rx, read, present⟩ := c.old.receiving home
  exact ⟨_, .still, rx, same.trans read, present.moves c.step off (fun h => h)⟩

theorem unchanged {q q' : List Seen}
    (off : Other run p (wire a mark)) (leaves : Departures p b.source.awake run res)
    (same : Apart a.key.time_ns input.privateState.rest.state res.nextState.privateState.rest.state q q')
    (queue : Outbox p b.source.awake u res.nextState.privateState.rest.bitmaps res.nextState.privateState.waiting) :
    Handled run p u b id slot a mark input res :=
  c.finish (c.beside c.post same.beside.pair (by unfold senderAt; rw [same.ends]))
    (c.unaltered off (by unfold receiverAt; rw [same.ends])) queue leaves

end AtCall

end DispatchProof.OnSpec.Falcon
