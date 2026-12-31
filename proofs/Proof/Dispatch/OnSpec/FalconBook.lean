import Proof.Dispatch.OnSpec.FalconListening

/-! # A common history for the two endpoints of a Falcon flow

The receiver has a clock of its own and can answer after the sender has
finished. The source remembers both its last step and the end of the
last frame. `awake` changes only at the launch of a waiting stage. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Protocols FelProof
open FalconProof (senderAt receiverAt endsOf)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {m u : MachineState Rows}
  {p : Pair} {frame : Frame Rows} {stop T at_ : Nat}
  {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle} {gs : List image.FlowGeneratorState}
  {stages : Records} {tx tx' : falcon.FalconSender} {rx rx' : falcon.FalconReceiver}
  {ends ends' : Option image.SwiftHostReceivers} {sender : FalconSpec.Sender}

inductive Phase
  | sleeping
  | active (time last : Nat) (state : FalconSpec.Sender)

def Phase.awake (x : Phase) : Prop := x ≠ .sleeping

structure Book where
  source : Phase
  target : Listening

inductive SendRule (p : Pair) (stop time : Nat) : Phase → Phase → Prop
  | still {x} : SendRule p stop time x x
  | start : SendRule p stop time .sleeping
      (.active time 0 (FalconSpec.Sender.init p.config time stop false))
  | tick {t last s} : SendRule p stop time (.active t last s)
      (.active time last (FalconSpec.onTick p.config s stop time))
  | frame {t last s s' data finish}
      (free : last ≤ time) (left : Left p.config finish data)
      (step : FalconSpec.onFrame p.config p.path s stop time finish = .ok (s', data)) :
      SendRule p stop time (.active t last s) (.active time finish s')
  | reply {t last s s' made t3 packet} (was : Made made packet) (left : made ≤ t3) (here : t3 ≤ time)
      (step : FalconSpec.onReply p.config s stop t3 time packet = .ok s') :
      SendRule p stop time (.active t last s) (.active time last s')
  | timeout {t last s} : SendRule p stop time (.active t last s)
      (.active time last (FalconSpec.onTimer p.config s stop time))

theorem SendRule.awake {x x' : Phase} (rule : SendRule p stop T x x') : x.awake → x'.awake := by
  cases rule <;> simp [Phase.awake]

/-- An idle pulse only clears the armed bit and can rearm the receiver.
    The receiver pool advances lazily at the next step that uses it. -/
inductive ReceiveRule (p : Pair) (time : Nat) : Listening → Listening → Prop
  | still {l} : ReceiveRule p time l l
  | data {l : Listening} {last packet out due}
      (left : Left p.config last packet) (here : last ≤ time)
      (step : FalconSpec.onData p.config (FalconProof.Receiver.before p.config time l.state) time packet = .ok out) :
      ReceiveRule p time l ⟨time, out.receiver, due⟩
  | held {l : Listening} (due : l.state.ackDueNs = some time) : ReceiveRule p time l
      ⟨time, (FalconSpec.onAckTimer p.config (FalconProof.Receiver.before p.config time l.state) time).1, none⟩
  | early {l : Listening} {due} (off : l.state.ackDueNs.any (· ≤ time) = false) :
      ReceiveRule p time l { l with due }

structure Change (run : Setting HeapT M A Y) (p : Pair) (frame : Frame Rows) (b b' : Book) : Prop where
  send : SendRule p run.net.stop_time_ns.val frame.parent.key.timeNs b.source b'.source
  receive : ReceiveRule p frame.parent.key.timeNs b.target b'.target
  senderAway : frame.node ≠ p.source → b'.source = b.source
  receiverAway : frame.node ≠ p.target → b'.target = b.target ∧ Other run p frame.parent

/-- State of a sender waiting for its stage. -/
structure Waiting (p : Pair) (stop : Nat) (g : image.FlowGeneratorState) (h : image.FalconHandle)
    (tx : falcon.FalconSender) : Prop where
  ready : Dormant g h tx p.config p.power stop
  quiet : h.pacer_armed = false
  blocked : g.next_emission.status = .Blocked
  config : FalconProof.TxConfig p.config
  early : stop ≤ SwiftSpec.maxSwiftTimeNs
  some : 0 < p.config.packets

/-- The clocks used at the next sender step. -/
structure Running (p : Pair) (stop : Nat) (m : MachineState Rows) (g : image.FlowGeneratorState)
    (h : image.FalconHandle) (tx : falcon.FalconSender) (T at_ : Nat) (s : FalconSpec.Sender) : Prop where
  known : Known T stop at_ g h tx p.config p.power s
  since : Since m T
  card : Occupied m p.source.id at_

inductive PhaseAt (p : Pair) (stop : Nat) (m : MachineState Rows) (off : Prop)
    (g : image.FlowGeneratorState) (h : image.FalconHandle) (tx : falcon.FalconSender) : Phase → Prop
  | waiting (gate : off) (ready : Waiting p stop g h tx) : PhaseAt p stop m off g h tx .sleeping
  | active {T at_ : Nat} {s} (gate : ¬off) (known : Running p stop m g h tx T at_ s) :
      PhaseAt p stop m off g h tx (.active T at_ s)

def Sending (p : Pair) (stop : Nat) (m : MachineState Rows) (x : Phase)
    (gs : List image.FlowGeneratorState) (stages : Records) (ends : Option image.SwiftHostReceivers) : Prop :=
  ∃ g h tx, gs[p.place]? = some g ∧ g.flow = p.flow ∧ g.kind = .Falcon h ∧ senderAt ends p.flow = some tx ∧
    PhaseAt p stop m (OnSpec.Dormant stages p.place) g h tx x

def Receiving (run : Setting HeapT M A Y) (p : Pair) (awake : Prop) (m : MachineState Rows)
    (l : Listening) (ends : Option image.SwiftHostReceivers) : Prop :=
  ∃ rx, receiverAt ends p.flow = some rx ∧ ListeningAt run p awake m l rx

structure Together (run : Setting HeapT M A Y) (p : Pair) (m : MachineState Rows) (b : Book)
    (owner : NodeDescriptor) (st : RoleState Rows .host) : Prop where
  sending : owner = p.source → Sending p run.net.stop_time_ns.val m b.source
    st.privateState.rest.state.generators.val st.privateState.rest.state.stages.val st.privateState.rest.state.swift_receivers
  receiving : owner = p.target → Receiving run p b.source.awake m b.target st.privateState.rest.state.swift_receivers
  queue : Outbox p b.source.awake m st.privateState.rest.bitmaps st.privateState.waiting

variable {x : Phase} {l : Listening} {awake awake' : Prop}

theorem Running.moves (old : Running p stop m g h tx T at_ sender) (step : Crossing run m frame u) :
    Running p stop u g h tx T at_ sender :=
  ⟨old.known, old.since.moves step, old.card.moves step⟩

theorem Sending.moves (old : Sending p stop m x gs stages ends) (step : Crossing run m frame u) :
    Sending p stop u x gs stages ends := by
  obtain ⟨g, h, tx, get, flow, kind, read, phase⟩ := old
  refine ⟨g, h, tx, get, flow, kind, read, ?_⟩
  cases phase with
  | waiting gate ready => exact .waiting gate ready
  | active gate now => exact .active gate (now.moves step)

theorem Receiving.moves (old : Receiving run p awake m l ends) (step : Crossing run m frame u)
    (off : Other run p frame.parent) (more : awake → awake') :
    Receiving run p awake' u l ends := by
  obtain ⟨rx, read, at'⟩ := old
  exact ⟨rx, read, at'.moves step off more⟩

def history (run : Setting HeapT M A Y) (p : Pair) : History (r := run) Book withRows where
  atHost := Together run p
  onWire b c := Travels p b.source.awake c.past c.packet c.bitmap
  record b f b' := Change run p f b b'
  beside {m u f b b' n st} step change ne old := by
    refine ⟨fun home => ?_, fun home => ?_, old.queue.later step change.send.awake⟩
    · rw [change.senderAway (home ▸ Ne.symm ne)]
      exact (old.sending home).moves step
    · obtain ⟨same, off⟩ := change.receiverAway (home ▸ Ne.symm ne)
      rw [same]
      exact (old.receiving home).moves step off change.send.awake
  later {f h h' d row P Q} change later prev :=
    Travels.later (p := p) (d := d) (row := row) prev change.send.awake later

end DispatchProof.OnSpec.Falcon
