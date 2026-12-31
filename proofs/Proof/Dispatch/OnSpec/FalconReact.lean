import Proof.Dispatch.OnSpec.FalconAct

/-! # From the received packet and its live bits through the sender to completion

The reply has two times before this arrival. The receiver made it,
then its card stamped it when it left. No test of the present state
of the receiver or of whether the sender is finished is needed. -/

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

variable {position : Usize} {out : Reaction} {hops : Option Hops}
  {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState}

def ReplyEffect (run : Setting HeapT M A Y) (p : Pair) (a : Raw) (d : image.PacketDescriptor)
    (position : Usize) (g : image.FlowGeneratorState) (h : image.FalconHandle)
    (was ends : Option image.SwiftHostReceivers) (out : Reaction)
    (_ : Nat) (last : Nat) (s : FalconSpec.Sender) (tx : falcon.FalconSender) : Prop :=
  ∃ made t3 e s' h' tx', Made made e ∧ made ≤ t3 ∧ t3 ≤ a.key.time_ns.val ∧
    FalconSpec.onReply p.config s run.net.stop_time_ns.val t3 a.key.time_ns.val e = .ok s' ∧
    Known a.key.time_ns.val run.net.stop_time_ns.val last out.generator h' tx' p.config p.power s' ∧
    FalconProof.Moved g h out.generator h' ∧ FalconProof.PutSender g.flow tx' was ends ∧
    FalconProof.Replaces h.timer_ns h'.timer_ns ⟨out.superseded, out.deadline, out.tick⟩ ∧
    out.generator.feedback.arrivals.val = g.feedback.arrivals.val + 1 ∧
    out.tick.map (·.val) = s.pacer.scheduled s'.pacer ∧ out.token = h.pacing_timer_payload ∧
    ∃ said header bits table result bytes,
      Into.FalconSays d.kind said header ∧
      FalconBits d.kind (run.values.carried a.payload.val a.target.val).bitmap bits ∧
      FalconProof.ReplyIs ⟨said, header, bits⟩ t3 e ∧ RootTable run.image.nodes run.net a.target position table ∧
      FalconProof.TableOk p.config table ∧
      falcon.on_reply tx table ⟨said, header, bits⟩ a.key.time_ns run.SPRAY = ok (.Ok result, tx') ∧
      FalconProof.OutcomeIs result p.config s e t3 a.key.time_ns.val run.SPRAY ∧
      finalBytes tx' = ok bytes ∧ out.ended = ending result.completed tx'.control.total_bytes header.t1_ns bytes

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem reacted (remote : a.kind = .RemoteArrival) (came : Brings run.values.content a d)
    (get : input.privateState.rest.state.generators.val[position.val]? = some g)
    (own : g.flow = d.flow) (flow : g.flow = p.flow)
    (heard : falconHears run.image.nodes run.SPRAY (run.values.carried a.payload.val a.target.val).bitmap
      input.privateState.rest.state.swift_receivers ends run.net d hops sel link position g a out) :
    ∃ h, g.kind = .Falcon h ∧ Acts run p m b input.privateState.rest g h
      (ReplyEffect run p a d position g h input.privateState.rest.state.swift_receivers ends out) := by
  obtain ⟨said, header, bits, h, table, tx, _, result, tx', _, _, bytes, tells, option, kind, root,
    put, note, step, settle, final, rfl⟩ := heard
  obtain ⟨on, made, t3, e, returned, wasMade, left, reply⟩ :=
    (c.incoming remote came).feedback (own.symm.trans flow) tells option
  rw [← own] at put
  refine ⟨h, kind, c.acts get flow kind (.inl on) ?_⟩
  intro T last s z _ home read current
  cases read.symm.trans put.changed.1
  have was := current.known
  have target : a.target.val = p.source.id :=
    (show a.target.val = id from c.step.owner).trans (congrArg NodeDescriptor.id home)
  have built := c.pos.roots c.pr was.config (a := a) target (c.loc.unique get flow).2 root
  obtain ⟨h', s', spec, effect, stands, moved, replaces, arrivals, tick⟩ :=
    FalconProof.reply_spec was.stands was.config built reply (wasMade.arrives left returned)
      (current.since _ c.step.live) c.step.early was.early note step settle
  exact ⟨_, _, _, _, _, _, wasMade, left, returned, spec, was.reply spec stands, moved, put.changed.2,
    replaces, arrivals, tick, rfl, _, _, _, _, _, _, tells, option, reply, root, built, step, effect, final, rfl⟩

theorem reply_sent (remote : a.kind = .RemoteArrival) (came : Brings run.values.content a d)
    (get : input.privateState.rest.state.generators.val[position.val]? = some g)
    (own : g.flow = d.flow) (flow : g.flow = p.flow)
    (heard : falconHears run.image.nodes run.SPRAY (run.values.carried a.payload.val a.target.val).bitmap
      input.privateState.rest.state.swift_receivers ends run.net d hops sel link position g a out) :
    ¬OnSpec.Dormant input.privateState.rest.state.stages.val p.place ∧
    SentBy p run.net.stop_time_ns.val u b.source a.key.time_ns.val out.generator ends := by
  obtain ⟨_, _, _, last, _, _, start, _, live, current, _, _, _, s', _, _, made, left, here, spec,
    known, moved, put, _⟩ := c.reacted remote came get own flow heard
  have rule : SendRule p run.net.stop_time_ns.val a.key.time_ns.val b.source
      (.active a.key.time_ns.val last s') := by
    rw [start]
    exact .reply made left here spec
  exact ⟨live, sent_by rule flow moved put known c.step.later (current.card.moves c.step)⟩

end AtCall

end DispatchProof.OnSpec.Falcon
