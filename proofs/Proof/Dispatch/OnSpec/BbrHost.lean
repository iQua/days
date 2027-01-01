import Proof.Dispatch.OnSpec.BbrAlarm
import Proof.Dispatch.OnSpec.NsccFalcon

/-! # Each call of a host, seen from a flow with BBR -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Sizes

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {b : Book}
  {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g g' : image.FlowGeneratorState}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {arm : model.TransitionHandler}

/-! ## The timers of stages -/

/-- The segments of the starts join the queue in their order. -/
theorem Launched.line {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {t t' : Tables} {ms : List Begun}
    (all : Launched net node now sel t ms t') : t'.port.queue = HostArm.line now t.port.queue (ms.flatMap Begun.burst) := by
  induction all with
  | done => rfl
  | @more t t' m ms _ g s port _ _ _ _ launch _ _ ih =>
    rw [ih, List.flatMap_cons]
    change HostArm.line now port.queue _ = _
    rw [launch.queued.1.1]
    exact (List.foldl_append ..).symm

theorem Feeds.line {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel side flow step} {t t' : Tables} {ms : List Begun}
    (all : Feeds net node now sel side flow step t ms t') : t'.port.queue = HostArm.line now t.port.queue (ms.flatMap Begun.burst) := by
  obtain ⟨_, _, ⟨_, rfl, rfl⟩ | starts⟩ := all
  · rfl
  · have done := Launched.line starts; exact done

private theorem issued {awake : Prop} {node nodes flow busy pending next sourced label reply next' sourced' wake ack}
    (does : IssuesAck node nodes flow busy pending next sourced label reply next' sourced' wake ack) :
    ∀ d ∈ (ackPacket ack).toList, ∀ row, Quiet p awake d row := by
  intro d mem row
  obtain ⟨o, present, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  rcases (does.fields.2 o present).1.replies with ⟨_, kind⟩ | ⟨_, kind⟩ | ⟨_, kind⟩ <;> exact .other (by rw [kind]; exact fun x => x)

private theorem swift_only {node : event.NodeId} {nodes stop received received' seq seq' sourced sourced' : U64}
    {parent : event.Event} {packet made : image.PacketDescriptor} {header : image.SwiftDataHeader}
    {full idle pending pending' : Bool} {r r' : image.SwiftReceiverState} {out : scalar.swift.DataOut}
    (run : scalar.swift.receive_data node nodes parent packet header stop full r received seq sourced idle
      pending = ok (.Ok out, r', received', seq', sourced', pending')) (reply : out.reply = some made) :
    ¬Tells made.kind := by
  have all : Sizes.Holds (scalar.swift.receive_data node nodes parent packet header stop full r received seq
      sourced idle pending) fun res => ∀ out made, res.1 = .Ok out → out.reply = some made → ¬Tells made.kind := by
    unfold scalar.swift.receive_data
    unwind
    all_goals intro out made eq has
    all_goals first
      | (simp at eq; done)
      | (cases eq; simp at has; done)
      | (cases eq; cases has
         have made' := ‹scalar.swift.feedback_packet _ _ _ _ _ = ok _›
         unfold scalar.swift.feedback_packet at made'
         split at made' <;> (cases Completion.same made'; exact fun x => x))
  exact all _ run _ _ rfl reply

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

/-- A timer that is not one of BBR. -/
theorem untimed (tick : a.kind = .PacingTimer) (off : ¬TimedBy run.image run.values.loaded .TcpPacingTimer a) : Else run p id slot a input :=
  .pacing tick c.position.pin fun is => off is.1

/-- The packet of such a timer is not that of the departure events. -/
theorem foreignToken (off : ¬TimedBy run.image run.values.loaded .TcpPacingTimer a) : a.payload ≠ p.token := fun is => off (c.position.pin.departs is).1

omit c in
theorem calm_drain {node : event.NodeId} {token : event.PayloadId} {due : Option U64} (off : token ≠ p.token) : ∀ op ∈ drainOps node token due, Calm p op := by
  intro op mem
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  exact fun _ => off

omit c in
theorem calm_ack {o : Option Ack} {token : event.PayloadId} {due : Option U64} (off : token ≠ p.token) : ∀ op ∈ ackOps a o token due, Calm p op :=
  fun op mem => (List.mem_append.mp mem).elim (calm_wakes op) (calm_drain off op)

/-- **The timer of a computation or of a message** updates a constant sender, and stages can start. -/
theorem paces (other : Else run p id slot a input) (tick : a.kind = .PacingTimer) (does : Paces run.image run.values.timed .host input a plan)
    (loc : Rests p ⟨id, .host, slot⟩ plan.rest) (ops : ∀ op ∈ plan.ops, Arises u op) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  have ticks : ∀ {message flow born mark}, (message = true → Gated input.privateState.rest flow) →
      StageTicks message flow input.privateState.rest (portIn input) a born mark →
      Rests p ⟨id, .host, slot⟩ (tickPlan input a none born mark).rest →
      (∀ op ∈ (tickPlan input a none born mark).ops, Arises u op) →
      MovedTo run p u b id slot a input (tickPlan input a none born mark).rest (tickPlan input a none born mark).waiting
        (tickPlan input a none born mark).ops := by
    intro message flow born mark gate does loc ops
    obtain ⟨i, j, g, g', op, board, ms, has, at', own, ⟨_, kind⟩, _, E, feeds, rfl, rfl⟩ :=
      timer_feeds c.now c.position.one c.joined c.staffed c.stands gate does
    have off := c.transport at' fun _ is => by cases kind.symm.trans is
    let k := input.privateState.rest
    let first : Plan HostArm.Kept := { quietly input { k with state := { k.state with generators := k.state.generators.set j g' } } with ops := op.toList }
    have calm : ∀ o ∈ op.toList, Calm p o := by
      intro o mem
      cases E with
      | compute => simp at mem
      | message => obtain rfl := Option.some.inj (Option.mem_toList.mp mem); exact .other (by simp)
    have gens : (k.state.generators.set j g').val = k.state.generators.val.set j.val g' := alloc.vec.Vec.set_val_eq ..
    have same : tablesOf (boardAfter input first i) = { tables input with senders := k.state.generators.val.set j.val g' } := by
      rw [← gens]; rfl
    rw [← same] at feeds
    have moved := c.started (first := first) ⟨loc.toLocated, loc.pairs, loc.departs⟩ (fun op mem => ops op (List.mem_append_right _ mem)) feeds le_rfl fun _ =>
      c.beside (ids := []) (ds := []) other (fun home => by exact gens ▸ .set (c.elsewhere at' off home)) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (by simp)
        fun _ => calm
    have done := moved.progress
    rw [show board.port.queue.2 = _ from congrArg Prod.snd (Feeds.line feeds)] at done
    exact ⟨done, moved.receiver, moved.mode⟩
  obtain ⟨_, _, _, does, rfl⟩ := does
  cases does with
  | compute _ _ _ does => exact ticks (by simp) does loc ops
  | message carries known notice does =>
    exact ticks (fun _ => c.now.gated c.position.one (c.heeds.noticed tick carries _ known notice)) does loc ops

/-! ## Falcon -/

theorem falcon_ack (other : Else run p id slot a input) (off : ¬TimedBy run.image run.values.loaded .TcpPacingTimer a) (does : falconAck run.image .host input a plan) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, post, rfl, rfl⟩, rfl⟩ := does
  exact c.beside other (fun _ => .refl) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (fun d mem => issued post d mem _)
    fun _ => calm_ack (c.foreignToken off)

theorem falcon_alarm (other : Else run p id slot a input) (call : FalconRings run.image arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u b id slot a mark input res := by
  have silent : NoTraffic run res := by
    intro e mem remote
    rcases (call.children e mem).1 with ⟨k | k, _⟩ | ⟨k, _⟩ <;> cases k.symm.trans remote
  have sent := call.children
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, step, _, _, _, _, rfl⟩ := call
  obtain ⟨flow, _, _, _, _, o, named, index, first, at', own, kind, _, placed⟩ := step
  have off := c.transport at' fun _ is => by cases kind.symm.trans is
  refine c.finish (asks := []) silent (fun e mem is => .inr fun same => off (UScalar.eq_of_val_eq ((congrArg UScalar.val own).trans (named.trans ?_)))) (fun _ => other) ?_
  · have payload : e.payload = a.payload.val := by
      rcases (sent e mem).1 with ⟨_, eq⟩ | ⟨k, _⟩
      · exact eq
      · cases k.symm.trans is
    unfold tokenFlow
    rw [← payload, same, c.position.pin.named]
  cases o with
  | none => obtain ⟨rfl, _⟩ := placed; exact c.quiet other
  | some new =>
    obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _, spares, _⟩ := placed
    exact c.beside (ids := []) (ds := []) other (fun home => .put (c.elsewhere at' off home)) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (by simp) (by simp)

variable (loc : Rests p ⟨id, .host, slot⟩ plan.rest) (ops : ∀ op ∈ plan.ops, Arises u op)
include loc ops

theorem falcon_replies (other : Else run p id slot a input) (does : falconRepliesOf run .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  rcases does with data | reply
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, first, _, _, ⟨_, put, _⟩, takes, _, _, post, index, made, arrived, rfl, _⟩ := data
    have off := c.position.alone.ack c.now (t := (_, _)) (by obtain ⟨l, t, was, _⟩ := put.place; exact was ▸ List.mem_append_right l (List.mem_cons_self ..))
    have off := off ∘ (arrival_token _ takes).symm.trans
    rw [c.now.occurs.image] at arrived
    refine c.fed loc ops (arrived.feeds (hosted_after c.now c.position.one c.joined index
      (by rw [made]; rfl) (by rw [made]; rfl)) (by rw [made]; exact c.stands.senders) rfl) (by rw [made]; exact issued_grows post) fun _ _ => ?_
    subst made
    refine c.beside other (fun _ => .refl) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (fun d mem => ?_) fun _ => calm_ack off
    exact issued post _ (by simpa [ackPacket, ackWake, Function.comp_def] using mem) _
  · obtain ⟨packet, place, i, g, out, ends, after, token, board, ms, first, _, index, finds, at', heard,
        ⟨_, _, port, _, _, seat, rfl⟩, _, made, starts, rfl, _⟩ := reply
    rw [c.now.occurs.image] at heard starts
    obtain ⟨flow, ⟨_, kind⟩, sel, link⟩ := falcon_heard_fields c.heeds.time heard
    have asked : out.token ≠ p.token := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, is, _, _, _, _, _, _, rfl⟩ := heard
      exact c.pairToken at' (by unfold fixedOf; rw [is]; rfl)
    have mid : Located p ⟨id, .host, slot⟩ first.rest.state.generators.val → MovedTo run p u b id slot a input first.rest first.waiting first.ops := by
      subst made
      intro prev
      have there : (input.privateState.rest.state.generators.set place out.generator).val[place.val]? = some out.generator := by
        rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1
      have off : g.flow ≠ p.flow := by
        intro own
        obtain ⟨_, _, _, is⟩ := prev.unique there (flow.trans own)
        cases kind.symm.trans is
      exact c.beside (ids := []) (ds := []) other (fun home => .put (c.elsewhere at' off home)) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (by simp)
        fun _ => calm_reaction asked
    have stands := c.stands.senders.others (.set at' (.falcon kind))
    rcases follows_feeds c.now c.position.one c.joined index finds at' flow (fun _ is => by cases is.symm.trans kind)
        (by rw [made]) (by rw [made]) c.stands.within stands starts with ⟨_, rfl, rfl⟩ | ⟨_, feeds⟩
    · rw [withStarts_quiet (by rw [made]; exact index) (by rw [made])] at loc ⊢
      exact mid loc.toLocated
    · exact c.fed loc ops feeds (by rw [made]) fun prev _ => mid prev

/-! ## Arrivals -/

omit loc ops in
/-- The sender of the flow has a scoreboard. -/
theorem boarded (home : (⟨id, .host, slot⟩ : NodeDescriptor) = p.source) : sacked input.privateState.rest.state.tcp_receivers p.flow true = true := by
  obtain ⟨_, _, _, _, _, _, _, board, _⟩ := c.old.sender home
  obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp board
  have mem := List.mem_of_find?_eq_some found
  have same : e.1 = p.flow := by simpa using List.find?_some found
  cases rows : scores input.privateState.rest.state.tcp_receivers with
  | none => rw [rows] at mem; cases mem
  | some t => rw [rows] at mem; exact sacked_sender.mpr ⟨t, e.2, rows, by rw [← same]; exact mem⟩

omit loc ops in
/-- An arrival that is no acknowledgment for a sender with a scoreboard is no ACK of this flow. -/
theorem unheard {hpcc : Bool} {i : HostArm.Kind} (remote : a.kind = .RemoteArrival)
    (does : i.replies hpcc run.values.content run.values.carried .host input a plan timer) (off : i ≠ .sackAck) : Else run p id slot a input := by
  obtain ⟨d, came, takes⟩ := Kind.brings does
  refine .remote remote came fun home own => ?_
  have listed := c.boarded home
  rw [← own] at listed
  unfold heardAck
  cases kind : d.kind <;> first | rfl | skip
  all_goals
    exfalso
    cases i <;> simp only [Kind.takes, kind, listed, PlainKind, Tallied, Says, HpccSays] at takes <;> first
      | exact off rfl
      | exact takes
      | (obtain ⟨_, is⟩ := takes; cases is; done)
      | (obtain ⟨⟨_, is⟩, _⟩ := takes; cases is; done)
      | (obtain ⟨⟨said, is⟩, _⟩ := takes; cases said <;> cases is; done)
      | (obtain ⟨_, nack, is⟩ := takes; cases nack <;> cases is; done)
      | (obtain ⟨_, _, nack, is⟩ := takes; cases nack <;> cases is; done)
      | (obtain ⟨_, _, is⟩ := takes; cases is; done)
      | cases takes

theorem replies {hpcc : Bool} (remote : a.kind = .RemoteArrival)
    (does : hostReplies hpcc run.values.content run.values.carried .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨kind, does⟩ := does
  by_cases acks : kind = .sackAck
  · subst acks; exact c.sackAck loc ops remote does
  have other := c.unheard remote does acks
  cases kind with
  | plain =>
    obtain ⟨_, _, _, _, _, rfl, _⟩ := does
    have done := c.quiet other
    exact ⟨done.progress, done.receiver, done.mode⟩
  | tcpData => exact c.tcpData loc ops remote does
  | tcpAck => exact c.ack loc ops other does
  | sackAck => exact absurd rfl acks
  | header => exact c.header other does
  | roceData => exact c.roceData loc ops other does
  | plainFeedback => exact c.feedback other does
  | roceFeedback =>
    exact c.answers other loc ops (pair_plans c.now c.position.one c.joined (c.heeds.told remote) c.stands (c.heeds.quiet remote) .inl does)
  | selectiveData => exact c.selectiveData loc ops other does
  | selectiveFeedback =>
    exact c.answers other loc ops (pair_plans c.now c.position.one c.joined (c.heeds.told remote) c.stands (c.heeds.quiet remote) (.inr ∘ .inl) does)
  | hpccData => exact c.hpccData loc ops other does.2
  | hpccFeedback =>
    exact c.answers other loc ops
      (pair_plans c.now c.position.one c.joined (c.heeds.told remote) c.stands (c.heeds.quiet remote) (.inr ∘ .inr ∘ .inl) does.2)
  | pause | credit =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _, rfl, _⟩ := does
    exact c.beside (ids := []) (ds := []) other (fun _ => .refl) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (by simp) fun _ op mem => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      exact .other nofun
  | notice => exact c.notice loc ops other does

theorem withSwift (remote : a.kind = .RemoteArrival) (does : arrivalsOf run .host input a plan timer) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨packet, came, does⟩ := does
  have data : Else run p id slot a input → swiftDataReplies run.values.content .host input a plan timer → MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
    rintro other ⟨_, _, _, _, _, _, _, _, out, _, _, _, _, _, _, has, _, there, _, _, step, rfl, _⟩
    have off := c.position.alone.drain c.now (by unfold receiversOf; rw [has]; exact List.mem_of_getElem? there)
    refine c.beside other (fun _ => .refl) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (fun d mem => ?_)
      fun _ op mem => (List.mem_append.mp mem).elim (calm_wakes op) (calm_drain (fun is => off ((swift_received step).2.1.symm.trans is)) op)
    obtain ⟨⟨_, _⟩, made, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
    obtain ⟨_, reply, same'⟩ := Option.map_eq_some_iff.mp made
    cases same'
    exact .other (swift_only step reply)
  have pairs : Else run p id slot a input → pairReplies run.values.content run.values.carried swiftHears .host input a plan timer →
      MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := fun other d =>
    c.answers other loc ops (pair_plans c.now c.position.one c.joined (c.heeds.told remote) c.stands (c.heeds.quiet remote) (.inr ∘ .inr ∘ .inr) d)
  have rest : hostReplies false run.values.content run.values.carried .host input a plan timer →
      MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := fun d => c.replies loc ops remote d
  cases kind : packet.kind <;> rw [kind] at does <;> first
    | exact rest does
    | (have other : Else run p id slot a input := .remote remote came fun _ _ => by unfold heardAck; rw [kind]
       first | exact data other does | exact pairs other does | exact c.falcon_replies loc ops other does)

end AtCall

/-! ## All calls -/

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res) (branch : handler arm = (NodeKind.host, EventProof.kind a.kind))
include c

/-- An event at another host. -/
theorem away (off : (⟨id, .host, slot⟩ : NodeDescriptor) ≠ p.source) : Else run p id slot a input where
  departs _ := c.position.other c.step off
  means home := absurd home off

include branch

theorem common {t : DispatchProof.Tables run.d run.image} (machine : Machine run) (mapped : Mapped run t)
    (options : run.TRIM = true) (covers : AllFound input.privateState.rest)
    (call : bodies run arm arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u b id slot a mark input res := by
  have is : ∀ {k : event.EventKind}, handler arm = (NodeKind.host, EventProof.kind k) → a.kind = k := fun known =>
    kind_injective ((congrArg Prod.snd branch).symm.trans (congrArg Prod.snd known))
  cases arm with
  | HostTxReady =>
    exact c.wakes options unwritten spares_plain (.idle (.inl (is rfl))) (by rw [writing_none]; exact call)
  | HostTxComplete => exact c.completes (.idle (.inr (is rfl))) call
  | HostPacketArrival =>
    obtain ⟨pr, q, busy, marks, _, _, plan, call⟩ := call
    have arrives : a.kind = .PacketArrival := is rfl
    exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) c.away
      fun _ => c.injects machine mapped covers arrives call.does
  | HostRetransmissionTimeout =>
    have alarm : a.kind = .RetransmissionTimeout := is rfl
    rcases call with ⟨pair, call⟩ | ⟨_, pr, q, busy, marks, _, _, plan, call⟩
    · exact c.alarms (.alarm alarm fun _ => .inl pair.1) (.inr call)
    · exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) c.away
        fun _ ops => c.tcpTimeout ops alarm call.does
  | HostRemoteArrival =>
    obtain ⟨⟨pr, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (answered_follows call)
      c.away fun loc ops => c.replies loc ops call.remote call.does
  | HostPacingTimer =>
    rcases call with ⟨timed, call⟩ | ⟨off, call⟩
    · obtain ⟨_, _, _, named, does, follows⟩ := bbr_departs call
      obtain ⟨_, _, ⟨_, _, _, _, _, _, _, call⟩, rfl, _⟩ := call
      exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) follows c.away fun _ ops => c.departs ops (is rfl) timed named does
    have other := c.untimed (is rfl) off
    rcases call with ⟨_, call⟩ | ⟨_, pr, q, busy, marks, _, _, plan, call⟩
    · exact c.alarms other (.inl call)
    · exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) (fun _ => other)
        (c.paces other (is rfl) call.does)
  | _ => cases congrArg Prod.fst branch

theorem swift {t : DispatchProof.Tables run.d run.image} (machine : Machine run) (mapped : Mapped run t)
    (options : run.TRIM = true) (covers : AllFound input.privateState.rest)
    (call : swiftBodies run arm arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u b id slot a mark input res := by
  have is : ∀ {k : event.EventKind}, handler arm = (NodeKind.host, EventProof.kind k) → a.kind = k := fun known =>
    kind_injective ((congrArg Prod.snd branch).symm.trans (congrArg Prod.snd known))
  cases arm with
  | HostTxReady => exact c.wakes options stamped_writes spares_stamped (.idle (.inl (is rfl))) call
  | HostRetransmissionTimeout =>
    have alarm : a.kind = .RetransmissionTimeout := is rfl
    rcases call with ⟨falcon, call⟩ | ⟨_, call⟩
    · exact c.falcon_alarm (.alarm alarm fun _ => .inl falcon.1) call
    rcases call with ⟨pair, call⟩ | ⟨_, pr, q, busy, marks, _, _, plan, call⟩
    · exact c.alarms (.alarm alarm fun _ => .inl pair.1) (.inr call)
    · exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) c.away
        fun _ ops => c.tcpTimeout ops alarm call.does
  | HostRemoteArrival =>
    obtain ⟨⟨pr, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (answered_follows call)
      c.away fun loc ops => c.withSwift loc ops call.remote call.does
  | HostPacingTimer =>
    rcases call with ⟨timed, call⟩ | ⟨off, call⟩
    · obtain ⟨_, _, _, named, does, follows⟩ := bbr_departs call
      obtain ⟨_, _, ⟨_, _, _, _, _, _, _, call⟩, rfl, _⟩ := call
      exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) follows c.away fun _ ops => c.departs ops (is rfl) timed named does
    have other := c.untimed (is rfl) off
    rcases call with ⟨_, call⟩ | ⟨_, call⟩
    · rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
      · exact c.falcon_alarm other call
      · exact c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) (fun _ => other)
          fun _ _ => c.falcon_ack other off call.does
    rcases call with ⟨_, call⟩ | ⟨_, pr, q, busy, marks, _, _, plan, call⟩
    · exact c.alarms other (.inl call)
    · refine c.follows (.joins call.joins (by rw [call.result, call.wires]; rfl)) (queued_follows call) (fun _ => other) fun loc ops => ?_
      obtain ⟨own, born, mark, does, rfl⟩ := call.does
      cases does with
      | sender does => exact c.paces other (is rfl) ⟨own, born, mark, does, rfl⟩ loc ops
      | drain _ _ does =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
        exact c.beside (ids := []) (ds := []) other (fun _ => .refl) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (by simp)
          fun _ => calm_drain (c.foreignToken off)
  | HostTxComplete => exact c.common (arm := .HostTxComplete) branch machine mapped options covers call
  | HostPacketArrival => exact c.common (arm := .HostPacketArrival) branch machine mapped options covers call
  | _ => cases congrArg Prod.fst branch

end AtCall

end DispatchProof.OnSpec.Bbr
