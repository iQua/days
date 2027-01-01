import Proof.Dispatch.OnSpec.BbrOrdinary
import Proof.Dispatch.OnSpec.NsccTurn
import Proof.Dispatch.OnSpec.FalconService

/-! # The transmitter of a host and the timers of queue pairs, seen from a flow with BBR -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Nscc (hostFrame)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {b : Book}
  {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g : image.FlowGeneratorState}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {arm : model.TransitionHandler}

/-- A write of a header that no packet of TCP has. -/
def Spares (write : U64 → image.PacketDescriptor → image.PacketDescriptor) : Prop :=
  ∀ {p : Flow} {awake : Prop} {d : image.PacketDescriptor} {row : Option image.SackReply} (t : U64), Travels p awake d row → Travels p awake (write t d) row

theorem spares_plain : Spares fun _ d => d := fun _ good => good

theorem spares_stamped : Spares HostArm.stamped := by
  intro p awake d row t good own tells
  change Tells (departedAt t d.kind) at tells
  have plain : departedAt t d.kind = d.kind := by
    cases eq : d.kind <;> rw [eq] at tells <;> first | rfl | (simp only [departedAt] at tells; split at tells <;> exact tells.elim)
  change awake ∧ Says p _ row (departedAt t d.kind)
  rw [plain] at tells ⊢
  exact good own tells

theorem spares_nscc {on : Bool} : Spares (nsccWrite on) := by
  intro p awake d row t good own tells
  change Tells (nsccKind on t d.kind) at tells
  have plain : nsccKind on t d.kind = d.kind := by
    cases eq : d.kind <;> rw [eq] at tells <;> first | rfl | (simp only [nsccKind] at tells; split at tells <;> first | exact tells.elim | (split at tells <;> exact tells.elim))
  change awake ∧ Says p _ row (nsccKind on t d.kind)
  rw [plain] at tells ⊢
  exact good own tells

/-- A queue pair is no sender of the flow. -/
theorem _root_.DispatchProof.OnSpec.Left.apart {sel : Option roce_selective.HostSelectiveRoceState} {node : NodeDescriptor} {gens gens' : List image.FlowGeneratorState}
    {i : Nat} {new : Renewal} (left : Left g.flow sel new) (at' : gens[i]? = some g) (wrote : gens' = gens.set i new.generator) (loc : Located p node gens') :
    g.flow ≠ p.flow := by
  intro own
  obtain ⟨_, _, t, kind⟩ := loc.unique (by rw [wrote, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]) (left.own.trans own)
  rcases left.stands.pair with ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩ <;> cases kind.symm.trans is

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

/-- **An end of a transmission.** -/
theorem completes (other : Else run p id slot a input)
    (call : Completes run.image (ports finishing) arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u b id slot a mark input res := by
  obtain ⟨pr, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, eq⟩ := (Completes.one (completes_host call)).mp call
  have all : ∀ e ∈ res.children, e.kind = .txReady := by
    intro e mem
    rw [eq] at mem
    change e ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; rfl
    · cases mem
  exact c.finish (fun e mem remote => by cases (all e mem).symm.trans remote) (fun e mem is => by cases (all e mem).symm.trans is) (fun _ => other)
    (by rw [eq]; exact c.quiet other)

/-- **A step of a queue pair.** -/
theorem pairs (other : Else run p id slot a input) {k : HostArm.Kept} {i : Nat} {new : Renewal} (loc : Located p ⟨id, .host, slot⟩ k.state.generators.val)
    (at' : input.privateState.rest.state.generators.val[i]? = some g) (left : Left g.flow input.privateState.rest.state.roce_selective new)
    (gens : k.state.generators.val = input.privateState.rest.state.generators.val.set i new.generator)
    (stages : k.state.stages = input.privateState.rest.state.stages) (tables : k.state.tcp_receivers = input.privateState.rest.state.tcp_receivers)
    (options : k.options = input.privateState.rest.options) {asks : List scalar.ChildEmission} (calm : ∀ op ∈ asks, Calm p op) :
    MovedTo run p u b id slot a input k input.privateState.waiting asks := by
  have off := left.apart at' gens loc
  refine c.beside (ids := []) (ds := []) other (fun home => ?_) (fun _ => ?_) stages (congrArg receiverSide tables) (fun _ _ _ => by rw [options]) rfl (by simp) fun _ => calm
  · rw [gens]; exact .set (c.elsewhere at' off home)
  · rw [tables]; exact .refl

/-- **A timer of a queue pair.** -/
theorem alarms (other : Else run p id slot a input)
    (call : Alarm.Alarms run.image (Renews (tokenFlow run.image) tickQp) arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res ∨
      Alarm.Alarms run.image (Renews (tokenFlow run.image) anyQp) arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u b id slot a mark input res := by
  have silent : NoTraffic run res := by
    intro e mem remote
    rcases call with call | call <;> rcases call.children e mem with ⟨k | k, _⟩ | ⟨k, _⟩ <;> cases k.symm.trans remote
  have away : ∀ {g : image.FlowGeneratorState}, g.flow.val = tokenFlow run.image a → g.flow ≠ p.flow →
      ∀ e ∈ res.children, e.kind = .pacingTimer → (∃ op ∈ ([] : List scalar.ChildEmission), op.kind = .PacingTimer ∧ e.payload = op.payload.val) ∨
        e.payload ≠ p.token.val := by
    intro g named off e mem is
    refine .inr fun same => off (UScalar.eq_of_val_eq (named.trans ?_))
    have payload : e.payload = a.payload.val := by
      rcases call with call | call <;> rcases (call.children e mem).1 with ⟨_, eq⟩ | ⟨k, _⟩ <;> first | exact eq | cases k.symm.trans is
    unfold tokenFlow
    rw [← payload, same, c.position.pin.named]
  have loc := c.rests.toLocated
  rcases call with tick | timeout
  · obtain ⟨i, g, cls, new, at', named, _, does, _, left, awake, _, _, _, rfl, fires⟩ := pair_tick c.now c.stands tick
    rw [fires.state] at loc
    have gens := alloc.vec.Vec.set_val_eq input.privateState.rest.state.generators i new.generator
    refine c.finish silent (away named (left.apart at' gens loc)) (fun _ => other) ?_
    rw [fires.state]
    exact c.pairs other loc at' left gens rfl rfl rfl (by simp)
  · rcases pair_timeout c.now c.stands timeout with
      ⟨i, g, new, at', named, _, does, left, awake, _, _, _, rfl, fires⟩ | ⟨_, _, at', named, pair, _, fires⟩
    · rw [fires.state] at loc
      have gens := alloc.vec.Vec.set_val_eq input.privateState.rest.state.generators i new.generator
      refine c.finish silent (away named (left.apart at' gens loc)) (fun _ => other) ?_
      rw [fires.state]
      exact c.pairs other loc at' left gens rfl rfl rfl (by simp)
    · refine c.finish silent (away named (c.transport at' fun _ is => ?_)) (fun _ => other) (by rw [fires.state]; exact c.quiet other)
      rcases pair with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> cases is.symm.trans k

omit c in
/-- The timers of the pair name its packet. -/
theorem _root_.DispatchProof.OnSpec.PairAnswers.pinned {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {o : Reaction} (does : PairAnswers net packet hops sel link g a o) :
    tokenIn (fixedOf g) = some o.token := by
  cases does <;> (rename_i token _ <;> skip) <;> simp_all [fixedOf, tokenIn]

/-- **Feedback for a queue pair.** -/
theorem answers (other : Else run p id slot a input) (loc : Rests p ⟨id, .host, slot⟩ plan.rest) (ops : ∀ op ∈ plan.ops, Arises u op)
    (does : PairPlans run.net run.values.content run.values.carried a input plan timer) : MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨packet, i, g, o, port, after, token, first, brings, at', own, does, left, _, rfl, _, rfl, _, how⟩ := does
  have calm := calm_reaction (a := a) (ready := token) (c.pairToken at' does.pinned)
  rcases how with ⟨_, rfl⟩ | ⟨_, i, board, ms, _, feeds, _, rfl⟩
  · exact c.pairs other loc.toLocated at' left (alloc.vec.Vec.set_val_eq ..) rfl rfl rfl calm
  · exact c.fed loc ops feeds le_rfl fun prev _ => c.pairs other prev at' left (alloc.vec.Vec.set_val_eq ..) rfl rfl rfl calm

/-- **The card takes a queue pair.** Its packet goes to the link at once. -/
theorem turn {write} (other : Else run p id slot a input) (row : HostTurns run write a seq input res) (keeps : Spares write) :
    Handled run p u b id slot a mark input res := by
  obtain ⟨place, cls, link, g, count, token, o, port, hop, target, turn, left⟩ := row
  obtain rfl := Option.some.inj (turn.egress.symm.trans (via_link turn.path))
  obtain ⟨mid, due, dest, next, ends, _, children⟩ := turn.children
  have at' := turn.sender
  have plain : ∀ t, g.kind ≠ .Tcp t := by
    intro t is
    cases turn.frame with
    | goBackN kind | selective kind | nscc kind | hpcc kind | swift kind | falcon kind => cases is.symm.trans kind
  have off := c.transport at' plain
  have after : MovedTo run p u b id slot a input res.nextState.privateState.rest res.nextState.privateState.waiting
      (asks a.target token o.new.tick o.new.deadline) := by
    rw [turn.state.2]
    refine c.beside (ids := []) (ds := []) other (fun home => ?_) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (by simp)
      fun _ => calm_asks (c.pairToken at' (card_token turn.owned))
    simp only [Kept.sends, alloc.vec.Vec.set_val_eq]
    exact .set (c.elsewhere at' off home)
  obtain ⟨⟨κ, means, b', out, rule, away, calm, told⟩, receiver, _⟩ := after
  refine ⟨b', ⟨⟨κ, out, rule, fun home _ _ => ⟨a, mark, rfl, means home⟩, fun home _ on => (told on).2.2 home⟩, fun off => ⟨away off, other.departs mark, c.position.quiet c.step off⟩⟩,
    fun on => ⟨(told on).1, c.idle rule (fun e mem is => ?_) calm, receiver, (told on).2.1⟩,
    fun e mem remote d carried on => ?_⟩
  · rw [children] at mem
    rcases List.mem_append.mp mem with timers | sent
    · obtain ⟨op, inside, kind, same, _⟩ := emitted timers
      exact .inl ⟨op, inside, kind_injective (kind.symm.trans is), same⟩
    · simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at sent
      rcases sent with rfl | rfl <;> cases is
  have sent : e ∈ res.children := mem
  rw [children] at sent
  rcases List.mem_append.mp sent with timers | sent
  · exact absurd remote (Nscc.asked_not_remote timers)
  have payload : e.payload = o.packet.id.val := by
    simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at sent
    rcases sent with rfl | rfl <;> rfl
  obtain ⟨y, written⟩ := c.step.served (time := some a.key.time_ns.val) mem remote carried (by
    change res.nextState.committedService = _; rw [payload, turn.state.2]) (by
    change res.nextState.privateState.serving = _; rw [turn.state.2])
  refine relays.sent (y := y) (i := e.payload) ?_
  rw [← written]
  exact keeps _ (.foreign (by rw [turn.frame.flow]; exact off))

/-- **The card is idle, or a packet of the queue goes to the link.** -/
theorem serves {write} (options : run.TRIM = true) (keeps : Spares write) (other : Else run p id slot a input)
    (call : Serves run.image (writing write run.port) arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u b id slot a mark input res := by
  have single := serves_host call
  obtain ⟨priv, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one single).mp call
  change priv.layout = none at single
  simp only [idleFrame, Private.spend, single] at pick
  split at pick
  · obtain ⟨_, eq⟩ := pick
    exact c.finish (by rw [eq]; intro e mem; cases mem) (by rw [eq]; intro e mem; cases mem) (fun _ => other) (by rw [eq]; exact c.quiet other)
  rename_i i _
  obtain ⟨s, due, arr, next, leaves, _, _, eq⟩ := pick
  obtain ⟨stamp, packet, there, _⟩ := leaves.packet
  have named : packet.id.val = s.payload.val := Falcon.selected_id c.step there leaves.at'
  have busy : res.nextState.committedService = [s.payload.val] := by
    rw [eq]; simp only [serveFrame, Private.engage, single]
  refine ⟨b, ⟨⟨_, [], .still, fun home _ _ => ⟨a, mark, rfl, other.means home⟩, fun home _ _ => ⟨_, [], ?_, .nil, by rw [List.append_nil]⟩⟩, fun off => ⟨rfl, other.departs mark, c.position.quiet c.step off⟩⟩,
    fun on => ⟨fun home => ?_, c.idle (asks := []) (κ := .other) (out := []) .still (fun e mem is => ?_) (fun _ _ _ mem => by cases mem), ?_, ?_⟩,
    fun e child remote d carried on => ?_⟩
  · change (datas p res.nextState.privateState.waiting).Sublist _
    rw [eq]
    exact ((List.eraseIdx_sublist ..).filterMap _).filter _
  · rw [eq]
    exact (c.old.sender home).moves c.step (other.departs mark)
  · rw [eq] at mem
    change e ∈ (servicePair s due arr next).map Recorded.wire at mem
    simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> cases is
  · rw [eq]
    exact c.old.receiver
  · intro time d mem
    have off : d.id.val ≠ s.payload.val := Falcon.after_service c.step busy mem
    rw [eq] at mem ⊢
    change Travels _ _ _ (without priv.rest.options priv.waiting[i]?.join _)
    simp only [there, Option.join, Option.bind_some, id_eq, without, named, ite_eq_right off]
    exact c.old.queue time d (List.mem_of_mem_eraseIdx mem)
  have sent : e ∈ res.children := child
  rw [eq] at sent
  change e ∈ (servicePair s due arr next).map Recorded.wire at sent
  simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at sent
  rcases sent with rfl | rfl
  · cases remote
  have hand : SackTable.carries packet.kind = true →
      SackTable.Delivered (run.values.carried s.payload.val s.target.val) (priv.rest.replyAt packet.kind packet.id.val) := by
    rw [named]
    exact (leaves.handed (stamp, packet) (by rw [there]; rfl)).2 options
  have onLink : res.nextState.privateState.serving =
      [some (stamp, write a.key.time_ns (nsccWrite (selectiveOn run.net) a.key.time_ns packet))] := by
    rw [eq]
    change (writing write run.port).sends .host priv.waiting[i]?.toList a = _
    rw [there]; rfl
  obtain ⟨y, written⟩ := c.step.served child remote carried busy onLink
  have seen : Travels p b.awake packet (priv.rest.options packet.id.val) := c.old.queue stamp packet (List.mem_of_getElem? there)
  have move : Travels p b.awake packet (run.values.carried s.payload.val s.target.val).sack := by
    intro own tells
    refine relays.handed seen (fun carries => ?_) own tells
    have handed := hand carries
    have plain : SackTable.bitmap packet.kind = false := by
      cases is : packet.kind <;> rw [is] at tells <;> first | rfl | exact tells.elim
    unfold HostArm.Kept.replyAt at handed
    rwa [plain] at handed
  refine relays.sent (y := y) (i := s.payload.val) ?_
  have good := keeps a.key.time_ns (spares_nscc (on := selectiveOn run.net) a.key.time_ns move)
  rw [written] at good
  exact good

/-- **A wake-up of the transmitter.** -/
theorem wakes {write} (options : run.TRIM = true) (writes : HeaderWrites write) (keeps : Spares write) (other : Else run p id slot a input)
    (call : Wakes run.image write (pathsOf run.values.chosen) (writing write run.port) arm
      (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) : Handled run p u b id slot a mark input res := by
  rcases call with ⟨_, call⟩ | ⟨_, call⟩
  · exact c.turn other (turns_of writes c.now (fun there => c.stands.senders.waits there) call) keeps
  · exact c.serves options keeps other call

end AtCall

end DispatchProof.OnSpec.Bbr
