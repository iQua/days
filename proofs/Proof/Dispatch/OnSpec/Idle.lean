import Proof.Dispatch.HpccData
import Proof.Dispatch.OnSpec.HostSteps
import Proof.Dispatch.OnSpec.StageWitness
import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.Production
import Proof.Dispatch.ReceiverLaws
import Proof.Dispatch.SelectiveLaws
import Proof.Dispatch.SwiftData
import Proof.Dispatch.SwiftBodies
import Proof.Dispatch.TcpArrival

/-! # A port that is idle has nobody to serve

A sender that waits at the card does nothing by itself. It sends when the port gets a token, the event `TxReady` of its host. So a host
that has something to send, but whose port is idle and has no token, would never send again, and no row of a single step would show it.

`idle_port` excludes this for every state of a run: if no packet is in service at a host, then the card of the host takes nobody, or a
token of this host waits in the queue of events. The events that can make the card take somebody are the end of a transmission, a tick or a
timeout of a queue pair, feedback for a pair, a frame that releases a class, returned credits, and a packet that joins the queue. Each of
them gives a token in the same step. `Attends` is what one plan must do for this, and the rest of the file shows it for each arm.
`accepted_idle` and `accepted_swift_idle` say it for a run from an image that the validator accepted. Their premise `Unhindered` says the same
of the image. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open CardSpec (Choice Class)

section
variable {net : image.SimulationImage} {sel sel' sel'' : Option roce_selective.HostSelectiveRoceState}
  {gens gens' gens'' : List image.FlowGeneratorState} {g g' : image.FlowGeneratorState}

/-! ## The senders in the eyes of the card -/

/-- Queue pairs and the separate Falcon handle can wait at the card. -/
def CardPair (g : image.FlowGeneratorState) : Prop :=
  QueuePair g ∨ ∃ h, g.kind = .Falcon h

/-- Only a queue pair waits at the card. -/
theorem waits_pair (waits : scalar.card.waits g = ok true) : CardPair g := by
  unfold scalar.card.waits at waits
  unfold CardPair QueuePair
  cases kind : g.kind <;> rw [kind] at waits <;> simp at waits ⊢

/-- **No sender has come to the card, and none that waits there has another next packet.** -/
def NoneNew (sel sel' : Option roce_selective.HostSelectiveRoceState) (gens gens' : List image.FlowGeneratorState) : Prop :=
  gens'.length = gens.length ∧ ∀ (p : Nat) g', gens'[p]? = some g' → scalar.card.waits g' = ok true →
    ∃ g, gens[p]? = some g ∧ scalar.card.waits g = ok true ∧ ∀ credit, needs credit g' sel' = needs credit g sel

namespace NoneNew

theorem refl : NoneNew sel sel gens gens := ⟨rfl, fun _ g at' waits => ⟨g, at', waits, fun _ => rfl⟩⟩

theorem trans (one : NoneNew sel sel' gens gens') (two : NoneNew sel' sel'' gens' gens'') : NoneNew sel sel'' gens gens'' := by
  refine ⟨two.1.trans one.1, fun p g at' waits => ?_⟩
  obtain ⟨g1, at1, waits1, same1⟩ := two.2 p g at' waits
  obtain ⟨g2, at2, waits2, same2⟩ := one.2 p g1 at1 waits1
  exact ⟨g2, at2, waits2, fun credit => (same1 credit).trans (same2 credit)⟩

/-- A step of one sender that does not wait after it, or that stands as before. -/
theorem set {p : Nat} (at' : gens[p]? = some g)
    (still : scalar.card.waits g' = ok true → scalar.card.waits g = ok true ∧ ∀ credit, needs credit g' sel = needs credit g sel) :
    NoneNew sel sel gens (gens.set p g') := by
  refine ⟨List.length_set, fun q h there waits => ?_⟩
  rcases at_place at' there with ⟨rfl, rfl⟩ | ⟨_, there⟩
  · obtain ⟨was, same'⟩ := still waits
    exact ⟨g, at', was, same'⟩
  · exact ⟨h, there, waits, fun _ => rfl⟩

/-- A step of a sender that is no queue pair. -/
theorem other {p : Nat} (at' : gens[p]? = some g) (none' : ¬CardPair g') : NoneNew sel sel gens (gens.set p g') :=
  set at' fun waits => absurd (waits_pair waits) none'

/-- Credit counts depend on the sender's recovery row, independently of its controller. -/
theorem rows (same : ∀ f, recordFor sel' f = recordFor sel f) : NoneNew sel sel' gens gens := by
  refine ⟨rfl, fun _ g at' waits => ⟨g, at', waits, fun credit => ?_⟩⟩
  obtain ⟨_, one⟩ := record_search_ends sel g.flow
  obtain ⟨_, two⟩ := record_search_ends sel' g.flow
  cases (recordFor_of two).symm.trans ((same _).trans (recordFor_of one))
  unfold needs scalar.credit.next_units scalar.credit.roce_units
  rw [one, two]

theorem received {state state' : roce_selective.HostSelectiveRoceState} {flow rs counted}
    (changed : SelectiveProof.ReceiverPut state flow rs counted state') : NoneNew (some state) (some state') gens gens :=
  rows fun _ => recordFor_rows (by unfold roce_selective.HostSelectiveRoceState.senders; rw [changed.rows])

end NoneNew

/-- **The card takes the same one, or nobody**, if its link and the queue stay and the senders are `NoneNew`. -/
theorem takes_same {s s' : image.HostState} {seen : List Seen} (link : s'.pfc = s.pfc)
    (alike : NoneNew s.roce_selective s'.roce_selective s.generators.val s'.generators.val)
    (seats : Attended net s'.generators.val (waitingOf s'.pfc)) : takes net s' seen = takes net s seen := by
  have same' : ∀ c, (cardOf s.pfc).choose s.generators.val.length (pausedOf s.pfc) (frontOf seen (firstOf net s.pfc seen)) = some c →
      covers s' seen (firstOf net s.pfc seen) c = covers s seen (firstOf net s.pfc seen) c := by
    intro c chosen
    unfold covers
    rw [link]
    cases c with
    | queue => rfl
    | sender p =>
      have round : frontOf seen (firstOf net s.pfc seen) ≠ some .control := fun is => by
        rw [is, CardSpec.Card.control_first] at chosen; cases chosen
      have mem := (CardSpec.Card.first_eq_some.mp (CardSpec.Card.choose_eq_some round chosen)).1
      rcases CardSpec.Card.mem_ready.mp mem with ⟨k, _, inside⟩ | ⟨_, last⟩
      · cases port : s.pfc with
        | none => simp [cardOf, port] at inside
        | some l =>
          rw [link, port] at seats
          rw [port] at inside
          obtain ⟨g', there, waits, _⟩ := (seats.2 k _).mp (by simpa [cardOf, card] using inside)
          obtain ⟨g, at', _, same'⟩ := alike.2 _ g' there waits
          change s'.generators.val[p]? = _ at there
          change s.generators.val[p]? = _ at at'
          simp only [there, at', Option.any_some, same']
      · have gone : ∀ {l : List image.FlowGeneratorState}, l.length = s.generators.val.length → l[p]? = none := fun eq =>
          List.getElem?_eq_none (eq.trans_le (le_of_eq last.symm))
        simp only [gone alike.1, gone rfl, Option.any_none]
  unfold takes
  rw [link, alike.1]
  refine Option.ext fun c => ?_
  rw [CardSpec.Card.sends_eq_some, CardSpec.Card.sends_eq_some]
  exact and_congr_right fun chosen => by rw [same' c chosen]

/-- A packet of the queue that may leave has a place there. -/
theorem first_inside {port : Option image.HostPfcState} {seen : List Seen} {i : Nat} (first : firstOf net port seen = some i) : i < seen.length := by
  unfold firstOf at first
  split at first
  · split at first
    · cases first
    · rename_i some'
      obtain rfl := Option.some.inj first
      exact List.length_pos_iff.mpr fun eq => some' (by rw [eq]; rfl)
  · exact (List.findIdx?_eq_some_iff_findIdx_eq.mp first).1

/-- **The card gives no token only if it takes nobody**, while the port is idle and has none. The senders may take further steps after the
    question, as long as they stay `NoneNew`. -/
theorem no_token {input : RoleState Rows .host} {rest : HostArm.Kept} {s' : image.HostState} (idle : input.committedService = [])
    (asleep : input.privateState.wake = false) (even : input.privateState.waiting.length = input.serviceQueue.length)
    (none' : tokenAt input rest = none) (link : s'.pfc = rest.state.pfc)
    (alike : NoneNew rest.state.roce_selective s'.roce_selective rest.state.generators.val s'.generators.val)
    (seats : Attended rest.net s'.generators.val (waitingOf s'.pfc)) : takes rest.net s' input.privateState.waiting = none := by
  have same' := takes_same (seen := input.privateState.waiting) link alike seats
  by_contra some'
  obtain ⟨c, taken⟩ := Option.ne_none_iff_exists'.mp some'
  have before := same'.symm.trans taken
  unfold tokenAt HostArm.tokenOf at none'
  simp only [idle, asleep, List.head?_nil, Option.isNone_none, Bool.not_false, Bool.and_self, ite_true, before, Option.bind_some] at none'
  cases c with
  | queue =>
    have chosen := (CardSpec.Card.sends_eq_some.mp before).1
    have front : frontOf input.privateState.waiting (firstOf rest.net rest.state.pfc input.privateState.waiting) ≠ none := by
      intro is
      rw [is] at chosen
      have last := (CardSpec.Card.first_eq_some.mp (CardSpec.Card.choose_eq_some (by simp) chosen)).1
      rcases CardSpec.Card.mem_ready.mp last with ⟨k, _, inside⟩ | ⟨plain, _⟩
      · cases port : rest.state.pfc with
        | none => simp [cardOf, port] at inside
        | some l =>
          rw [link, port] at seats
          rw [port] at inside
          obtain ⟨g', there, _⟩ := (seats.2 k _).mp (by simpa [cardOf, card] using inside)
          have := (List.getElem?_eq_some_iff.mp there).1
          rw [alike.1] at this
          exact absurd this (lt_irrefl _)
      · cases plain
    cases first : firstOf rest.net rest.state.pfc input.privateState.waiting with
    | none => exact front (by rw [first]; rfl)
    | some i =>
      rw [first, Option.bind_some, List.getElem?_eq_getElem (even ▸ first_inside first)] at none'
      cases none'
  | sender p =>
    have chosen := (CardSpec.Card.sends_eq_some.mp (show takes rest.net s' input.privateState.waiting = _ from taken)).1
    have inside : ∃ g', s'.generators.val[p]? = some g' ∧ scalar.card.waits g' = ok true := by
      have ahead := no_control taken
      have mem := (CardSpec.Card.first_eq_some.mp (CardSpec.Card.choose_eq_some ahead chosen)).1
      rcases CardSpec.Card.mem_ready.mp mem with ⟨k, _, inside⟩ | ⟨_, last⟩
      · cases port : s'.pfc with
        | none => simp [cardOf, port] at inside
        | some l =>
          rw [port] at seats inside
          obtain ⟨g', there, waits, _⟩ := (seats.2 k _).mp (by simpa [cardOf, card] using inside)
          exact ⟨g', there, waits⟩
      · -- The place after all senders is the one of the queue.
        exfalso
        change p = _ at last
        have round := ahead
        unfold CardSpec.Card.choose at chosen
        rw [ite_eq_right round] at chosen
        obtain ⟨q, _, eq⟩ := Option.map_eq_some_iff.mp chosen
        split at eq
        · cases eq
        · rename_i other
          cases eq
          exact other last
    obtain ⟨g', there, waits⟩ := inside
    obtain ⟨g, at', was, _⟩ := alike.2 p g' there waits
    obtain ⟨t, timer⟩ := waits_timer was
    simp [at', timer] at none'

/-! ## What a plan must do -/

/-- **The plan loses no sender.** `quiet`: if the port is idle after the plan and has no token, then it had none before, and if the card took
    nobody before the plan, then it takes nobody after it. This also holds after further steps of the senders that leave them `NoneNew`, as
    the starts of the stages are. `rings`: if the port has a token after the plan, then it had one before, or the plan sends one. -/
structure Attends (a : Raw) (input : RoleState Rows .host) (plan : Plan HostArm.Kept) : Prop where
  quiet : input.committedService = [] → plan.wake = false → input.privateState.waiting.length = input.serviceQueue.length →
    input.privateState.wake = false ∧ plan.waiting.length = plan.join.queue.length ∧
      ∀ s' : image.HostState, s'.pfc = plan.rest.state.pfc →
        NoneNew plan.rest.state.roce_selective s'.roce_selective plan.rest.state.generators.val s'.generators.val →
        Attended plan.rest.net s'.generators.val (waitingOf s'.pfc) →
        takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting = none → takes plan.rest.net s' plan.waiting = none
  rings : plan.wake = true → input.privateState.wake = true ∨ ∃ o ∈ plan.ops, o.kind = .TxReady

variable {a : Raw} {input : RoleState Rows .host} {plan first : Plan HostArm.Kept}

/-- A plan that queues nothing, leaves the link alone, and leaves the senders `NoneNew`. -/
theorem Attends.calm (wake : plan.wake = false → input.privateState.wake = false) (rings : plan.wake = true → input.privateState.wake = true)
    (net' : plan.rest.net = input.privateState.rest.net)
    (link : plan.rest.state.pfc = input.privateState.rest.state.pfc) (queue : plan.join.queue = input.serviceQueue)
    (waiting : plan.waiting = input.privateState.waiting)
    (alike : NoneNew input.privateState.rest.state.roce_selective plan.rest.state.roce_selective input.privateState.rest.state.generators.val
      plan.rest.state.generators.val) : Attends a input plan :=
  ⟨fun _ off even => ⟨wake off, by rw [queue, waiting]; exact even, fun s' link' alike' seats before => by
    rw [net'] at seats ⊢
    rw [waiting, takes_same (s := input.privateState.rest.state) (link'.trans link) (alike.trans alike') seats]; exact before⟩,
    fun on => .inl (rings on)⟩

/-- A plan with which the port has a token unless a packet is in service. -/
theorem Attends.claims (claims : input.committedService = [] → input.privateState.waiting.length = input.serviceQueue.length → plan.wake = true)
    (rings : plan.wake = true → input.privateState.wake = true ∨ ∃ o ∈ plan.ops, o.kind = .TxReady) : Attends a input plan :=
  ⟨fun idle off even => absurd (claims idle even) (by simp [off]), rings⟩

/-! ## The starts of the stages -/

variable {node : event.NodeId} {now : U64} {b c : Board} {ms : List Begun}

/-- **What the starts of an event do to the port and to the senders.** -/
structure PortStarts (b : Board) (ms : List Begun) (c : Board) : Prop where
  busy : c.port.busy = b.port.busy
  even : b.port.queue.2.length = b.port.queue.1.length → c.port.queue.2.length = c.port.queue.1.length
  quiet : b.port.busy = [] → c.port.wake = false → b.port.queue.2.length = b.port.queue.1.length → b.port.wake = false ∧ c.port.queue = b.port.queue
  awake : b.port.wake = true → ¬c.port.wake = false
  rings : c.port.wake = true → b.port.wake = true ∨ ∃ o ∈ ms.flatMap Begun.ops, o.kind = .TxReady
  alike : NoneNew b.pairs c.pairs b.senders.val c.senders.val

theorem PortStarts.refl : PortStarts b [] b := ⟨rfl, id, fun _ off _ => ⟨off, rfl⟩, fun on => by simp [on], .inl, .refl⟩

theorem line_longer {time : U64} : ∀ {ps : List image.PacketDescriptor} {l : List Nat × List Seen}, l.2.length = l.1.length →
    (line time l ps).1.length = l.1.length + ps.length ∧ (line time l ps).2.length = l.1.length + ps.length
  | [], _, even => ⟨rfl, even⟩
  | p :: ps, l, even => by
    have ⟨one, two⟩ := enter_length (time := time) (p := p) even.symm
    have ⟨three, four⟩ := line_longer (time := time) (ps := ps) (l := enter time l p) (two.trans ((congrArg (· + 1) even).trans one.symm))
    change (line time (enter time l p) ps).1.length = _ ∧ (line time (enter time l p) ps).2.length = _
    rw [three, four, one, List.length_cons]
    omega

/-- **An idle port without a token had none before packets joined the queue, and none has joined.** -/
theorem nobody_joined {busy : List Nat} {wake : Bool} {time : U64} {l : List Nat × List Seen} {ps : List image.PacketDescriptor}
    (idle : busy = []) (asleep : wake = false) (even : l.2.length = l.1.length)
    (none' : TcpTimeout.wakes busy wake (line time l ps).1 = none) : ps = [] := by
  subst idle asleep
  have empty : (line time l ps).1 = [] := by simpa [TcpTimeout.wakes] using none'
  have := (line_longer (time := time) (ps := ps) even).1
  rw [empty] at this
  rw [List.length_nil] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem ran_some {α : Type} {m : Result α} {a : α} (h : ControlFrame.result m = some a) : m = ok a := by
  cases m <;> simp_all [ControlFrame.result]

/-- A sender that starts with SACK stays a TCP sender. -/
private theorem sack_started {src : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {next next' sourced sourced' : U64} {o o' : Scores}
    {step : scalar.sack.Step}
    (run : scalar.sack.step src (TcpTimeout.lone g next sourced o) 0#usize .Start = ok (.Ok step, TcpTimeout.lone g' next' sourced' o')) :
    ∃ t, g'.kind = .Tcp t := by
  obtain ⟨k, s, at', kind⟩ := TcpTimeout.fed_sender run
  obtain rfl : g = k := Option.some.inj at'
  unfold scalar.sack.step at run
  rw [StoreProof.vindex_mut _ 0#usize (by simp [TcpTimeout.lone]), bind_ok] at run
  have here : (TcpTimeout.lone g next sourced o).generators.val[(0#usize).val]'(by simp [TcpTimeout.lone]) = g := rfl
  simp only [uncurry, here, kind] at run
  obtain ⟨⟨o1, _⟩, _, run⟩ := bound run
  cases o1 with
  | none => simp at run
  | some table =>
  obtain ⟨⟨o1, _⟩, _, run⟩ := bound run
  cases o1 with
  | none => simp at run
  | some board =>
  obtain ⟨⟨m, out⟩, _, run⟩ := bound run
  obtain ⟨⟨r, g1, t1, n1⟩, _, run⟩ := bound run
  simp only [uncurry] at run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
  | Ok ps =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨r, t2⟩, _, run⟩ := bound run
  simp only [uncurry] at run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
  | Ok timer =>
  simp only [bind_ok] at run
  obtain ⟨⟨n2, gs, t3⟩, _, run⟩ := bound run
  simp only [uncurry] at run
  obtain ⟨g2, store, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
  | Ok total =>
  simp only [bind_ok] at run
  have one := congrArg (fun r => r.2.generators.val) (same run)
  unfold scalar.tcp.store at store
  obtain rfl := same store
  refine ⟨t3, ?_⟩
  have set := congrArg (·[0]?) one
  simp only [alloc.vec.Vec.set_val_eq] at set
  exact (congrArg image.FlowGeneratorState.kind (Option.some.inj set)).symm

/-- A sender with BBR that starts is a TCP sender. -/
theorem paced_started {src : scalar.tcp.Source} {next next' sourced sourced' : U64} {o o' : Scores} {step : scalar.host.bbr.Step}
    (run : scalar.host.bbr.step src (TcpTimeout.lone g next sourced o) 0#usize .Start = ok (.Ok step, TcpTimeout.lone g' next' sourced' o')) :
    ∃ t, g'.kind = .Tcp t := by
  have all : Sizes.Holds (scalar.host.bbr.step src (TcpTimeout.lone g next sourced o) 0#usize .Start) fun res => ∀ step, res.1 = .Ok step →
      ∃ g', res.2.generators.val[0]? = some g' ∧ ∃ t, g'.kind = .Tcp t := by
    have lent : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.FlowGeneratorState)
        (TcpTimeout.lone g next sourced o).generators 0#usize = ok (g, fun x => (TcpTimeout.lone g next sourced o).generators.set 0#usize x) := by
      rw [StoreProof.vindex_mut _ _ (by simp [TcpTimeout.lone])]; rfl
    unfold scalar.host.bbr.step
    simp only [lent, bind_ok, uncurry]
    unwind
    all_goals intro step made
    all_goals first
      | (simp at made; done)
      | (rename scalar.tcp.store _ _ = ok _ => store
         unfold scalar.tcp.store at store; cases same store; exact ⟨_, rfl, _, rfl⟩)
  obtain ⟨_, first, is⟩ := all _ run step rfl
  obtain rfl := Option.some.inj first
  exact is

/-- A sender that starts does not wait: its first turn is a tick, or it is no queue pair. -/
theorem started_other {flow : event.FlowId} {stage : Option image.CollectiveStage} {b : Board} {m : Begun} {port : TcpBurst.Port}
    (S : HostArm.Starts net node flow now g stage b m port) : scalar.card.waits m.sender ≠ ok true := by
  intro waits
  cases S with
  | plain run _ =>
    have pair := waits_pair waits
    unfold opened at run
    simp only [Option.bind_eq_bind] at run
    obtain ⟨o, opens, run⟩ := Option.bind_eq_some_iff.mp run
    have opens := ran_some opens
    split at run
    · obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
      split at run <;> cases run
      unfold scalar.stage.opening at opens
      rcases pair with (⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) | ⟨_, is⟩ <;> · change g.kind = _ at is; rw [is] at opens; cases same opens
    · obtain ⟨⟨child, g1⟩, start, run⟩ := Option.bind_eq_some_iff.mp run
      have start := ran_some start
      split at run
      · rename_i eq; cases eq; cases run
        unfold startTick scalar.stage.start_roce at start
        cases kind : g.kind <;> simp only [kind, scalar.selective.find_sender_mut, bind_ok, uncurry] at start <;>
          cases same start
        all_goals simp [scalar.card.waits] at waits
      · cases run
    · cases run
  | window kind sends _ =>
    obtain ⟨_, is⟩ : ∃ t, _ := by
      cases sends.plans with
      | plain _ _ _ _ prepares => exact tcp_prepared prepares
      | sack _ _ _ _ steps => exact sack_started steps
      | paced _ _ steps => exact paced_started steps
    rcases waits_pair waits with (⟨_, is'⟩ | ⟨_, is'⟩ | ⟨_, is'⟩) | ⟨_, is'⟩ <;> cases is.symm.trans is'

theorem _root_.DispatchProof.HostArm.Opens.rouses {m : Begun} (one : Opens net node now b c m) : PortStarts b [m] c := by
  have agreement := one.recovery
  obtain ⟨position, place, stage, waiting, g, cause, _, _, _, _, _, _, at', _, start, senders, _⟩ := one
  have alike : NoneNew b.pairs c.pairs b.senders.val c.senders.val := by
    refine .trans (.rows agreement.record) ?_
    rw [senders, alloc.vec.Vec.set_val_eq]
    exact .set at' fun waits => absurd waits (started_other start)
  cases start with
  | plain _ stays => exact ⟨by rw [stays], by rw [stays]; exact id, fun _ off _ => ⟨by rw [← stays]; exact off, by rw [stays]⟩, fun on => by rw [stays]; simp [on], fun on => .inl (by rw [← stays]; exact on), alike⟩
  | @window t timer ready _ _ sends made =>
    refine ⟨sends.busy, fun even => ?_, fun idle off even => ?_, fun on => by rw [sends.wake]; simp [on], fun on => ?_, alike⟩
    · rw [sends.queue]; exact (line_longer even).2.trans (line_longer even).1.symm
    · have off := sends.wake.symm.trans off
      simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at off
      refine ⟨off.1, ?_⟩
      have none' := sends.wakes
      rw [off.2, sends.queue] at none'
      rw [sends.queue, nobody_joined idle off.1 even none'.symm]; rfl
    · have on := sends.wake.symm.trans on
      rcases Bool.or_eq_true_iff.mp on with was | some'
      · exact .inl was
      · obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.mp some'
        exact .inr ⟨⟨node, .TxReady, p, now⟩, by rw [made]; simp [Begun.ops, windowOf, ringing], rfl⟩

theorem _root_.DispatchProof.HostArm.Openings.rouses (all : Openings net node now b ms c) : PortStarts b ms c := by
  induction all with
  | done => exact .refl
  | more one _ ih =>
    have one := one.rouses
    refine ⟨ih.busy.trans one.busy, ih.even ∘ one.even, fun idle off even => ?_, fun on => ih.awake (by simpa using one.awake on), fun on => ?_, one.alike.trans ih.alike⟩
    · obtain ⟨mid, same1⟩ := ih.quiet (one.busy.trans idle) off (one.even even)
      obtain ⟨first, same2⟩ := one.quiet idle mid even
      exact ⟨first, same1.trans same2⟩
    · rcases ih.rings on with was | ⟨o, mem, is⟩
      · rcases one.rings was with was | ⟨o, mem, is⟩
        · exact .inl was
        · exact .inr ⟨o, by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at mem ⊢; exact List.mem_append_left _ mem, is⟩
      · exact .inr ⟨o, by simp only [List.flatMap_cons]; exact List.mem_append_right _ mem, is⟩

theorem _root_.DispatchProof.HostArm.Ensues.rouses (all : Ensues net node now b ms c) : PortStarts b ms c := by
  rcases all with ⟨_, rfl, rfl⟩ | ⟨_, all⟩
  · exact .refl
  · exact all.rouses

/-- **The starts after a plan lose no sender.** `b` is the host after the plan `first`, perhaps with other counters of its stages. -/
theorem Attends.starts {i : stage_index.HostStageSlot} (one : Attends a input first) (all : PortStarts b ms c)
    (port : b.port = portAfter input first) (senders : b.senders = first.rest.state.generators)
    (pairs : b.pairs = first.rest.state.roce_selective := by rfl) : Attends a input (withStarts first i c ms) := by
  refine ⟨fun idle off even => ?_, fun on => ?_⟩
  · have mid : first.wake = false → first.waiting.length = first.join.queue.length := fun off => (one.quiet idle off even).2.1
    by_cases was : first.wake = false
    · have := all.quiet (by rw [port]; exact idle) off (by rw [port]; exact mid was)
      rw [port] at this
      obtain ⟨_, queue⟩ := this
      obtain ⟨asleep, even', rest⟩ := one.quiet idle was even
      refine ⟨asleep, ?_, fun s' link alike seats before => ?_⟩
      · change c.port.queue.2.length = c.port.queue.1.length
        rw [queue]; exact even'
      · change takes _ s' c.port.queue.2 = none
        rw [queue]
        refine rest s' link (.trans ?_ alike) seats before
        have := all.alike
        rw [senders, pairs] at this
        exact this
    · exact absurd off (all.awake (by rw [port]; exact Bool.eq_true_of_not_eq_false was))
  · rcases all.rings on with was | ⟨o, mem, is⟩
    · rw [port] at was
      exact (one.rings was).imp_right fun ⟨o, mem, is⟩ => ⟨o, List.mem_append_left _ mem, is⟩
    · exact .inr ⟨o, List.mem_append_right _ mem, is⟩

end

/-! ## The answers of the transports -/

/-- **The ready bit after an answer.** An answer sets it unless a packet is in service, and nothing clears it. -/
def Readies (idle pending wake : Bool) (out : Option (image.PacketDescriptor × Bool)) : Prop :=
  (idle = true → out ≠ none → wake = true) ∧ wake = (pending || out.any (·.2))

theorem hpcc_readies {node : event.NodeId} {count now received next sourced received' next' sourced' : U64} {r r' : image.RoceReceiverState}
    {p : image.PacketDescriptor} {h : hpcc.HpccDataHeader} {idle pending wake : Bool} {step : scalar.hpcc.ReceiverStep}
    (run : scalar.hpcc.receive_data node count r p h now received next sourced idle pending = ok (.Ok step, r', received', next', sourced', wake)) :
    Readies idle pending wake (step.feedback.map (·, step.ready)) := by
  have all : Sizes.Holds (scalar.hpcc.receive_data node count r p h now received next sourced idle pending)
      fun v => ∀ o, v.1 = .Ok o → Readies idle pending v.2.2.2.2.2 (o.feedback.map (·, o.ready)) := by
    unfold scalar.hpcc.receive_data
    unwind
    all_goals intro o eq
    all_goals cases eq
    all_goals cases idle <;> cases pending <;> simp_all [Readies]
  exact all _ run _ rfl

theorem swift_readies {node : event.NodeId} {count stop received next sourced received' next' sourced' : U64} {a : Raw} {full : Bool}
    {r r' : image.SwiftReceiverState} {p : image.PacketDescriptor} {h : image.SwiftDataHeader} {idle pending wake : Bool} {out : scalar.swift.DataOut}
    (run : scalar.swift.receive_data node count a p h stop full r received next sourced idle pending = ok (.Ok out, r', received', next', sourced', wake)) :
    Readies idle pending wake (out.reply.map (·, out.schedule_ready)) := by
  have all : Sizes.Holds (scalar.swift.receive_data node count a p h stop full r received next sourced idle pending)
      fun v => ∀ o, v.1 = .Ok o → Readies idle pending v.2.2.2.2.2 (o.reply.map (·, o.schedule_ready)) := by
    unfold scalar.swift.receive_data
    unwind
    all_goals intro o eq
    all_goals cases eq
    all_goals cases idle <;> cases pending <;> simp_all [Readies]
  exact all _ run _ rfl

theorem roce_readies {node : event.NodeId} {count received next sourced received' next' sourced' : U64} {a : Raw}
    {r r' : image.RoceReceiverState} {p : image.PacketDescriptor} {h : image.RoceDataHeader} {arr : scalar.qp.Arrival} {free pending wake ready : Bool}
    {answer : Option scalar.qp.Feedback} {record : mechanism_trace.MechanismTransitionRecord} {out : Option (image.PacketDescriptor × Bool)}
    (data : p.kind = .RoceData h) (arrive : scalar.qp.arrive r p h a.key.time_ns = ok (.Ok arr, r'))
    (run : scalar.qp.answer node count a.key p h r' arr received next sourced free pending = ok (.Ok (answer, ready, record), received', next', sourced', wake))
    (carries : HostArm.Carries p h ready answer out) : Readies free pending wake out := by
  obtain ⟨_, id, ⟨_, _, sends, _⟩, rfl, is, rfl, _⟩ := roce_data_spec data arrive run carries
  cases id with
  | none =>
    obtain rfl : out = none := carries
    rw [← sends] at is
    simp [Readies, is, RoceProof.ready]
  | some _ =>
    obtain ⟨_, _, rfl⟩ := carries
    rw [← sends] at is
    subst is
    cases free <;> cases pending <;> simp [Readies, RoceProof.ready]

theorem selective_readies {node : event.NodeId} {count received next sourced received' next' sourced' : U64} {key : event.EventKey}
    {r : roce_selective.RoceSelectiveReceiverState} {p : image.PacketDescriptor} {h : image.RoceDataHeader} {arr : scalar.selective.SelectiveArrival} {free pending wake ready : Bool}
    {answer : Option scalar.selective.SelectiveFeedback} {out : Option (image.PacketDescriptor × Bool)}
    {counted counted' : Option U64}
    (run : scalar.selective.answer node count key p h r arr counted received next sourced free pending false =
      ok (.Ok (answer, ready, none), counted', received', next', sourced', wake))
    (carries : HostArm.Returned p ready answer out) : Readies free pending wake out := by
  obtain ⟨_, rfl, made⟩ := selective_answered run
  split at made
  · obtain ⟨rfl, rfl, _⟩ := made
    obtain rfl : out = none := carries
    simp [Readies]
  · obtain ⟨_, _, _, rfl, rfl, _⟩ := made
    obtain ⟨_, _, rfl⟩ := carries
    cases free <;> cases pending <;> simp [Readies]

/-! ## The arms of a host -/

section
variable {net : image.SimulationImage} {g : image.FlowGeneratorState}
variable {a : Raw} {input : RoleState Rows .host} {plan first : Plan HostArm.Kept}

/-! ## The plans of a host -/

section
variable {timer : Option ArmedTimer} {content : Sent} {carried : Carried} {token ready : Option event.PayloadId}

theorem woken {w : Bool} (on : (w || token.isSome) = true) : w = true ∨ ∃ p, token = some p :=
  (Bool.or_eq_true_iff.mp on).imp_right Option.isSome_iff_exists.mp

theorem asleep {w : Bool} (off : (w || token.isSome) = false) : w = false ∧ token = none := by
  simpa only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using off

/-- **A plan whose last step is the question to the card.** No packet joins the queue. -/
theorem Attends.asks (wake : plan.wake = (input.privateState.wake || token.isSome))
    (asked : token.map (·.val) = tokenAt input plan.rest) (sends : ∀ p, token = some p → ∃ o ∈ plan.ops, o.kind = .TxReady)
    (queue : plan.join.queue = input.serviceQueue) (waiting : plan.waiting = input.privateState.waiting) : Attends a input plan := by
  refine ⟨fun idle off even => ?_, fun on => ?_⟩
  · obtain ⟨was, none'⟩ := asleep (wake.symm.trans off)
    refine ⟨was, by rw [queue, waiting]; exact even, fun s' link alike seats _ => ?_⟩
    rw [waiting]
    exact no_token idle was even (asked.symm.trans (by rw [none']; rfl)) link alike seats
  · exact (woken (wake.symm.trans on)).imp_right fun ⟨p, is⟩ => sends p is

/-- The token of a plan that asks the card. -/
theorem token_sent {ops : List scalar.ChildEmission} (p : event.PayloadId) (is : token = some p) :
    ∃ o ∈ ops ++ token.toList.map fun p => (⟨a.target, .TxReady, p, a.key.time_ns⟩ : scalar.ChildEmission), o.kind = .TxReady :=
  ⟨⟨a.target, .TxReady, p, a.key.time_ns⟩, by rw [is]; simp, rfl⟩

/-- `busy.isNone` is the reading of the program for an idle port. -/
theorem free_empty {busy : Option event.PayloadId} (is : (busy.map (·.val)).toList = input.committedService) :
    busy.isNone = input.committedService.isEmpty := by rw [← is]; cases busy <;> rfl

/-- **An answer joins the queue**, and takes the token of an idle port. -/
theorem Attends.settles {state' : image.HostState} {wake echoes : Bool} {out : Option (image.PacketDescriptor × Bool)} {hops : Option Hops}
    {mark : Option stage_index.HostStageSlot} {ends : Option scalar.ArrivalDisposition} {blocks : Option image.SackReply}
    (bit : Readies input.committedService.isEmpty input.privateState.wake wake out) (link : state'.pfc = input.privateState.rest.state.pfc)
    (alike : NoneNew input.privateState.rest.state.roce_selective state'.roce_selective input.privateState.rest.state.generators.val state'.generators.val) :
    Attends a input (HostArm.settles input a state' wake out echoes hops mark ends blocks) := by
  obtain ⟨claims, woke⟩ := bit
  have rings : wake = true → input.privateState.wake = true ∨ ∃ o ∈ HostArm.wakes a out, o.kind = .TxReady := fun on => by
    refine (Bool.or_eq_true_iff.mp (woke.symm.trans on)).imp_right fun some' => ?_
    rcases out with _ | ⟨d, b⟩
    · cases some'
    · obtain rfl : b = true := by simpa using some'
      exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
  cases out with
  | none => exact .calm (fun off => (Bool.or_eq_false_iff.mp (woke.symm.trans off)).1) (fun on => by simpa using woke.symm.trans on) rfl link rfl rfl alike
  | some x => exact .claims (fun idle _ => claims (by rw [idle]; rfl) (by simp)) rings

/-- **Segments join the queue**, and the first packet of the queue takes the token of an idle port. -/
theorem joined_claims {ps : List image.PacketDescriptor} {time : U64} (idle : input.committedService = [])
    (even : input.privateState.waiting.length = input.serviceQueue.length) (some' : ps ≠ [])
    (wakes : ready.map (·.val) = TcpTimeout.wakes input.committedService input.privateState.wake
      (line time (input.serviceQueue, input.privateState.waiting) ps).1) : (input.privateState.wake || ready.isSome) = true := by
  by_contra off
  obtain ⟨was, none'⟩ := asleep (Bool.eq_false_iff.mpr off)
  rw [none'] at wakes
  exact some' (nobody_joined (l := (input.serviceQueue, input.privateState.waiting)) idle was even wakes.symm)

theorem issues_token {t : Option image.TcpTimerState} {p : event.PayloadId} (is : ready = some p) :
    ∃ o ∈ TcpSend.issues a t ready, o.kind = .TxReady :=
  ⟨⟨a.target, .TxReady, p, a.key.time_ns⟩, by rw [is]; simp [TcpSend.issues], rfl⟩

theorem not_tcp {t} (kind : g.kind = .Tcp t) : ¬CardPair g := by rintro ((⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) | ⟨_, is⟩) <;> cases kind.symm.trans is
theorem not_constant {t} (kind : g.kind = .Constant t) : ¬CardPair g := by rintro ((⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) | ⟨_, is⟩) <;> cases kind.symm.trans is

/-- **A packet at its source.** -/
theorem injects_attends {brings : Raw → Seen} {marks : Mark} (even : input.privateState.waiting.length = input.serviceQueue.length)
    (does : Injects brings marks carried .host input a plan) : Attends a input plan := by
  obtain ⟨_, d, b, _, does, rfl⟩ := does
  refine .claims (fun idle _ => ?_) fun on => ?_
  · change (input.privateState.wake || HostArm.idle input) = true
    unfold HostArm.idle
    rw [idle]; cases input.privateState.wake <;> rfl
  · refine (Bool.or_eq_true_iff.mp on).imp_right fun free => ?_
    have wake : ∃ o ∈ sourceWake input a, o.kind = .TxReady := ⟨_, by unfold sourceWake; rw [ite_eq_left free]; exact List.mem_singleton.mpr rfl, rfl⟩
    -- The first packet of the line takes the token.
    have rung : ∀ {ps : List image.PacketDescriptor} {t : Option image.TcpTimerState} {ready : Option event.PayloadId},
        ready.map (·.val) = (if HostArm.idle input then
          (line a.key.time_ns (input.serviceQueue, input.privateState.waiting) ({ d with ecn_marked := marks a } :: ps)).1.head? else none) →
        ∃ o ∈ TcpSend.issues a t ready, o.kind = .TxReady := by
      intro ps t ready head
      cases is : ready with
      | some p => exact issues_token rfl
      | none =>
        rw [ite_eq_left free, is] at head
        have empty := List.head?_eq_none_iff.mp head.symm
        have := (line_longer (time := a.key.time_ns) (ps := { d with ecn_marked := marks a } :: ps) (l := (input.serviceQueue, input.privateState.waiting)) even).1
        rw [empty] at this
        simp at this
    cases does with
    | preloaded => exact wake
    | constant => obtain ⟨o, mem, is⟩ := wake; exact ⟨o, List.mem_append_right _ mem, is⟩
    | tcp _ _ _ _ _ _ _ _ _ _ _ head | sack _ _ _ _ _ _ _ _ _ head => exact rung head
    | paced _ _ _ _ _ _ _ _ _ _ head => obtain ⟨o, mem, is⟩ := rung head; exact ⟨o, List.mem_append_left _ mem, is⟩

/-- A child that wakes the port is the event `TxReady`. -/
theorem waking_sent {ops : List scalar.ChildEmission} (on : ops.any waking = true) : ∃ o ∈ ops, o.kind = .TxReady := by
  obtain ⟨o, mem, is⟩ := List.any_eq_true.mp on
  refine ⟨o, mem, ?_⟩
  unfold waking at is
  split at is
  · assumption
  · cases is

/-- **A timer of a stage.** Its own sender sends no packet, and the stages that wait for it start. -/
theorem stage_attends {slot : Nat} (now : OccursAt net slot input.privateState.rest) (staffed : Staffed net) {message : Bool} {flow : event.FlowId}
    {b : Born} {mark : Option stage_index.HostStageSlot} (does : StageTicks message flow input.privateState.rest (portIn input) a b mark) :
    Attends a input (tickPlan input a none b mark) := by
  obtain ⟨i, position, g, g', signal, way, stages, index, causes, op, c, ms, has, first, at', ends, run, leaves, starts, rfl, rfl⟩ := does
  have constant : ¬CardPair g' := by
    cases message with
    | true =>
      unfold StageEnds scalar.stage.notify at ends
      cases is : g.kind <;> simp only [is] at ends <;> try cases same ends
      obtain ⟨⟨o, e⟩, _, ends⟩ := bound ends
      cases o with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, uncurry] at ends
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at ends
        obtain ⟨_, _, ends⟩ := bound ends
        cases same ends
        exact not_constant rfl
    | false =>
      obtain ⟨r, d, is, role⟩ := ends.computes
      obtain ⟨_, _, rfl, _⟩ := ends
      obtain ⟨x, s, still, host, state, _⟩ := now
      rw [state] at at' is
      exact not_constant (staffed.constant_here still (List.mem_of_getElem? host) at' (Option.join_eq_some_iff.mp is) role).choose_spec
  have woke : c.port.wake = (input.privateState.wake || (ms.flatMap Begun.rings).any waking) := by
    rcases starts with ⟨_, rfl, rfl⟩ | ⟨_, all⟩
    · simp [portIn]
    · exact all.woke
  have rouses := starts.rouses
  have starts := starts.queued
  have rung : (ms.flatMap Begun.rings).any waking = true → (op.toList ++ ms.flatMap Begun.ops).any waking = true := fun on => by
    obtain ⟨o, mem, is⟩ := List.any_eq_true.mp on
    obtain ⟨m, inside, mem⟩ := List.mem_flatMap.mp mem
    exact List.any_eq_true.mpr ⟨o, List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, inside, List.mem_append_left _ mem⟩), is⟩
  have quiet : (input.privateState.wake || (op.toList ++ ms.flatMap Begun.ops).any waking) = false → input.privateState.wake = false ∧ c.port.wake = false := by
    intro off
    obtain ⟨was, none'⟩ := Bool.or_eq_false_iff.mp off
    refine ⟨was, ?_⟩
    rw [woke, was, Bool.false_or]
    exact Bool.eq_false_iff.mpr fun on => by rw [rung on] at none'; cases none'
  have line' := starts.1
  refine ⟨fun idle off even => ?_, fun on => (Bool.or_eq_true_iff.mp on).imp_right waking_sent⟩
  obtain ⟨was, off⟩ := quiet off
  have stays := (rouses.quiet idle off even).2
  have lined : line a.key.time_ns (input.serviceQueue, input.privateState.waiting) (ms.flatMap Begun.burst) = (input.serviceQueue, input.privateState.waiting) :=
    line'.symm.trans stays
  refine ⟨was, ?_, fun s' link alike seats before => ?_⟩
  · change (line _ _ (ms.flatMap Begun.burst)).2.length = (line _ _ (ms.flatMap Begun.burst)).1.length
    rw [lined]; exact even
  · change takes _ s' (line _ _ (ms.flatMap Begun.burst)).2 = none
    rw [lined]
    have moved : NoneNew input.privateState.rest.state.roce_selective c.pairs input.privateState.rest.state.generators.val c.senders.val := by
      refine .trans (.other at' constant) ?_
      have := rouses.alike
      rwa [show (input.privateState.rest.state.generators.set position g').val = _ from alloc.vec.Vec.set_val_eq ..] at this
    exact (takes_same (s := input.privateState.rest.state) link (moved.trans alike) seats).trans before

/-- **A pacing timer of a stage.** -/
theorem paces_attends {image : SimulationImage Rows} {timed : Nat → Option Content} {slot : Nat} (now : OccursAt net slot input.privateState.rest)
    (staffed : Staffed net) (does : Paces image timed .host input a plan) : Attends a input plan := by
  obtain ⟨own, b, mark, does, rfl⟩ := does
  cases does with
  | compute _ _ _ does => exact stage_attends now staffed does
  | message _ _ _ does => exact stage_attends now staffed does

/-- **Feedback at a queue pair.** -/
private theorem follows_attend {node : event.NodeId} {now : U64} {b c : Board} {ms : List Begun}
    {ended : Option (U64 × U64 × U64)} {packet : image.PacketDescriptor}
    (follows : PairFollows net node now ended packet b ms c) : PortStarts b ms c := by
  unfold PairFollows at follows
  split at follows
  · obtain ⟨rfl, rfl⟩ := follows; exact .refl
  · obtain ⟨b1, ends, all⟩ := follows
    have all := all.rouses
    obtain ⟨_, _, ends⟩ := ends
    split at ends
    · subst ends; exact all
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := ends
      exact ⟨all.busy, all.even, all.quiet, all.awake, all.rings, all.alike⟩

theorem pairs_attend {hears : Hears} (does : pairReplies content carried hears .host input a plan timer) : Attends a input plan := by
  obtain ⟨packet, position, i, g, out, after, token, c, ms, first, _, _, _, _, _, placed, asked, rfl, follows, rfl, _⟩ := does
  obtain ⟨_, _, _, _, _, _, rfl⟩ := placed
  refine .starts (.asks rfl asked (fun p is => token_sent p is) rfl rfl) (b := boardAfter input _ i) ?_ rfl rfl
  exact follows_attend follows

/-- **A class that is open after a pause frame which does not release it was open before.** -/
theorem still_open {old : SwitchArm.Paused} {header : image.PfcHeader} {change : scalar.pfc.Change} {sets : SwitchArm.Paused}
    (remote : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0) (good : ∀ s ∈ old.val, Ascending s)
    (step : HostArm.Commands a header old change sets) (keeps : change.released = false) {k : Nat} (open' : openAt sets k = true) : openAt old k = true := by
  obtain ⟨mask, before, _⟩ := HostArm.mask_exists old
  obtain ⟨released, _, after⟩ := commanded_sound remote phase good step mask before
  have reads : ∀ {sets : SwitchArm.Paused} {mask}, PfcControl.Reception.Holds HostArm.holders sets mask → k < 8 →
      openAt sets k = LeanGuard.Days.Semantics.Pfc.eligible mask k := by
    intro sets mask holds less
    obtain ⟨s, at', view⟩ := holds k less
    unfold openAt LeanGuard.Days.Semantics.Pfc.eligible
    rw [at', ← view]
    simp [HostArm.holders]
  by_cases less : k < 8
  · rw [reads before less]
    rw [reads after less] at open'
    by_cases own : k = (frameAt a header).header.priority
    · subst own
      rw [keeps] at released
      unfold PfcControl.released at released
      simp only [open', Bool.and_true] at released
      simpa using released.symm
    · have := PfcControl.step_other_priority ⟨mask, [], none, false, 0⟩ (frameAt a header) own
      unfold LeanGuard.Days.Semantics.Pfc.eligible at open' ⊢
      rw [← this]
      exact open'
  · unfold openAt
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

/-- **If classes only close at a link without credits, then the card takes nobody new.** -/
theorem closes_only {s s' : image.HostState} {link : image.HostPfcState} {sets : SwitchArm.Paused} {waiting : List Seen}
    (plain : link.is_pfc = ok true) (port : s.pfc = some link) (port' : s'.pfc = some { link with paused_by_controller := sets })
    (opened : ∀ {k : Nat}, openAt sets k = true → openAt link.paused_by_controller k = true) (before : takes net s waiting = none) :
    takes net s' waiting = none := by
  -- Without credits the card takes whom it chooses.
  have free : ∀ {l : image.HostPfcState}, l.extra = link.extra → HostArm.creditOf (some l) = none := by
    intro l same'
    unfold image.HostPfcState.is_pfc at plain
    unfold HostArm.creditOf
    simp only [Option.bind_some, same']
    rcases extra : link.extra with _ | _ | _ | _ <;> rw [extra] at plain <;> first | done | cases same plain
  have chooses : ∀ {l : image.HostPfcState} {s : image.HostState}, s.pfc = some l → l.extra = link.extra →
      takes net s waiting = (card l).choose s.generators.val.length (HostArm.paused l) (frontOf waiting (firstOf net (some l) waiting)) := by
    intro l s is same'
    unfold takes covers
    rw [is, free same']
    change Option.filter (fun _ => true) ((card l).choose _ (HostArm.paused l) _) = _
    generalize (card l).choose _ _ _ = chosen
    cases chosen <;> rfl
  rw [chooses port rfl] at before
  rw [chooses port' rfl]
  have nobody := mt CardSpec.Card.serves_somebody.mpr (by rw [before]; simp)
  rw [← Option.not_isSome_iff_eq_none, CardSpec.Card.serves_somebody]
  have gate : ∀ {l : image.HostPfcState} (k : Class), HostArm.paused l k = !openAt l.paused_by_controller k.val := by
    intro l k
    unfold HostArm.paused openAt
    rw [List.getElem?_eq_getElem (by simp)]
    rfl
  refine fun some' => nobody (some'.imp (fun front => ?_) fun ⟨k, free, mem⟩ => ⟨k, ?_, mem⟩)
  · unfold frontOf firstOf at front ⊢
    simp only [Option.isSome_map, List.findIdx?_isSome, List.any_eq_true] at front ⊢
    obtain ⟨p, mem, open'⟩ := front
    refine ⟨p, mem, ?_⟩
    unfold passes at open' ⊢
    simp only [Option.all_eq_true] at open' ⊢
    exact fun d is f flow => opened (open' d is f flow)
  · rw [gate] at free ⊢
    simpa using opened (by simpa using free)

/-- **A pause frame that does not release its class** closes classes only, and the link has no credits. So the card has nobody after it, if it
    had nobody before. A resume frame that releases the class asks the card. -/
theorem pause_attends (gates : Gates input.privateState.rest.state.pfc) (remote : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (does : pauseReplies content .host input a plan timer) : Attends a input plan := by
  obtain ⟨packet, link, link', asks, after, token, came, port, ⟨header, change, sets, kind, plain, commands, rfl, rfl⟩, rfl, asked, rfl, rfl⟩ := does
  cases released : change.released with
  | true =>
    rw [released, ite_eq_left rfl] at asked
    exact .asks rfl asked (fun p is => token_sent (ops := []) p is) rfl rfl
  | false =>
    rw [released] at asked
    obtain rfl : token = none := by cases token <;> simp_all
    refine ⟨fun idle off even => ⟨(asleep off).1, even, fun s' link' alike seats before => ?_⟩, fun on => .inl (by simpa using on)⟩
    exact closes_only plain port link' (still_open remote phase (gates link port) commands released) before

/-- **A credit return** asks the card. -/
theorem credit_attends (does : creditReplies content .host input a plan timer) : Attends a input plan := by
  obtain ⟨_, _, _, _, _, token, _, _, ⟨_, _, _, _, _, _, _, rfl⟩, rfl, asked, rfl, _⟩ := does
  exact .asks rfl (asked.trans (ite_eq_left rfl)) (fun p is => token_sent (ops := []) p is) rfl rfl

end

end

section
variable {net : image.SimulationImage} {a : Raw} {input : RoleState Rows .host} {plan first : Plan HostArm.Kept}
  {timer : Option ArmedTimer} {content : Sent} {carried : Carried} {token ready : Option event.PayloadId} {b c : Board} {ms : List Begun}

/-- The starts read neither the counters of the stages nor the index. -/
theorem PortStarts.board {stages index causes} (all : PortStarts { b with stages := stages, index := index, causes := causes } ms c) : PortStarts b ms c :=
  ⟨all.busy, all.even, all.quiet, all.awake, all.rings, all.alike⟩

/-- Further events do no harm. -/
theorem Attends.more (one : Attends a input plan) (ops : List scalar.ChildEmission) : Attends a input { plan with ops := plan.ops ++ ops } :=
  ⟨one.quiet, fun on => (one.rings on).imp_right fun ⟨o, mem, is⟩ => ⟨o, List.mem_append_left _ mem, is⟩⟩

/-- **A TCP sender sends**, and the first packet of the queue takes the token of an idle port. -/
theorem Attends.advances {state' : image.HostState} {table : TcpLedger.Table} {ps : List image.PacketDescriptor} {t : Option image.TcpTimerState}
    (wakes : ready.map (·.val) = TcpTimeout.wakes input.committedService input.privateState.wake
      (line a.key.time_ns (input.serviceQueue, input.privateState.waiting) ps).1) (link : state'.pfc = input.privateState.rest.state.pfc)
    (alike : NoneNew input.privateState.rest.state.roce_selective state'.roce_selective input.privateState.rest.state.generators.val state'.generators.val) :
    Attends a input (HostArm.advances input a state' table ps t ready) := by
  refine ⟨fun idle off even => ?_, fun on => (woken on).imp_right fun ⟨p, is⟩ => issues_token is⟩
  obtain ⟨was, none'⟩ := asleep off
  rw [none'] at wakes
  obtain rfl := nobody_joined (l := (input.serviceQueue, input.privateState.waiting)) idle was even wakes.symm
  exact ⟨was, even, fun s' link' alike' seats before => (takes_same (s := input.privateState.rest.state) (link'.trans link) (alike.trans alike') seats).trans before⟩

/-- A sender with BBR takes a step, and no sender with a turn is new. -/
theorem NoneNew.stepped {s s' : image.HostState} {pos : Usize} {g g' : image.FlowGeneratorState} {t : image.TcpGenerator}
    (at' : s.generators.val[pos.val]? = some g) (gens : s'.generators = s.generators.set pos g') (kind : g'.kind = .Tcp t)
    (rows : s'.roce_selective = s.roce_selective) : NoneNew s.roce_selective s'.roce_selective s.generators.val s'.generators.val := by
  rw [gens, rows, alloc.vec.Vec.set_val_eq]
  exact .other at' (not_tcp kind)

/-- **A sender with BBR takes a step at one of its timers**, and queues at most one packet. -/
theorem Attends.paces {next : image.HostState} {step : scalar.host.bbr.Step}
    (wakes : ready.map (·.val) = TcpTimeout.wakes input.committedService input.privateState.wake
      (line a.key.time_ns (input.serviceQueue, input.privateState.waiting) step.plan.packets.val).1) (link : next.pfc = input.privateState.rest.state.pfc)
    (alike : NoneNew input.privateState.rest.state.roce_selective next.roce_selective input.privateState.rest.state.generators.val next.generators.val) :
    Attends a input (TcpTimeout.pacing input a next step ready) :=
  have A := Attends.advances (state' := next) (table := ⟨input.privateState.rest.segments⟩) (t := step.plan.timer) wakes link alike
  ⟨A.quiet, fun on => (A.rings on).imp_right fun ⟨o, mem, is⟩ => ⟨o, List.mem_append_left _ mem, is⟩⟩

/-- **The timeout of the TCP senders of a host.** -/
theorem expiry_attends (now : Occurs net input.privateState.rest) (does : TcpTimeout.Timeouts input a plan) : Attends a input plan := by
  cases does with
  | stale => exact .calm id id rfl rfl rfl rfl .refl
  | @due _ _ _ _ _ _ _ _ _ o ready _ R wakes =>
    exact .claims (fun idle even => joined_claims (ps := [o.packet]) idle even (by simp) wakes)
      fun on => (woken on).imp_right fun ⟨p, is⟩ => issues_token is
  | @paced _ _ _ _ _ _ ready R leaves wakes =>
    obtain ⟨_, _, _, W, at', gens⟩ := R.went now
    exact .paces wakes (by rw [W.left.frame]; rfl) (.stepped at' gens W.kind (by rw [W.left.frame]; rfl))
  | @repairs _ _ _ _ _ _ packet ready _ R wakes =>
    exact .claims (fun idle even => joined_claims (ps := [packet]) idle even (by simp) wakes)
      fun on => (woken on).imp_right fun ⟨p, is⟩ => issues_token is

/-- **A departure event of a sender with BBR.** -/
theorem departure_attends {flow : event.FlowId} {req : Option scalar.SupersededTimer} (now : Occurs net input.privateState.rest)
    (does : TcpTimeout.Turns flow .Tick input a plan req) : Attends a input plan := by
  obtain ⟨_, _, _, _, _, ready, T, _, wakes, _, rfl⟩ := does
  obtain ⟨_, _, _, W, at', gens⟩ := T.went now
  exact .paces wakes (by rw [W.left.frame]; rfl) (.stepped at' gens W.kind (by rw [W.left.frame]; rfl))

/-- **A packet from a link.** -/
theorem replies_attend {HPCC : Bool} {slot : Nat} (now : OccursAt net slot input.privateState.rest) (gates : Gates input.privateState.rest.state.pfc) (remote : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (does : hostReplies HPCC content carried .host input a plan timer) : Attends a input plan := by
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, rfl, _⟩ := does; exact .calm id id rfl rfl rfl rfl .refl
  | tcpData =>
    obtain ⟨_, _, _, _, _, _, _, takes, ⟨_, _, _, _, all⟩, rfl⟩ := does
    refine .starts ?_ all.rouses.board rfl rfl
    cases takes with
    | takes => refine .settles ?_ rfl .refl; cases input.committedService.isEmpty <;> cases input.privateState.wake <;> simp [Readies]
  | tcpAck =>
    obtain ⟨_, _, i, _, _, _, _, _, _, _, credits, _, all, rfl⟩ := does
    refine .starts ?_ (all.rouses.board (b := boardAfter input _ i)) rfl rfl
    cases credits with
    | rests hears _ =>
      refine .calm (fun off => (asleep (token := none) off).1) (fun on => by simpa [HostArm.advances] using on) rfl rfl rfl rfl ?_
      change NoneNew _ _ _ (input.privateState.rest.state.generators.set _ _).val
      rw [alloc.vec.Vec.set_val_eq]
      exact .other hears.sender (not_tcp (tcp_heard hears.step).choose_spec)
    | sends hears _ _ _ prepares _ wakes =>
      refine .advances wakes rfl ?_
      change NoneNew _ _ _ ((input.privateState.rest.state.generators.set _ _).set _ _).val
      rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.set_set]
      exact .other hears.sender (not_tcp (tcp_prepared prepares).choose_spec)
  | sackAck =>
    obtain ⟨_, i, position, _, _, _, _, _, next, ready, _, _, _, _, _, role, on, index, finds, _, run, wakes, rfl, _, all, rfl, _⟩ := does
    refine .starts ?_ (all.rouses.board (b := boardAfter input _ i)) rfl rfl
    cases run with
    | plain free run =>
      obtain ⟨_, o, _, pre, W, gens⟩ := sack_fed now role on index finds run
      refine .more (.advances wakes (by rfl) ?_) _
      change NoneNew _ _ _ next.generators.val
      rw [gens, alloc.vec.Vec.set_val_eq]
      exact .other pre.position (not_tcp (t := o.tcp) (by rw [W.generator]; rfl))
    | paced _ run =>
      obtain ⟨_, _, _, _, _, W, at', gens⟩ := bbr_fed now (fun _ => now.occurs.named index finds) run
      refine .more (.advances wakes (by rfl) ?_) _
      change NoneNew _ _ _ next.generators.val
      rw [gens, alloc.vec.Vec.set_val_eq]
      exact .other at' (not_tcp W.kind)
  | header =>
    obtain ⟨_, _, _, _, out, next, _, _, _, busy, run, rfl, _⟩ := does
    obtain ⟨_, _, _, _, _, step⟩ := trimmed_reply run
    obtain ⟨reply, _, made⟩ := step default
    refine .settles ?_ rfl .refl
    cases reply <;> cases out <;> try exact made.elim
    · obtain ⟨_, _, is⟩ := made
      exact ⟨fun _ no => absurd rfl no, by rw [is]; simp⟩
    · obtain ⟨_, _, _, _, wake, is⟩ := made
      rw [← free_empty busy]
      exact ⟨fun idle _ => by rw [is, wake, idle]; cases input.privateState.wake <;> rfl, by rw [is]; rfl⟩
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, data, _, _, _, _, _, busy, arrive, respond, carries, _, rfl, ⟨_, _, _, _, all⟩, rfl, _⟩ := does
    exact .starts (.settles (free_empty busy ▸ roce_readies data arrive respond carries) rfl .refl) all.rouses.board rfl rfl
  | plainFeedback =>
    obtain ⟨_, _, _, _, _, _, _, _, how, rfl, _⟩ := does
    rcases how with ⟨_, g, _, at', _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · refine .calm id id rfl rfl rfl rfl ?_
      change NoneNew _ _ _ (input.privateState.rest.state.generators.set _ _).val
      rw [alloc.vec.Vec.set_val_eq]; exact .set at' fun waits => ⟨waits, fun _ => rfl⟩
    · exact .calm id id rfl rfl rfl rfl .refl
  | roceFeedback => exact pairs_attend does
  | selectiveData =>
    obtain ⟨_, _, _, counted', _, _, r', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, look, _, busy, _, respond, carries,
      _, rfl, ⟨_, _, _, _, all⟩, rfl, _⟩ := does
    refine .starts (.settles (free_empty busy ▸ selective_readies respond carries) rfl ?_) all.rouses.board rfl rfl
    obtain ⟨sel, _, some', _, _, put⟩ := selective_lent look
    obtain ⟨_, wrote, changed⟩ := put r' counted' (answer_packed respond).1
    rw [some', wrote]; exact .received changed
  | selectiveFeedback => exact pairs_attend does
  | hpccData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, busy, receives, _, _, rfl, ⟨_, _, _, _, all⟩, rfl, _⟩ := does
    exact .starts (.settles (free_empty busy ▸ hpcc_readies receives) rfl .refl) all.rouses.board rfl rfl
  | hpccFeedback => exact pairs_attend does.2
  | pause => exact pause_attends gates remote phase does
  | credit => exact credit_attends does
  | notice =>
    obtain ⟨_, i, _, _, _, c, ms, _, _, _, _, all, rfl, _⟩ := does
    let first : Plan HostArm.Kept := { rest := input.privateState.rest, wake := input.privateState.wake, waiting := input.privateState.waiting
                                       join := ⟨false, [], [], [], input.serviceQueue⟩, ops := [] }
    exact Attends.starts (first := first) (b := boardAfter input first i) (.calm id id rfl rfl rfl rfl .refl) all.rouses.board rfl rfl

/-- An immediate or delayed ACK wakes an idle port. Without an ACK
    nothing joins the queue and the wake bit is unchanged. -/
private theorem ack_attends {next sourced next' sourced' nodes flow label reply wake o token due}
    (issue : IssuesAck a.target nodes flow (HostArm.occupied input) input.privateState.wake next sourced label reply next' sourced' wake o)
    (bit : plan.wake = wake) (ops : plan.ops = ackOps a o token due)
    (net' : plan.rest.net = input.privateState.rest.net) (link : plan.rest.state.pfc = input.privateState.rest.state.pfc)
    (quiet : o = none → plan.join.queue = input.serviceQueue ∧ plan.waiting = input.privateState.waiting)
    (alike : NoneNew input.privateState.rest.state.roce_selective plan.rest.state.roce_selective
      input.privateState.rest.state.generators.val plan.rest.state.generators.val) : Attends a input plan := by
  cases o with
  | none =>
    have unchanged := bit.trans (issue.fields.1 rfl).2
    exact .calm (unchanged.symm.trans ·) (unchanged.symm.trans ·) net' link (quiet rfl).1 (quiet rfl).2 alike
  | some ack =>
    obtain ⟨fields, ready⟩ := issue.fields.2 ack rfl
    refine .claims (fun idle _ => ?_) fun on => ?_
    · rw [bit, ready, fields.port]
      simp [FalconProof.wakes, HostArm.occupied, idle]
    · refine (Bool.or_eq_true_iff.mp ((bit.trans ready).symm.trans on)).imp_right fun sent => ?_
      rw [ops, ackOps]
      exact ⟨⟨a.target, .TxReady, ack.packet.id, a.key.time_ns⟩,
        List.mem_append_left _ (by simp [ackWake, HostArm.wakes, sent]), rfl⟩

theorem falcon_arrivals_attend {label nodes spray}
    (does : falconAnswers content carried label nodes spray .host input a plan timer) : Attends a input plan := by
  rcases does with data | reply
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, o, i, _, _, _, _, _, _, _, _, _,
      issue, _, rfl, ⟨_, _, _, _, all⟩, rfl, _⟩ := data
    refine .starts ?_ all.rouses.board rfl rfl
    exact ack_attends issue rfl rfl rfl rfl (by rintro rfl; exact ⟨rfl, rfl⟩) .refl
  · obtain ⟨_, _, i, _, _, _, _, _, _, _, _, _, _, _, _, _, placed, asked, rfl, follows, rfl, _⟩ := reply
    obtain ⟨_, _, _, _, _, _, rfl⟩ := placed
    exact .starts (.asks rfl asked (fun p is => token_sent p is) rfl rfl)
      (b := boardAfter input _ i) (follows_attend follows) rfl rfl

theorem falcon_ack_attends {image : SimulationImage Rows}
    (does : falconAck image .host input a plan) : Attends a input plan := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, o, _, _, _, _, issue, rfl, rfl⟩, rfl⟩ := does
  exact ack_attends issue issue.wake.symm rfl rfl rfl (by rintro rfl; exact ⟨rfl, rfl⟩) .refl

/-- **A packet from a link**, in a run with Swift. -/
theorem swift_replies_attend {slot : Nat} {label nodes spray} (now : OccursAt net slot input.privateState.rest) (gates : Gates input.privateState.rest.state.pfc) (remote : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (does : swiftReplies content carried (falconAnswers content carried label nodes spray) .host input a plan timer) : Attends a input plan := by
  obtain ⟨packet, _, does⟩ := does
  have data : swiftDataReplies content .host input a plan timer → Attends a input plan := fun does => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, busy, run, rfl, _⟩ := does
    refine Attends.more (plan := HostArm.settles input a _ _ _ (ends := some .Delivered)) (.settles ?_ ?_ ?_) _
    · exact free_empty busy ▸ swift_readies run
    · rfl
    · exact .refl
  have rest : hostReplies false content carried .host input a plan timer → Attends a input plan := replies_attend now gates remote phase
  cases kind : packet.kind <;> rw [kind] at does <;> first | exact data does | exact pairs_attend does | exact rest does | exact falcon_arrivals_attend does

/-- **A pacing timer that is not one of a queue pair**, in a run with Swift. -/
theorem swift_paces_attends {image : SimulationImage Rows} {timed : Nat → Option Content} {slot : Nat} (now : OccursAt net slot input.privateState.rest)
    (staffed : Staffed net) (does : SwiftPaces image timed .host input a plan) : Attends a input plan := by
  obtain ⟨own, b, mark, does, rfl⟩ := does
  cases does with
  | sender does => exact paces_attends now staffed ⟨own, b, mark, does, rfl⟩
  | drain _ _ does =>
    obtain ⟨_, _, _, _, due, _, _, _, _, _, rfl⟩ := does
    have quiet : (drainOps a.target a.payload due).any waking = false := by cases due <;> rfl
    refine .calm (fun off => (Bool.or_eq_false_iff.mp off).1) (fun on => ?_) rfl rfl rfl rfl .refl
    change (input.privateState.wake || (drainOps a.target a.payload due).any waking) = true at on
    simpa [quiet] using on

/-! ## The whole call -/

/-- **The call loses no sender.** `quiet`: if the port is idle after the call and has no token, then the card takes nobody. Before the call this held
    too. `rings`: if the port has a token after the call, then it had it before and this event is not the token, or the call sends one. -/
structure CallAttends (a : Raw) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop where
  quiet : res.nextState.committedService = [] → res.nextState.privateState.wake = false →
    Attended res.nextState.privateState.rest.net res.nextState.privateState.rest.state.generators.val (waitingOf res.nextState.privateState.rest.state.pfc) →
    input.privateState.waiting.length = input.serviceQueue.length →
    (input.committedService = [] → input.privateState.wake = false →
      takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting = none) →
    takes res.nextState.privateState.rest.net res.nextState.privateState.rest.state res.nextState.privateState.waiting = none
  rings : res.nextState.privateState.wake = true → input.privateState.wake = true ∧ a.kind ≠ .TxReady ∨
    ∃ c ∈ res.children, c.kind = .txReady ∧ c.target = a.target.val

variable {res : TransitionResult Rows .host} {mark : Bool}

theorem Attends.call {seq : Nat} (one : Attends a input plan) (does : Follows input a mark seq plan res timer) (kind : a.kind ≠ .TxReady)
    (own : ∀ c ∈ res.children, c.kind = .txReady → c.target = a.target.val) : CallAttends a input res := by
  obtain ⟨state, sends, _⟩ := does
  refine ⟨?_, ?_⟩
  · rw [state]
    intro idle off seats even before
    obtain ⟨was, _, rest⟩ := one.quiet idle off even
    exact rest _ rfl .refl seats (before idle was)
  · rw [state]
    intro on
    refine (one.rings on).imp (⟨·, kind⟩) fun ⟨o, mem, is⟩ => ?_
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
    have child : (emits a seq plan.ops)[i]'(by simpa [emits] using inside) ∈ res.children := by rw [sends]; exact List.getElem_mem _
    have kind' : ((emits a seq plan.ops)[i]'(by simpa [emits] using inside)).kind = .txReady := by simp [emits, is, EventProof.kind]
    exact ⟨_, child, kind', own _ child kind'⟩

/-- A wake-up that a plan sends goes to the host itself. -/
theorem ready_home {R} {image : SimulationImage (family R)} {n : NodeDescriptor} {from' to' : Nat} {q : List Nat} {busy : Option Nat} {marks : List Nat} {j : Join} {rows : List Recorded}
    {seq : Nat} {ops : List scalar.ChildEmission} (joins : Model.Joins image n a mark from' to' q busy marks j rows) (wires : rows.map Recorded.wire = emits a seq ops) :
    ∀ c ∈ emits a seq ops, c.kind = .txReady → c.target = a.target.val := by
  rw [← wires]
  intro c mem is
  obtain ⟨r, inside, rfl⟩ := List.mem_map.mp mem
  rcases joins.children r inside with here | away
  · exact congrArg UScalar.val here.1
  · have : EventProof.kind r.event.kind = .txReady := is
    rw [away.kind] at this; cases this

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id slot : Nat} {h : model.TransitionHandler} {seq : U64}
  {rows : List Recorded} {req : Option scalar.SupersededTimer}

/-- **The timer of a queue pair** asks the card at its end. -/
private theorem ring_attends {step : Alarm.Step (Role HostArm.Kept)}
    (outcome : ∀ rest ops token, step .host input a rest ops token →
      rest = input.privateState.rest ∨ token = tokenAt input rest)
    (call : Alarm.Alarms r.image step h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) : CallAttends a input res := by
  obtain ⟨_, _, kinds, _, _, _, _, _, _, rest, ops, token, _, _, does, _, _, _, _, rfl⟩ := call
  have kind : a.kind ≠ .TxReady := by rcases kinds with is | is <;> rw [is] <;> simp
  refine ⟨fun idle off seats even before => ?_, fun on => ?_⟩
  · obtain ⟨was, none'⟩ : input.privateState.wake = false ∧ token = none := by
      simpa only [Alarm.rung, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using off
    rcases outcome _ _ _ does with same | asked
    · subst rest; exact before idle was
    · exact no_token (input := input) idle was even (asked.symm.trans none') rfl .refl seats
  · refine (Bool.or_eq_true_iff.mp on).imp (⟨·, kind⟩) fun some' => ?_
    obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.mp some'
    exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl⟩

theorem alarms_attend {qp : Qp} {flowOf : Raw → Nat}
    (call : Alarm.Alarms r.image (Renews flowOf qp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) : CallAttends a input res := by
  refine ring_attends ?_ call
  rintro rest ops token ⟨_, _, _, _, out, _, _, _, _, _, how⟩
  cases out with
  | none => exact .inl how.1
  | some _ => exact .inr how.2.2

theorem falcon_rings_attend
    (call : FalconRings r.image h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    CallAttends a input res := by
  refine ring_attends (step := falconRings (HostArm.tokenFlow r.image)) ?_ call
  rintro rest ops token ⟨_, _, _, _, _, out, _, _, _, _, _, _, _, how⟩
  cases out with
  | none => exact .inl how.1
  | some _ => exact .inr how.2.2.1

/-- **A wake-up of the transmitter.** A sender has its turn, or a packet of the queue leaves, or the card takes nobody. -/
theorem wakes_attend {net : image.SimulationImage} {write} (writes : HeaderWrites write) (now : OccursAt net slot input.privateState.rest)
    (old : HostStands net input.privateState.rest)
    (call : Wakes r.image write (pathsOf r.values.chosen) (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    CallAttends a input res := by
  rcases call with ⟨_, call⟩ | ⟨queue, call⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, turn, _⟩ := turns_of writes now (fun at' => old.senders.waits at') call
    exact ⟨fun idle => by (rw [turn.state.2] at idle; cases idle), fun on => by (rw [turn.state.2] at on; cases on)⟩
  · have kind := serves_ready call
    rcases sends_of now (fun p is => queue ⟨p, is⟩) call with ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, state, _⟩, _⟩ | rests
    · exact ⟨fun idle => by (rw [state] at idle; cases idle), fun on => by (rw [state] at on; cases on)⟩
    · cases rests with
      | wake _ none' dozes => exact ⟨fun _ _ _ _ _ => by rw [dozes.1]; exact none', fun on => by (rw [dozes.1] at on; cases on)⟩
      | sent is | stale is | delivered is | preloaded is => rw [kind] at is; cases is

/-- **The end of a service.** The host asks its card. -/
theorem completes_attend (call : Completes r.image (ports finishing) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    CallAttends a input res := by
  have kind : a.kind ≠ .TxReady := by obtain ⟨_, _, _, _, _, _, _, is, _⟩ := call; rw [is]; simp
  have ends : ServiceEnds a seq input (if (takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting).isSome
      then some a.payload.val else none) input.privateState.rest res := ends_host call
  obtain ⟨next, asked, state, sends, _⟩ := (ServiceEnds.one (completes_host call)).mp ends
  refine ⟨fun _ off _ _ _ => ?_, fun on => ?_⟩
  · rw [state] at off ⊢
    change takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting = none
    by_contra some'
    rw [ite_eq_left (Option.isSome_iff_ne_none.mpr some')] at asked
    obtain ⟨p, rfl, _⟩ := Option.map_eq_some_iff.mp asked
    cases was : input.privateState.wake <;> simp [Model.completed, was] at off
  · rw [state] at on
    cases was : input.privateState.wake with
    | true => exact .inl ⟨rfl, kind⟩
    | false =>
      have some' : next.isSome = true := by simpa [Model.completed, was] using on
      exact .inr ⟨_, by rw [sends, was, some']; exact List.mem_singleton.mpr rfl, rfl, rfl⟩

/-- **Each call of a host**, in a run without Swift, loses no sender. -/
theorem host_attends (now : OccursAt r.net slot input.privateState.rest) (staffed : Staffed r.net) (heeds : Heeds r a input.privateState.rest)
    (old : HostStands r.net input.privateState.rest) (even : input.privateState.waiting.length = input.serviceQueue.length)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) : CallAttends a input res := by
  have ready : Wakes r.image (fun _ d => d) (pathsOf r.values.chosen) r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      CallAttends a input res := fun call => wakes_attend unwritten now old (by rw [writing_none]; exact call)
  cases h with
  | HostTxReady | SwitchTxReady => exact ready call
  | HostTxComplete | SwitchTxComplete => exact completes_attend call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    have does := queued_follows call
    exact (injects_attends even call.does).call does call.ready (does.sends ▸ ready_home call.joins call.wires)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact alarms_attend call
    · have does := queued_follows call
      exact (expiry_attends now.occurs call.does).call does call.ready (does.sends ▸ ready_home call.joins call.wires)
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    have does := answered_follows call
    exact (replies_attend now old.gates call.remote (heeds.phase' call.remote) call.does).call does (by rw [call.remote]; simp) (does.sends ▸ ready_home call.joins call.wires)
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩⟩
    · obtain ⟨_, r0, ⟨p, q, busy, marks, _, _, plan, call⟩, rfl, _, _⟩ := call
      have does := queued_follows call
      obtain ⟨_, _, turn⟩ := call.does
      exact (departure_attends now.occurs turn).call (timer := Model.retired _) ⟨does.state, does.sends, rfl⟩ call.ready (does.sends ▸ ready_home call.joins call.wires)
    · exact alarms_attend call
    · have does := queued_follows call
      exact (paces_attends now staffed call.does).call does call.ready (does.sends ▸ ready_home call.joins call.wires)
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

/-- **Each call of a host**, in a run with Swift, loses no sender. -/
theorem swift_attends (now : OccursAt r.net slot input.privateState.rest) (staffed : Staffed r.net) (heeds : Heeds r a input.privateState.rest)
    (old : HostStands r.net input.privateState.rest) (even : input.privateState.waiting.length = input.serviceQueue.length)
    (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) : CallAttends a input res := by
  cases h with
  | HostTxReady => exact wakes_attend stamped_writes now old call
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, (⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩)⟩
    · exact falcon_rings_attend call
    · exact alarms_attend call
    · have does := queued_follows call
      exact (expiry_attends now.occurs call.does).call does call.ready (does.sends ▸ ready_home call.joins call.wires)
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    have does := answered_follows call
    exact (swift_replies_attend now old.gates call.remote (heeds.phase' call.remote) call.does).call does (by rw [call.remote]; simp) (does.sends ▸ ready_home call.joins call.wires)
  | HostPacingTimer =>
    rcases call with ⟨_, call⟩ | ⟨_, ⟨_, (⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩)⟩ |
      ⟨_, (⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩)⟩⟩
    · obtain ⟨_, r0, ⟨p, q, busy, marks, _, _, plan, call⟩, rfl, _, _⟩ := call
      have does := queued_follows call
      obtain ⟨_, _, turn⟩ := call.does
      exact (departure_attends now.occurs turn).call (timer := Model.retired _) ⟨does.state, does.sends, rfl⟩ call.ready (does.sends ▸ ready_home call.joins call.wires)
    · exact falcon_rings_attend call
    · have does := queued_follows call
      exact (falcon_ack_attends call.does).call does call.ready (does.sends ▸ ready_home call.joins call.wires)
    · exact alarms_attend call
    · have does := queued_follows call
      exact (swift_paces_attends now staffed call.does).call does call.ready (does.sends ▸ ready_home call.joins call.wires)
  | SwitchTxReady => exact host_attends (h := .SwitchTxReady) now staffed heeds old even call
  | HostTxComplete => exact host_attends (h := .HostTxComplete) now staffed heeds old even call
  | SwitchTxComplete => exact host_attends (h := .SwitchTxComplete) now staffed heeds old even call
  | HostPacketArrival => exact host_attends (h := .HostPacketArrival) now staffed heeds old even call
  | SwitchRemoteArrival => exact host_attends (h := .SwitchRemoteArrival) now staffed heeds old even call

end

end

end DispatchProof.OnSpec

/-! ## The states of a run -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof FelProof.Live RustTime

/-- **The state of the machine after the first `k` events of the run.** -/
def stateAfter {S : StateFamily} (image : SimulationImage S) (before : MachineState S) (frames : List (Frame S)) (k : Nat) : MachineState S :=
  (frames.take k).foldl (fun s f => materializeScalarResult image f.node f.parent f.result s) before

section
variable {H M A : Type} {S : StateFamily} {c : Containers H M A} {image : SimulationImage S} {body : Body S}
  {cut : Option Nat} {q last : Queue H M} {before after : MachineState S} {frames : List (Frame S)}

/-- **What holds of an LP before each of its steps and at the end of the run holds at the start**, because the state of an LP stays until its
    next step. -/
theorem Loop.stays (loop : Loop c image body cut q before frames last after) (Q : ∀ n : NodeDescriptor, RoleState S n.kind → Prop)
    (inputs : ∀ f ∈ frames, Q f.node f.input) (final : ∀ n ∈ image.nodes, Q n (after.localState n)) : ∀ n ∈ image.nodes, Q n (before.localState n) := by
  induction loop with
  | stop => exact final
  | @next s before a popped b f mid out frames last after dispatch _ _ _ ih =>
    intro n mem
    by_cases same : n = f.node
    · subst same; rw [← dispatch.call.input]; exact inputs f List.mem_cons_self
    · have := ih (fun g mem => inputs g (List.mem_cons_of_mem _ mem)) final n mem
      rwa [show (commit image before b f).localState n = before.localState n by simp [commit, materializeScalarResult, same]] at this

/-- **What each step keeps holds in each state of the run.** `Q` is a fact about one LP that each step finds. -/
theorem Loop.states (laws : Laws image body) (loop : Loop c image body cut q before frames last after) (initial : Represents c image q before)
    (J : MachineState S → Prop) (Q : ∀ n : NodeDescriptor, RoleState S n.kind → Prop) (inputs : ∀ f ∈ frames, Q f.node f.input)
    (final : ∀ n ∈ image.nodes, Q n (after.localState n)) (start : J before)
    (step : ∀ f ∈ frames, ∀ s, J s → f.node ∈ image.nodes → f.parent ∈ s.pending → f.input = s.localState f.node →
      Q f.node f.result.nextState → J (materializeScalarResult image f.node f.parent f.result s)) :
    ∀ k, J (stateAfter image before frames k) := by
  induction loop with
  | stop => intro k; simpa [stateAfter] using start
  | @next s before a popped b f mid out frames last after dispatch retire insert rest ih =>
    have ⟨once, model⟩ := iteration (c := c) laws initial dispatch retire insert
    have moved : commit image before b f = materializeScalarResult image f.node f.parent f.result before := committed dispatch.call
    have next : Q f.node f.result.nextState := by
      have := rest.stays Q (fun g mem => inputs g (List.mem_cons_of_mem _ mem)) final f.node dispatch.call.member
      rwa [show (commit image before b f).localState f.node = f.result.nextState by simp [commit, materializeScalarResult]] at this
    have here := step f List.mem_cons_self before start dispatch.call.member once.1.1.1 dispatch.call.input next
    intro k
    cases k with
    | zero => exact start
    | succ k =>
      have := ih model (fun g mem => inputs g (List.mem_cons_of_mem _ mem)) final (moved ▸ here) (fun g mem => step g (List.mem_cons_of_mem _ mem)) k
      rwa [moved] at this

end

namespace OnSpec

open Aeneas Aeneas.Std Result EventProof
open Model Completion SwitchArm HostArm Assembly
open Start (Approved SwiftApproved Driven)

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- The senders that wait at the card stand there, and the queue of the host has one entry for each packet. -/
def Seated : (n : NodeDescriptor) → RoleState Rows n.kind → Prop
  | ⟨_, .host, _⟩, s => Attended s.privateState.rest.net s.privateState.rest.state.generators.val (waitingOf s.privateState.rest.state.pfc) ∧
      s.privateState.waiting.length = s.serviceQueue.length
  | ⟨_, .switch, _⟩, _ => True

theorem seated {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) : ∀ n ∈ r.image.nodes, Seated n (s.localState n) := by
  rintro ⟨id, kind, slot⟩ mem
  cases kind with
  | switch => trivial
  | host =>
    have now := occurs sync mem
    refine ⟨by have := now.attended; rwa [← now.occurs.image] at this, ?_⟩
    obtain ⟨arena, _⟩ := sync
    have row := arena _ mem
    change (((hostStorage r.values.sent).rows x .host).map (decode ((hostStorage r.values.sent).table x)))[slot]? = _ at row
    obtain ⟨R, _, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ row)
    rw [← eq]
    exact List.length_map ..

/-- `CallAttends` at a host. -/
def Attending : (n : NodeDescriptor) → event.Event → RoleState Rows n.kind → TransitionResult Rows n.kind → Prop
  | ⟨_, .host, _⟩, a, s, res => CallAttends a s res
  | ⟨_, .switch, _⟩, _, _, _ => True

/-- **No host waits for ever.** `quiet`: a host without a packet in service and without a token has nobody that its card takes. `token`: the
    token of a host waits in the queue of events. -/
structure Served (image : SimulationImage Rows) (s : MachineState Rows) (id slot : Nat) : Prop where
  quiet : let h := s.localState ⟨id, .host, slot⟩
    h.committedService = [] → h.privateState.wake = false → takes h.privateState.rest.net h.privateState.rest.state h.privateState.waiting = none
  token : (s.localState ⟨id, .host, slot⟩).privateState.wake = true → ∃ b ∈ s.pending, b.kind = .txReady ∧ b.target = id

/-- **Each step keeps it**, at the host of the event and at every other host. -/
theorem served_step {image : SimulationImage Rows} (ids : UniqueNodeIds image) {s : MachineState Rows} {n : NodeDescriptor} {a : Raw} {mark : Bool}
    {res : TransitionResult Rows n.kind} (member : n ∈ image.nodes) (home : n.id = a.target.val) (seats : Seated n res.nextState)
    (even : Seated n (s.localState n))
    (attends : Attending n a (s.localState n) res)
    (old : ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ image.nodes → Served image s id slot) :
    ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ image.nodes → Served image (materializeScalarResult image n (wire a mark) res s) id slot := by
  -- The token of a host stays until its event.
  have stays : ∀ b ∈ s.pending, b.kind = .txReady → b ≠ wire a mark → b ∈ (materializeScalarResult image n (wire a mark) res s).pending := by
    intro b mem kind ne
    refine (mem_insertEvents_iff ..).mpr (.inr ?_)
    have there := (List.mem_erase_of_ne ne).mpr mem
    unfold dispatchResidue eraseDispatched
    cases gone : cancelledTimer (wire a mark) res.supersededTimer s.pending with
    | none => exact there
    | some stale =>
      obtain ⟨_, timer, _, carries⟩ := cancelledTimer_spec gone
      exact (List.mem_erase_of_ne fun eq => by have := (congrArg Event.kind eq).trans carries.2.2.1; rw [kind] at this; cases this).mpr there
  intro id slot mem
  by_cases same : (⟨id, .host, slot⟩ : NodeDescriptor) = n
  · subst same
    have call : CallAttends a (s.localState ⟨id, .host, slot⟩) res := attends
    have was := old id slot mem
    refine ⟨?_, ?_⟩
    · simp only [materializeScalarResult, _root_.dite_true]
      exact fun idle off => call.quiet idle off seats.1 even.2 was.quiet
    · simp only [materializeScalarResult, _root_.dite_true]
      intro on
      rcases call.rings on with ⟨on, kind⟩ | ⟨c, child, kind, target⟩
      · obtain ⟨b, inside, is, target⟩ := was.token on
        refine ⟨b, stays b inside is ?_, is, target⟩
        rintro rfl
        exact kind (kind_injective is)
      · exact ⟨c, (mem_insertEvents_iff ..).mpr (.inl child), kind, target.trans home.symm⟩
  · have away : (materializeScalarResult image n (wire a mark) res s).localState ⟨id, .host, slot⟩ = s.localState ⟨id, .host, slot⟩ := by
      simp [materializeScalarResult, same]
    have was := old id slot mem
    refine ⟨by rw [away]; exact was.quiet, by
      rw [away]
      intro on
      obtain ⟨b, inside, is, target⟩ := was.token on
      refine ⟨b, stays b inside is ?_, is, target⟩
      rintro rfl
      exact same (List.inj_on_of_nodup_map ids mem member (target.symm.trans home.symm))⟩

/-- **A port that is idle has nobody to serve**, in each state of the run: if no packet is in service at a host, then its card takes nobody, or a
    token of the host waits in the queue of events. `stands` is what the run keeps at its hosts (`stands_in`), and `attends` is what one call does. -/
theorem idle_port {B : model.TransitionHandler → Body Rows} (W : Walks r B) (ids : UniqueNodeIds r.image) {c : Containers HeapT M A} {d : Driver A Rust Y}
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)}
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after)
    (attends : ∀ {id slot a mark input res h seq rows req}, (⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ : Frame Rows) ∈ frames →
      OccursAt r.net slot input.privateState.rest → input.privateState.waiting.length = input.serviceQueue.length →
      B h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res → CallAttends a input res)
    (start : ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes → Served r.image before id slot) (k : Nat) :
    ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes →
      let s := stateAfter r.image before frames k
      let h := s.localState ⟨id, .host, slot⟩
      h.committedService = [] → takes h.privateState.rest.net h.privateState.rest.state h.privateState.waiting = none ∨
        ∃ b ∈ s.pending, b.kind = .txReady ∧ b.target = id := by
  have inputs : ∀ f ∈ frames, f.node ∈ r.image.nodes → Seated f.node f.input := by
    intro f mem member
    obtain ⟨_, _, sync, _, eq⟩ := run.shown f mem
    rw [eq]; exact seated sync _ member
  have members : ∀ f ∈ frames, f.node ∈ r.image.nodes := fun f mem => (run.loop.called f mem).1
  have all := run.loop.states run.protocol.laws run.start (fun s => ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes → Served r.image s id slot)
    Seated (fun f mem => inputs f mem (members f mem)) (seated run.synced) start ?_ k
  · intro id slot mem s h idle
    have here := all id slot mem
    cases wake : h.privateState.wake with
    | false => exact .inl (here.quiet idle wake)
    | true => exact .inr (here.token wake)
  · intro f mem s old member live eq next
    obtain ⟨_, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
    have even := inputs f mem member
    obtain ⟨_, _, sync, _, shown⟩ := run.shown f mem
    obtain ⟨n, e, input, res⟩ := f
    simp only at parent eq even next called member shown
    subst parent
    have home : n.id = a.target.val := (W.owner called)
    refine served_step ids member home next (eq ▸ even) ?_ old
    rw [← eq]
    rcases n with ⟨id, _ | _, slot⟩
    · exact attends mem (shown ▸ occurs sync member) even.2 called
    · trivial

end

variable {HeapT M A Y : Type} [Ord M] {HPCC SPRAY TRIM : Bool} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides}
  {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} {q last : Queue HeapT M}
  {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}

/-! ## The start of a run -/

/-- The queue of a host as its card reads it at the start of the run. -/
def queued (im : image.SimulationImage) (s : image.HostState) : List Seen :=
  s.queue.contents.map fun p => ((Start.imported im).find? fun d => d.id.val = p.val).map fun d => (none, { d with ecn_marked := false })

/-- **No host of the image waits for ever.** No token is pending at the start (`validate.placement`), and the card of a host without a packet in
    service takes nobody (`validate_card`). It is a finite check over the tables of the image. -/
def Unhindered (im : image.SimulationImage) : Prop :=
  ∀ s ∈ im.host_states.val, s.tx_ready_pending = false ∧ (s.in_service = none → takes im s (queued im s) = none)

omit [Ord M] in
theorem served_start {r : Setting HeapT M A Y} {s : MachineState Rows} (first : Unhindered im) (start : Start.Starts im mode x)
    (sync : Synced r.image r.shape x s) :
    ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ r.image.nodes → Served r.image s id slot := by
  intro id slot mem
  obtain ⟨arena, _⟩ := sync
  have at' := arena _ mem
  change (((hostStorage r.values.sent).rows x .host).map (decode ((hostStorage r.values.sent).table x)))[slot]? = _ at at'
  obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  change (hosts r.values.sent x)[slot]? = _ at row
  unfold hosts at row
  rw [List.getElem?_mapIdx] at row
  obtain ⟨h, host, rfl⟩ := Option.map_eq_some_iff.mp row
  have fits := (List.forall₂_iff_get.mp start.hosts).1
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp host
  have copy := (List.forall₂_iff_get.mp start.hosts).2 slot (fits ▸ inside) inside
  simp only [List.get_eq_getElem] at copy
  obtain ⟨calm, free⟩ := first _ (List.getElem_mem (fits ▸ inside))
  refine ⟨?_, ?_⟩
  · rw [← eq]
    intro _ idle _
    have table : ∀ p, (packets x p).map resident = ((Start.imported im).find? fun d => d.id.val = p).map fun d => ⟨d.ecn_marked, none, { d with ecn_marked := false }⟩ := by
      intro p
      change (Start.packets x p).map resident = _
      rw [start.table]
      unfold Start.initial
      rw [Option.map_map]; rfl
    have seen : (((HostArm.states x.hosts)[slot].queue.contents.map (·.val)).map fun p => ((packets x p).map resident).map Resident.seen) = queued im (HostArm.states x.hosts)[slot] := by
      unfold queued
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      change ((packets x p.val).map resident).map Resident.seen = _
      rw [table, Option.map_map]; rfl
    have service : (HostArm.states x.hosts)[slot].in_service = none := by
      change ((HostArm.states x.hosts)[slot].in_service.map (·.val)).toList = [] at idle
      cases is : (HostArm.states x.hosts)[slot].in_service with
      | none => rfl
      | some _ => rw [is] at idle; cases idle
    change takes x.image (erase (HostArm.states x.hosts)[slot]) (((HostArm.states x.hosts)[slot].queue.contents.map (·.val)).map fun p => ((packets x p).map resident).map Resident.seen) = none
    have same' : queued im (HostArm.states x.hosts)[slot] = queued im (im.host_states.val[slot]'(fits ▸ inside)) := by unfold queued; rw [copy.2]
    rw [takes_erase, seen, start.image, same']
    refine Eq.trans ?_ (free ?_)
    · rw [copy.1]; rfl
    · rw [copy.1] at service; exact service
  · rw [← eq]
    intro on
    change (HostArm.states x.hosts)[slot].tx_ready_pending = true at on
    rw [copy.1] at on
    exact absurd on (by rw [calm]; simp)

/-- **A port that is idle has nobody to serve**, in a run without Swift. -/
theorem shipped_idle (p : Approved HPCC SPRAY im) (first : HostsStart im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (o : Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after)
    (served : let image := (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image
      ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ image.nodes → Served image before id slot) (k : Nat) :
    let image := (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image
    ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ image.nodes →
      let s := stateAfter image before frames k
      let h := s.localState ⟨id, .host, slot⟩
      h.committedService = [] → takes h.privateState.rest.net h.privateState.rest.state h.privateState.waiting = none ∨
        ∃ b ∈ s.pending, b.kind = .txReady ∧ b.target = id := by
  have inner := p.toScreened.decoding start o
  have machine := Start.Passed.machine (l := (Start.first HPCC SPRAY TRIM c d sides im x log)) (p.toScreened.passed start o) start inner Start.first_whole
  refine idle_port (r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting) (walks _) machine.ids run (fun mem now even call => ?_) served k
  obtain ⟨stands, heeds⟩ := shipped_stands p first start init o run mem
  exact host_attends now first.stages.staffed heeds stands even call

/-- **A port that is idle has nobody to serve**, in a run with Swift. -/
theorem swift_idle (p : SwiftApproved SPRAY im) (first : HostsStart im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false SPRAY TRIM c d sides im x log).setting.image}
    (init : InitialMachine (Start.first false SPRAY TRIM c d sides im x log).setting.image before)
    (o : Driven (Start.first false SPRAY TRIM c d sides im x log).setting t)
    (run : let r := (Start.first false SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after)
    (served : let image := (Start.first false SPRAY TRIM c d sides im x log).setting.image
      ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ image.nodes → Served image before id slot) (k : Nat) :
    let image := (Start.first false SPRAY TRIM c d sides im x log).setting.image
    ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ image.nodes →
      let s := stateAfter image before frames k
      let h := s.localState ⟨id, .host, slot⟩
      h.committedService = [] → takes h.privateState.rest.net h.privateState.rest.state h.privateState.waiting = none ∨
        ∃ b ∈ s.pending, b.kind = .txReady ∧ b.target = id := by
  have inner := p.toScreened.decoding start o
  have machine := Start.Passed.machine (l := (Start.first false SPRAY TRIM c d sides im x log)) (p.toScreened.passed start o) start inner Start.first_whole
  refine idle_port (r := (Start.first false SPRAY TRIM c d sides im x log).setting) (swift_walks _ p.sources) machine.ids run (fun mem now even call => ?_) served k
  obtain ⟨stands, heeds⟩ := swift_stands p first start init o run mem
  exact swift_attends now first.stages.staffed heeds stands even call

end OnSpec

namespace Accept

open Aeneas Aeneas.Std Result EventProof
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides}
  {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} {q last : Queue HeapT M}
  {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}

/-- **A port that is idle has nobody to serve**, after each step of a run without Swift from an accepted image: if no packet is in service at a
    host, then its card takes nobody, or a token of the host waits in the queue of events. -/
theorem accepted_idle {HPCC SPRAY TRIM : Bool} {last'} (accepted : Accepted HPCC SPRAY false TRIM im last')
    (unhindered : OnSpec.Unhindered im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (init : InitialMachine (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image before)
    (o : Start.Driven (Start.first HPCC SPRAY TRIM c d sides im x log).setting t)
    (run : let r := (Start.first HPCC SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) (k : Nat) :
    let image := (Start.first HPCC SPRAY TRIM c d sides im x log).setting.image
    ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ image.nodes →
      let s := stateAfter image before frames k
      let h := s.localState ⟨id, .host, slot⟩
      h.committedService = [] → takes h.privateState.rest.net h.privateState.rest.state h.privateState.waiting = none ∨
        ∃ b ∈ s.pending, b.kind = .txReady ∧ b.target = id := by
  exact OnSpec.shipped_idle accepted.premises.1 accepted.checked.toHostsStart start init o run (OnSpec.served_start unhindered start run.began) k

/-- **A port that is idle has nobody to serve**, after each step of a run with Swift from an accepted image. -/
theorem accepted_swift_idle {SPRAY TRIM : Bool} {last'} (accepted : Accepted false SPRAY true TRIM im last')
    (unhindered : OnSpec.Unhindered im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false SPRAY TRIM c d sides im x log).setting.image}
    (init : InitialMachine (Start.first false SPRAY TRIM c d sides im x log).setting.image before)
    (o : Start.Driven (Start.first false SPRAY TRIM c d sides im x log).setting t)
    (run : let r := (Start.first false SPRAY TRIM c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) (k : Nat) :
    let image := (Start.first false SPRAY TRIM c d sides im x log).setting.image
    ∀ id slot, (⟨id, .host, slot⟩ : NodeDescriptor) ∈ image.nodes →
      let s := stateAfter image before frames k
      let h := s.localState ⟨id, .host, slot⟩
      h.committedService = [] → takes h.privateState.rest.net h.privateState.rest.state h.privateState.waiting = none ∨
        ∃ b ∈ s.pending, b.kind = .txReady ∧ b.target = id := by
  obtain ⟨_, p⟩ := accepted.premises.1
  exact OnSpec.swift_idle p accepted.checked.toHostsStart start init o run (OnSpec.served_start unhindered start run.began) k

end Accept

/-- A card takes nobody if its queue is empty and nobody waits. -/
theorem HostArm.takes_nobody {net : RustTime.image.SimulationImage} {s : RustTime.image.HostState}
    (alone : ∀ k, (cardOf s.pfc).waiting k = ∅) : takes net s [] = none := by
  have first : firstOf net s.pfc [] = none := by unfold firstOf; cases s.pfc <;> rfl
  unfold takes
  rw [first]
  have empty : (cardOf s.pfc).ready s.generators.val.length (pausedOf s.pfc) none = ∅ := by
    ext p; simp [CardSpec.Card.ready, alone]
  change ((cardOf s.pfc).choose _ _ none).filter _ = none
  unfold CardSpec.Card.choose CardSpec.Card.first
  rw [empty, Finset.sort_empty]; rfl

/-- The premise on the image can be met: the ring of two hosts with selective recovery (`StageWitness.lean`) meets it. -/
theorem Accept.StagesSelective.image_unhindered : OnSpec.Unhindered compiled := by
  intro s mem
  change s ∈ hosts at mem
  simp only [hosts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact ⟨rfl, fun _ => HostArm.takes_nobody (by decide)⟩

end DispatchProof
