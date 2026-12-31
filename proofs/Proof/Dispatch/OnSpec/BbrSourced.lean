import Proof.Dispatch.OnSpec.BbrService
import Proof.Dispatch.OnSpec.NsccSource

/-! # A packet of a source arrives, seen from a flow with BBR

The first packet of the flow is in the image. Its arrival at the host of the sender starts the flow. -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Nscc (hostFrame)
open Sizes

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {b : Book}
  {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g g' : image.FlowGeneratorState}
  {plan : Plan HostArm.Kept}

/-- What the call checks in the header of the first packet. -/
theorem first_header {node : event.NodeId} {now sourced sourced' : U64} {packet : image.PacketDescriptor} {header : image.TcpDataHeader}
    (run : scalar.tcp.initial node now packet header g sourced = ok (.Ok (), g', sourced')) :
    ∀ s, g.kind = .Tcp s → header.sequence = s.next_sequence ∧ header.sent_time_ns = now ∧ header.retransmission = false := by
  have all : Holds (scalar.tcp.initial node now packet header g sourced) fun res => res.1 = .Ok () →
      ∀ s, g.kind = .Tcp s → header.sequence = s.next_sequence ∧ header.sent_time_ns = now ∧ header.retransmission = false := by
    unfold scalar.tcp.initial
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | (intro _
         have was := ‹g.kind = _›
         intro s kind
         obtain rfl := image.FlowGeneratorKind.Tcp.inj (was.symm.trans kind)
         exact ⟨UScalar.eq_of_val_eq (by simpa using ‹¬(header.sequence != _) = true›), UScalar.eq_of_val_eq (by simpa using ‹¬(header.sent_time_ns != _) = true›),
           by simpa using ‹¬(header.retransmission = true)›⟩)
  exact all _ run rfl

/-- The first packet leaves before the call of BBR. -/
theorem Dormant.sent {a a' : BbrProof.Host.Rows} (d : Dormant a false) (board : a'.board = a.board) (row : a'.row = a.row)
    (next : a'.tcp.next_sequence.val = min a.tcp.mss_bytes.val a.tcp.total_bytes.val) (flight : a'.tcp.bytes_in_flight.val = a'.tcp.next_sequence.val)
    (shape : a'.tcp = { a.tcp with next_sequence := a'.tcp.next_sequence, bytes_in_flight := a'.tcp.bytes_in_flight, last_attempt := a'.tcp.last_attempt }) :
    Dormant a' true := by
  obtain ⟨o, timer, armed⟩ := d
  obtain ⟨gen, tcp, board', row', _, _, _⟩ := a
  obtain ⟨gen2, tcp2, board2, row2, _, _, _⟩ := a'
  simp only at board row next flight shape o timer armed
  subst board row
  generalize tcp2.next_sequence = n at next flight shape
  generalize tcp2.bytes_in_flight = f at flight shape
  generalize tcp2.last_attempt = l at shape
  subst shape
  exact ⟨⟨o.admitted, o.octets, o.memory, o.control, o.una, by simpa using next, flight, o.estimate, o.rto, o.good, o.empty, o.zero, o.first, o.store⟩, timer, armed⟩

theorem calm_source : ∀ op ∈ sourceWake input a, Calm p op := by
  intro op mem
  unfold sourceWake at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem; exact .other nofun
  · cases mem

theorem calm_arriving {node : event.NodeId} {next : Option (image.PacketDescriptor × U64)} {op : scalar.ChildEmission}
    (mem : op ∈ (Arrival.arriving node next).toList) : Calm p op := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  exact .other nofun

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

/-- The departure events of another flow have another packet. -/
theorem departures {src : BbrProof.Host.Source} {host host' : image.HostState} {pos : Usize} {r o : BbrProof.Host.Rows} {step : scalar.host.bbr.Step}
    {old live arrivals completed out} {timer : Option image.TcpTimerState} {ready : Option event.PayloadId}
    (boards : scores host.tcp_receivers = scores input.privateState.rest.state.tcp_receivers)
    (W : BbrCall.Went src host pos r old live arrivals completed step host' o out) (off : src.flow ≠ p.flow) :
    ∀ op ∈ TcpSend.issues a timer ready ++ step.departure.toList, Calm p op := by
  intro op mem
  refine (List.mem_append.mp mem).elim (calm_issues op) fun mem _ same => off ?_
  obtain ⟨eq, has⟩ := W.departs (Option.mem_toList.mp mem)
  rw [eq] at same
  exact c.position.alone.depart c.now (boards ▸ has) same

/-- An arrival from the event list is at the one source of the flow. -/
theorem home {t : DispatchProof.Tables run.d run.image} (machine : Machine run) (mapped : Mapped run t)
    (arrival' : a.kind = .PacketArrival) {time d} (brought : run.brings a = some (time, d)) (named : d.flow = p.flow) :
    (⟨id, .host, slot⟩ : NodeDescriptor) = p.source := by
  obtain ⟨_, _, _, first, at₀, own, _⟩ := c.position.slot
  exact c.step.source_host machine c.listed mapped c.position.member c.position.host first at₀ arrival' brought (named.trans own.symm)

/-- A sender without BBR has another flow. -/
theorem free {i : Nat} (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (free : ¬WithBbr (scores input.privateState.rest.state.tcp_receivers) g.flow) : g.flow ≠ p.flow := by
  intro own
  obtain ⟨home, _⟩ := c.loc.unique at' own
  obtain ⟨_, _, _, _, _, _, _, _, row, _⟩ := c.old.sender home
  exact free (own ▸ rowOf.on row)

/-- **A packet of a source arrives.** -/
theorem injects {t : DispatchProof.Tables run.d run.image} (machine : Machine run) (mapped : Mapped run t)
    (covers : AllFound input.privateState.rest) (arrival : a.kind = .PacketArrival)
    (does : Injects run.brings run.values.marks run.values.carried .host input a plan) (ops : ∀ op ∈ plan.ops, Arises u op) :
    MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  obtain ⟨time, d, born, came, does, rfl⟩ := does
  have other : d.flow ≠ p.flow → Else run p id slot a input := fun off => .source arrival fun _ d' came' => by
    cases came.symm.trans came'; exact off
  have options : ∀ time' d', some (time', d') ∈ input.privateState.waiting →
      (inject input a { d with ecn_marked := run.values.marks a } (run.values.carried a.payload.val a.target.val) born).rest.options d'.id.val =
        input.privateState.rest.options d'.id.val := by
    intro time' d' mem
    exact ite_eq_right (Falcon.before_arrival c.step (.inr (by change EventProof.kind a.kind = _; rw [arrival]; rfl)) mem)
  have named : ∀ {position : Usize} {g}, input.privateState.rest.finds d.flow (some position) →
      input.privateState.rest.state.generators.val[position.val]? = some g → g.flow = d.flow := fun found at' =>
    c.now.occurs.named found.choose_spec.1 found.choose_spec.2 at'
  cases does with
  | preloaded alone =>
    have off : d.flow ≠ p.flow := by
      intro flow
      obtain ⟨g, at', own⟩ := c.loc.has (c.home machine mapped arrival came flow)
      obtain ⟨x, has, run⟩ := alone
      refine covers _ (by unfold finder; rw [has]; rfl) p.place g at' ?_
      rw [own, ← show d.flow = _ from flow]
      change stage_index.HostStageIndex.first_generator x.index d.flow = _ at run
      unfold stage_index.HostStageIndex.first_generator at run
      obtain ⟨_, look, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; exact look
    refine c.beside (other off) (fun _ => .refl) (fun _ => .refl) rfl rfl options rfl (fun pkt mem => ?_)
      fun _ => calm_source
    obtain rfl : pkt = _ := by simpa using mem
    exact .foreign off
  | @constant position g g' nodes _ _ generators _ found _ at' _ step _ stored =>
    obtain ⟨_, kind, _⟩ := constant_due step
    have off : g.flow ≠ p.flow := c.transport at' (fun _ is => by cases is.symm.trans kind)
    refine c.beside (other (named found at' ▸ off)) (fun home => ?_) (fun _ => .refl) rfl rfl options rfl (fun pkt mem => ?_)
      fun _ op mem => (List.mem_append.mp mem).elim calm_arriving (calm_source op)
    · change Stays p _ generators.val; rw [stored]; exact .set (c.elsewhere at' off home)
    · obtain rfl : pkt = _ := by simpa using mem
      exact .foreign (named found at' ▸ off)
  | @tcp _ position g g1 g2 _ _ _ _ _ _ _ generators _ found _ _ free at' first _ _ prepares _ stored =>
    have off := c.free at' (named found at' ▸ free)
    refine c.beside (other (named found at' ▸ off)) (fun home => ?_) (fun _ => .refl) rfl rfl options rfl (fun pkt mem => ?_)
      fun _ => calm_issues
    · change Stays p _ generators.val; rw [stored]; exact .set (c.elsewhere at' off home)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .foreign (named found at' ▸ off)
      obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp mem
      exact .foreign (by rw [((TcpMade.prepared prepares).1.each i _ here).2.1]; exact named found at' ▸ off)
  | @sack _ position g g1 _ _ charged _ _ _ found _ _ free at' first _ charges steps =>
    have off := c.free at' (named found at' ▸ free)
    have here : charged.val[position.val]? = some g1 := by rw [charges, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
    obtain ⟨one', _⟩ := TcpCounts.initial (c.now.occurs.counted _ (List.mem_of_getElem? at')) first
    obtain ⟨_, _, _, _, _, _, B⟩ := TcpTimeout.first_window (fun k s at2 kind => by
      obtain rfl := Option.some.inj (at2.symm.trans here)
      have := (TcpCounts.counted_tcp kind).mp one'
      exact ⟨this.1.within, this.1.valid.mss⟩) steps
    obtain rfl := Option.some.inj (B.sender.symm.trans here)
    have aside := sack_aside (flow := p.flow) steps (by exact named found at' ▸ off)
    obtain ⟨_, _, _, _, _, mode, gens, rfl⟩ := B.frame
    refine c.beside (other (named found at' ▸ off)) (fun home => ?_) (fun _ => aside) rfl ?_ options rfl (fun pkt mem => ?_)
      fun _ => calm_issues
    · have wrote := gens.trans (by rw [charges, List.set_set])
      exact wrote ▸ .set (c.elsewhere at' off home)
    · exact (congrArg receiverSide mode).symm
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .foreign (named found at' ▸ off)
      exact .foreign (by rw [(B.each mem).1]; exact named found at' ▸ off)
  | @paced header position g g1 nodes v1 charged step host ready' found kind on at' first _ mine charges steps _ =>
    obtain ⟨s, r, o, out, kindS, gen, total, _, counted, flow, waits, W, _, _, gens⟩ :=
      paced_went at' first mine charges steps (c.now.occurs.counted _ (List.mem_of_getElem? at')) c.now.occurs.agreed
    by_cases own : d.flow = p.flow
    swap
    · have aside : Aside p.flow (scores input.privateState.rest.state.tcp_receivers) (scores host.tcp_receivers) := by
        have := start_aside (flow := p.flow) steps own
        exact this
      refine c.beside (other own) (fun home => ?_) (fun _ => aside) (by change host.stages = _; rw [W.left.frame]; rfl)
        (by exact (bbr_unheard _ _ _ _ _ steps).1) options rfl (fun pkt mem => ?_)
        fun _ => c.departures (by rfl) W (by exact own)
      · exact gens ▸ .set (c.elsewhere at' (flow ▸ own) home)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .foreign own
        exact .foreign (by rw [(W.each mem).1]; exact own)
    -- The first packet of the flow.
    obtain ⟨home, place, _⟩ := c.loc.unique at' (flow.trans own)
    have there := at'
    rw [place] at there
    obtain ⟨g₀, t₀, k, row, at₀, flow₀, kind₀, board, has, token, mss, all, phase⟩ := c.old.sender home
    cases there.symm.trans at₀
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindS.symm.trans kind₀)
    cases phase with
    | running _ at_ => exact absurd waits at_.sent
    | asleep ready seed key rtt gate =>
    obtain ⟨_, s', t', kindS', kindT, next, shape⟩ := first_charged first
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindS.symm.trans kindS')
    obtain ⟨_, kindS2, _, size⟩ := TcpCounts.started first
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindS.symm.trans kindS2)
    obtain ⟨sequence, sentAt, fresh⟩ := first_header first s kindS
    obtain ⟨own', row'⟩ := at_rows W.rows
    rw [show (srcOf a _ nodes).flow = p.flow from own] at own' row'
    obtain rfl := Option.some.inj (own'.symm.trans board)
    obtain rfl := Option.some.inj (row'.symm.trans has)
    have kindR := W.rows.kind
    rw [gen] at kindR
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindR.symm.trans kindT)
    have zero : s.next_sequence.val = 0 := ready.opens.nxt
    have una : s.highest_ack.val = 0 := ready.opens.una
    have flight := ((TcpCounts.counted_tcp kindT).mp counted).1.flight
    have una' : r.tcp.highest_ack = s.highest_ack := by rw [shape]
    rw [una', una, Nat.zero_add] at flight
    rw [zero, Nat.sub_zero] at size
    rw [zero, Nat.zero_add] at next
    have mss' : r.tcp.mss_bytes = s.mss_bytes := by rw [shape]
    have now := ready.sent (a' := r) rfl rfl (next.trans size) flight shape
    have turn := starts (p := p) (.inr rfl) (src := srcOf a { d with ecn_marked := run.values.marks a } nodes) (stages := input.privateState.rest.state.stages.val) (gens' := host.generators.val)
      (first := [{ d with ecn_marked := false }]) now token (mss' ▸ mss) (total ▸ all) seed key rtt c.step rfl own
      (c.step.owner.trans (congrArg NodeDescriptor.id home)) W.rows steps (fun e mem => ops e (List.mem_append_right _ (Option.mem_toList.mpr mem))) ?_
      (fun o' is => by rw [← place]; exact is) (fun off => gate off waits)
    swap
    · refine .cons ⟨own, rfl, ?_, header, kind, ?_, congrArg UScalar.val sentAt, fresh⟩ .nil
      · rw [mss', ← total]; exact size
      · rw [sequence]; exact zero
    have start : Queued p Book.asleep.awake (inject input a { d with ecn_marked := run.values.marks a } (run.values.carried a.payload.val a.target.val)
        ⟨host, input.privateState.rest.segments, step.plan.packets.val, [], TcpSend.issues a step.plan.timer _ ++ step.departure.toList⟩).rest.options
        input.privateState.waiting := c.old.queue.congr options
    have done := turn.progress (asks := TcpSend.issues a step.plan.timer ready' ++ step.departure.toList) (b := .asleep) (node := ⟨id, .host, slot⟩) (l := (input.serviceQueue, input.privateState.waiting))
      (w₀ := input.privateState.waiting) rfl home (fun _ => start) (fun _ => .rest)
    have untold : receiverSide host.tcp_receivers = receiverSide input.privateState.rest.state.tcp_receivers := (bbr_unheard _ _ _ _ _ steps).1
    have stages : host.stages = input.privateState.rest.state.stages := by rw [W.left.frame]; rfl
    rw [← stages] at done
    exact ⟨⟨_, fun _ => .first arrival came own, done⟩, c.old.receiver.congr untold, fun home => mode_same untold (c.mode home)⟩

end AtCall

end DispatchProof.OnSpec.Bbr
