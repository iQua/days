import Proof.Dispatch.TcpLedger
import Proof.Dispatch.TcpRoom
import Proof.Tcp.Expire
import Proof.Tcp.Retry

/-! # The TCP timeout on the shipped code

`host_tcp_timeout` looks for the first sender of the host whose timer is due,
shrinks its window, and sends its oldest unacknowledged segment again. If no
timer is due, the call changes nothing. `Proof/Tcp` proves the sender's step
(`expire`) and the plan (`prepare`). This file composes the two on the shipped
handler (`split`, `Due.repeats`) and says what the plan writes to the ledger
(`Repeats.aside`), with and without spraying. The arm is in `TcpTimeoutArm.lean`. -/

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick Arrival TcpSend
open TcpProof.Host (First Skipped fires LossResult Good Valid BatchResult attempts Retry loss expired)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- `host_state_mut` lends one host, and the write-back changes that host only. -/
theorem host_viewed {x : Rust} {node : image.NodeDescriptor} {h : image.HostState}
    {t : scalar.HostTables}
    {back : core.result.Result image.HostState scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.TransitionState.host_state_mut x node = ok (.Ok h, back)) :
    t.states.val[node.state_slot.val]? = some h ∧
      ∀ h', Rehosted x (back (.Ok h')) t node.state_slot.val h' := by
  unfold scalar.TransitionState.host_state_mut at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => simp at run
  | some p =>
  obtain ⟨h', i⟩ := p
  obtain ⟨hostAt, _, _, put⟩ := table_entry table read
  cases same run
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [at'] at hostAt put
  refine ⟨hostAt, fun h' => ?_⟩
  obtain ⟨states, eq, set⟩ := put h'
  exact ⟨states, by rw [← eq], set⟩

/-- The request of a timeout: repeat one segment and open no new window. -/
def again (sequence : U64) : scalar.tcp.Request :=
  { retry := some sequence, fill := false, reserved := false }

/-- **A due timer.** The sender `s` at `position` is the first of the host whose timer
    is due. It becomes `s'`, and `plan` repeats its oldest segment. `w` is the state
    between the plan and its installation. -/
structure Due (x w : Rust) (node : image.NodeDescriptor) (a : event.Event) (t : scalar.HostTables)
    (h : image.HostState) (position : Usize) (g g' : image.FlowGeneratorState)
    (hit : TcpProof.Host.Hit) (plan : scalar.TcpSendPlan) : Prop where
  before : ∀ j < position.val, ∀ g, h.generators.val[j]? = some g → fires a g = false
  sender : h.generators.val[position.val]? = some g
  due : fires a g = true
  shrinks : LossResult g node.id a hit g'
  plans : ∃ x1 transitions generators, Rehosted x x1 t node.state_slot.val { h with generators := generators } ∧
    generators.val = h.generators.val.set position.val g' ∧
    scalar.host.TransitionState.prepare_tcp_attempts { x1 with tcp_transitions := transitions } node hit.1
      a.key.time_ns (again hit.2.1) = ok (.Ok plan, w)
  found : scalar.tcp.expire h.generators.deref_mut.1 node.id a =
    ok (some hit, h.generators.deref_mut.1.set position g')

/-- **A due timer of a sender with a SACK row.** `sack_step` takes the expiry and gives the plan. `w` is the state between
    the plan and its installation. -/
structure SackDue (x w : Rust) (node : image.NodeDescriptor) (a : event.Event) (h : image.HostState)
    (flow : event.FlowId) (plan : scalar.TcpSendPlan) : Prop where
  found : scalar.sack.expired h a = ok (some flow)
  free : scalar.host.bbr.TransitionState.bbr_endpoint x node flow = ok (.Ok false)
  steps : ∃ step, scalar.sack.TransitionState.sack_step x node flow a.key.time_ns .Expiry = ok (.Ok step, w) ∧
    step.plan = plan

/-- The write-back of the host that was read changes nothing. -/
theorem back_same {x : Rust} {node : image.NodeDescriptor} {h : image.HostState} {t : scalar.HostTables} {y : Rust}
    (table : tableOf x.hosts = some t) (hostAt : t.states.val[node.state_slot.val]? = some h)
    (put : Rehosted x y t node.state_slot.val h) : y = x := by
  obtain ⟨states, eq, set⟩ := put
  rw [eq]
  have : states = t.states := by
    apply alloc.vec.Vec.ext
    obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp hostAt
    rw [set, ← at', List.set_getElem_self]
  rw [this, retable_self table]

/-- **`host_tcp_timeout` on the shipped code.** Either no timer is due and nothing
    changes, or one sender shrinks, plans and installs. If a sender with a SACK row has
    the due timer, then its scoreboard makes the plan, or BBR if the flow has a row of it. Without SACK rows in the host
    `scalar.sack.expired` finds none, and the first part is all. -/
theorem split {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : event.Event} {blank out : Children}
    {t : scalar.HostTables} (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (good : ∀ h, t.states.val[node.state_slot.val]? = some h → ∀ g ∈ h.generators.val, Good g)
    (run : scalar.host.timeout.TransitionState.host_tcp_timeout SPRAY x node a blank =
      ok (.Ok (), y, out)) :
    ∃ h, t.states.val[node.state_slot.val]? = some h ∧
      (scalar.sack.expired h a = ok none ∧
        ((∀ g ∈ h.generators.val, fires a g = false) ∧ y = x ∧ out = blank ∨
        ∃ w position g g' hit plan, Due x w node a t h position g g' hit plan ∧
          scalar.host.TransitionState.install_tcp_attempts SPRAY w node a plan blank =
            ok (.Ok (), y, out)) ∨
      (∃ w flow plan, SackDue x w node a h flow plan ∧
        scalar.host.TransitionState.install_tcp_attempts SPRAY w node a plan blank = ok (.Ok (), y, out)) ∨
      ∃ flow, scalar.sack.expired h a = ok (some flow) ∧ scalar.host.bbr.TransitionState.bbr_endpoint x node flow = ok (.Ok true) ∧
        scalar.host.bbr.TransitionState.host_bbr SPRAY x node a flow .Expiry blank = ok (.Ok (), y, out)) := by
  unfold scalar.host.timeout.TransitionState.host_tcp_timeout at run
  obtain ⟨⟨r, back⟩, borrow, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok h =>
  obtain ⟨hostAt, put⟩ := host_viewed whole table borrow
  refine ⟨h, hostAt, ?_⟩
  obtain ⟨o, asked, run⟩ := bound run
  cases o with
  | some flow =>
    right
    dsimp only at run
    rw [back_same table hostAt (put h)] at run
    obtain ⟨r, probe, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok hit =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases hit with
    | true => exact .inr ⟨flow, asked, probe, by simpa using run⟩
    | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r, w⟩, steps, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok step =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact .inl ⟨w, flow, step.plan, ⟨asked, probe, step, steps, rfl⟩, run⟩
  | none =>
  refine .inl ⟨asked, ?_⟩
  simp only [lift, bind_ok, uncurry] at run
  obtain ⟨⟨found, gs⟩, search, run⟩ := bound run
  obtain ⟨r, gs', expire, first⟩ := TcpProof.Host.expire h.generators.deref_mut.1 node.id a
    (fun g mem => good h hostAt g mem)
  have eq := same (search.symm.trans expire)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  cases found with
  | none =>
    obtain ⟨rfl, skipped⟩ := first
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    refine .inl ⟨fun g mem => ?_, ?_, rfl⟩
    · obtain ⟨j, fits, rfl⟩ := List.getElem_of_mem mem
      exact skipped j fits _ (List.getElem?_eq_getElem fits)
    · exact back_same table hostAt (put _)
  | some hit =>
    obtain ⟨position, g, g', skipped, sender, due, shrinks, rfl⟩ := first
    obtain ⟨flow, sequence, transition⟩ := hit
    simp only [uncurry] at run
    obtain ⟨full, _, run⟩ := bound run
    obtain ⟨transitions, _, run⟩ := bound run
    obtain ⟨⟨r, w⟩, plans, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok plan =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact .inr ⟨w, position, g, g', (flow, sequence, transition), plan,
      ⟨skipped, sender, due, shrinks, ⟨_, transitions, _, put _,
        by simp only [alloc.vec.Vec.deref_mut]; exact Slice.set_val_eq _ _ _, plans⟩, search⟩, run⟩

/-! ## The plan of a timeout -/

/-- **A sender whose timer is due has data in flight.** Its byte counter is the end of
    what it sent. The counters and the clock need no premise: the call returned, so
    they did not overflow (`roomy`). -/
structure Flying (s : image.TcpGenerator) (g : image.FlowGeneratorState) : Prop where
  bytes : g.bytes_emitted = s.next_sequence
  unacked : s.highest_ack.val < s.next_sequence.val

/-- The ledger's choice is the requested sequence number. -/
theorem chosen {L S : Type} {ops : tcp_ledger.Flows L S} {l : L} {flow : event.FlowId} {k : U64}
    {choice : Retry} (run : scalar.tcp.select ops l flow (some k) = ok (.Ok choice)) :
    ∃ n, choice = some (k, n) := by
  unfold scalar.tcp.select at run
  dsimp only at run
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | none => simp at run
  | some queue =>
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | none => simp at run
  | some packet => exact ⟨packet.size_bytes, by simpa using (same run).symm⟩

theorem backoff_le (n : Nat) : TcpSpec.backoff n ≤ TcpSpec.maxRto := by
  unfold TcpSpec.backoff; omega

/-- The plan numbers its packets by the number of LPs of the image. -/
theorem nodes_counted {v : image.SimulationImage} {r : core.result.Result U64 RustTime.core.num.error.TryFromIntError}
    {n : U64} (conv : RustTime.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
      (alloc.vec.Vec.len v.nodes) = ok r)
    (get : lift (core.result.Result.unwrap_or r core.num.U64.MAX) = ok n) :
    n.val = v.nodes.val.length := by
  simp only [RustTime.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, lift, bind_ok, ok.injEq] at conv get
  subst conv get
  simp [core.result.Result.unwrap_or]

/-- `planned` (`TcpSend.lean`), with the number of LPs that the plan counts with. -/
theorem planned_by {x y : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {now : U64}
    {request : scalar.tcp.Request} {retry : Option (U64 × U64)} {plan : scalar.TcpSendPlan}
    {t : scalar.HostTables} (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.host.TransitionState.plan_tcp_attempts x node flow now request retry =
      ok (.Ok plan, y)) :
    ∃ h h' g g' position nodes cursor sourced, nodes.val = x.image.nodes.val.length ∧
      t.states.val[node.state_slot.val]? = some h ∧
      Finds t node.state_slot.val flow position ∧ h.generators.val[position.val]? = some g ∧
      scalar.tcp.prepare { node := node.id, nodes := nodes, flow := flow, now := now } g
        h.next_payload_seq h.sourced_packets retry request.fill request.reserved =
          ok (.Ok plan, g', cursor, sourced) ∧
      Stored h h' position { view h g x.packets with
        generator := g', next_payload_seq := cursor, sourced_packets := sourced } ∧
      Rehosted x y t node.state_slot.val h' := by
  unfold scalar.host.TransitionState.plan_tcp_attempts at run
  obtain ⟨r0, conv, run⟩ := bound run
  obtain ⟨nodes, get, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r1 with
  | Err e => cases same run
  | Ok o =>
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨h, g, hostAt, finds, generatorAt, rfl, put⟩ := flow_viewed whole table source
  obtain ⟨⟨r2, g', cursor, sourced⟩, step, run⟩ := bound run
  cases same run
  obtain ⟨h', stored, moved⟩ := put { view h g x.packets with
    generator := g', next_payload_seq := cursor, sourced_packets := sourced }
  exact ⟨h, h', g, g', position, nodes, cursor, sourced, nodes_counted conv get, hostAt, finds,
    generatorAt, step, stored, moved⟩

/-- **The state between the plan and its installation.** One host changed: its
    sender, its counter of packet ids and its count of sourced packets. -/
structure Repeats (x w : Rust) (node : image.NodeDescriptor) (a : event.Event) (t : scalar.HostTables)
    (h : image.HostState) (position : Usize) (g : image.FlowGeneratorState)
    (s : image.TcpGenerator) (plan : scalar.TcpSendPlan) (h' : image.HostState) : Prop where
  /-- The specification of the shrunk sender, and of its plan of one packet. -/
  step : ∃ c rto u timer nodes emitted sourced, ∃ n : U64,
    (∃ e, s.active_timer = some e ∧ rto.val = TcpSpec.backoff e.rto_ns.val) ∧
    TcpProof.controlOf c = (TcpProof.controlOf s.control).timeout
      s.bytes_in_flight.val s.next_sequence.val ∧
    nodes.val = x.image.nodes.val.length ∧ plan.timer = some timer ∧
    BatchResult ⟨node.id, nodes, g.flow, a.key.time_ns⟩ (expired s c rto) h.next_payload_seq
      g.packets_emitted (some (s.highest_ack, n)) false u h'.next_payload_seq emitted plan.packets ∧
    Valid (TcpProof.Host.armed u plan.timer) ∧
    plan.timer.map TcpProof.Host.clock =
      TcpProof.Host.install ⟨node.id, nodes, g.flow, a.key.time_ns⟩ u false ∧
    h'.generators.val = h.generators.val.set position.val
      (TcpProof.Host.planned { g with kind := .Tcp (expired s c rto) }
        (TcpProof.Host.armed u plan.timer) emitted false) ∧
    sourced.val = h.sourced_packets.val + 1 ∧
    ∃ generators, h' = { h with
      generators := generators, next_payload_seq := h'.next_payload_seq, sourced_packets := sourced }
  one : plan.packets.val.length = 1
  used : h'.next_payload_seq.val = h.next_payload_seq.val + 1
  state : ∃ states transitions sent, w = { x with
    hosts := retable x.hosts { t with states := states }, tcp_transitions := transitions, tcp_sent_segments := sent } ∧
    states.val = t.states.val.set node.state_slot.val h'
  /-- The ledger records the repeated segment. -/
  noted : scalar.tcp.record_attempts ledger x.tcp_sent_segments plan.packets.deref =
    ok (.Ok (), w.tcp_sent_segments)

/-- The shipped calls of the plan, on the host's own state. -/
structure Shipped (x : Rust) (node : image.NodeDescriptor) (a : event.Event) (t : scalar.HostTables) (h : image.HostState)
    (position : Usize) (g' : image.FlowGeneratorState) (hit : TcpProof.Host.Hit) (plan : scalar.TcpSendPlan)
    (h' : image.HostState) (choice : Retry) (nodes : U64) (g2 : image.FlowGeneratorState) : Prop where
  chooses : scalar.tcp.select ledger x.tcp_sent_segments hit.1 (some hit.2.1) = ok (.Ok choice)
  counts : nodes.val = x.image.nodes.val.length
  prepares : scalar.tcp.prepare { node := node.id, nodes := nodes, flow := hit.1, now := a.key.time_ns } g'
    h.next_payload_seq h.sourced_packets choice false false =
      ok (.Ok plan, g2, h'.next_payload_seq, h'.sourced_packets)
  stores : h'.generators.val = (h.generators.val.set position.val g').set position.val g2
  finds : Finds t node.state_slot.val hit.1 position

/-- **A due timer repeats one segment.** -/
theorem Due.repeats {x w : Rust} {node : image.NodeDescriptor} {a : event.Event} {t : scalar.HostTables}
    {h : image.HostState} {position : Usize} {g g' : image.FlowGeneratorState}
    {hit : TcpProof.Host.Hit} {plan : scalar.TcpSendPlan} (whole : x.local_node = none)
    (hostAt : t.states.val[node.state_slot.val]? = some h)
    (single : ∀ (q : Usize) k, Finds t node.state_slot.val g.flow q → h.generators.val[q.val]? = some k → q = position)
    (flying : ∀ s, g.kind = .Tcp s → Flying s g)
    (D : Due x w node a t h position g g' hit plan) :
    ∃ s h', g.kind = .Tcp s ∧ hit.1 = g.flow ∧ Repeats x w node a t h position g s plan h' ∧
      ∃ choice nodes g2, Shipped x node a t h position g' hit plan h' choice nodes g2 := by
  obtain ⟨_, sender, _, shrinks, ⟨x1, transitions, generators, ⟨states, rfl, set⟩, gens, plans⟩, _⟩ := D
  obtain ⟨s, e, c, rto, kind, armedE, _, _, rfl, rfl, back, control, valid⟩ := shrinks.effect
  have A := flying s kind
  have fits := (List.getElem?_eq_some_iff.mp hostAt).1
  obtain ⟨choice, v, sent, select, planned, noted, rfl⟩ := TcpSend.prepared plans
  obtain ⟨n, rfl⟩ := chosen select
  obtain ⟨h1, h', g1, g2, position', nodes, cursor, sourced, count, at', finds, generatorAt, step, stored,
    states', rfl, set'⟩ := planned_by (x := { x with
      hosts := retable x.hosts { t with states := states }, tcp_transitions := transitions })
      (t := { t with states := states }) whole (tableOf_retable _ _) planned
  have eq1 : h1 = { h with generators := generators } := by
    have : (states.val)[node.state_slot.val]? = some h1 := at'
    rw [set, List.getElem?_set_self fits] at this
    exact (Option.some.inj this).symm
  subst eq1
  have first : Finds t node.state_slot.val g.flow position' := finds
  have eq2 : position' = position := by
    have at' : generators.val[position'.val]? = some g1 := generatorAt
    have inside : position'.val < h.generators.val.length := by
      have := (List.getElem?_eq_some_iff.mp at').1
      rwa [gens, List.length_set] at this
    exact single _ _ first (List.getElem?_eq_getElem inside)
  subst eq2
  have eq3 : g1 = { g with kind := .Tcp (expired s c rto) } := by
    have : generators.val[position'.val]? = some g1 := generatorAt
    rw [gens, List.getElem?_set_self (List.getElem?_eq_some_iff.mp sender).1] at this
    exact (Option.some.inj this).symm
  subst eq3
  have one : attempts (expired s c rto) (some (s.highest_ack, n)) false = 1 := by
    simp [attempts, TcpProof.Host.chosen]
  have bound := g.packets_emitted.hBounds
  have inside : s.highest_ack.val < s.total_bytes.val := Nat.lt_of_lt_of_le A.unacked valid.sent
  have some' : 0 < s.bytes_in_flight.val := by
    rw [show s.bytes_in_flight.val = s.next_sequence.val - s.highest_ack.val from valid.flight]
    exact Nat.sub_pos_of_lt A.unacked
  have room := roomy (s := expired s c rto) rfl inside rfl some' step
  obtain ⟨u, tm, cursor', emitted, src, ps, ran, batch, timer, valid', total, _⟩ := TcpProof.Host.prepare
    ⟨node.id, nodes, g.flow, a.key.time_ns⟩ { g with kind := .Tcp (expired s c rto) } (expired s c rto)
    h.next_payload_seq h.sourced_packets (some (s.highest_ack, n)) false false rfl A.bytes valid
    (fun p mem => by obtain rfl := Option.some.inj mem; exact ⟨rfl, A.unacked⟩)
    (by rw [one]; exact ⟨room.counter, fun i less => by
      obtain rfl : i = 0 := by omega
      rw [Nat.add_zero]; exact room.id⟩)
    (by rw [one]; scalar_tac)
    (by simp only [TcpProof.Host.chosen, Bool.false_eq_true, ite_false, List.length_nil, TcpProof.Host.word,
          TcpStream.word]; scalar_tac)
    (by rw [one]; exact room.total) (fun _ => room.generation)
    (fun _ => room.time)
  have eq := same (step.symm.trans ran)
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain ⟨⟨generators', rfl⟩, write⟩ := stored
  have length : ps.val.length = 1 := by rw [TcpProof.Host.batch_count batch, one]
  have armed : ∃ timer, tm = some timer := by
    have can : TcpProof.Host.CanArm u false := (TcpProof.Host.need batch).mpr ⟨rfl, rfl, by
      simp only [TcpProof.Host.chosen, Bool.false_eq_true, ite_false, List.sum_nil, Nat.add_zero]
      exact A.unacked⟩
    have := (TcpProof.Host.installs_iff ⟨node.id, nodes, g.flow, a.key.time_ns⟩ u false).mpr can
    rw [← timer] at this
    cases tm with
    | none => simp at this
    | some clock => exact ⟨clock, rfl⟩
  obtain ⟨timer', rfl⟩ := armed
  refine ⟨s, { h with
      generators := generators', next_payload_seq := cursor, sourced_packets := sourced }, kind, rfl,
    ⟨⟨c, rto, u, timer', nodes, emitted, sourced, n, ⟨e, armedE, back⟩, control, count, rfl,
    batch, valid', timer, ?_, by rw [total, one], generators', rfl⟩, length, by rw [batch.used, one], ?_, noted⟩,
    ⟨_, nodes, _, select, count, step, ?_, first⟩⟩
  · rw [write]
    change generators.val.set _ _ = _
    rw [gens, List.set_set]
  · refine ⟨states', transitions, sent, by simp only [retable_retable], ?_⟩
    rw [set', set, List.set_set]
    rfl
  · rw [write]
    change generators.val.set _ _ = _
    rw [gens]

/-- **The repeated segment changes the ledger for its own flow only.** A host
    that does not send this flow keeps its row. -/
theorem Repeats.aside {x w : Rust} {node : image.NodeDescriptor} {a : event.Event} {t : scalar.HostTables}
    {h h' : image.HostState} {position : Usize} {g : image.FlowGeneratorState} {s : image.TcpGenerator}
    {plan : scalar.TcpSendPlan} (R : Repeats x w node a t h position g s plan h')
    (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries) :
    TcpLedger.Aside g.flow x.tcp_sent_segments.entries w.tcp_sent_segments.entries ∧
      TcpLedger.Ordered w.tcp_sent_segments.entries := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, batch, _⟩ := R.step
  exact TcpLedger.recorded_attempts (ps := plan.packets.deref) sorted
    (fun p mem => TcpLedger.planned_flow batch p (by simpa [alloc.vec.Vec.deref] using mem)) R.noted

end DispatchProof.TcpTimeout
