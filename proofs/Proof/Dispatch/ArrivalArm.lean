import Proof.Dispatch.HostLogs
import Proof.Dispatch.HostFirst
import Proof.Dispatch.TcpInside
import Proof.Dispatch.TcpIssued
import Proof.Dispatch.SackBoards
import Proof.Dispatch.BbrSource
import Proof.Dispatch.TokenKind

/-! # The arm of `host_packet_arrival`

The packet joins its host's queue, its source makes the next packets, and an idle
transmitter wakes up: for a preloaded packet, for a constant-rate source, and for a
TCP sender's first segment. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Arrival

variable {sentBits : SentBits}

/-- **How a packet arrives at its source**: it is stored and alive, it is data, its
    descriptor and CE bit are what the run fixed, and its course starts here. -/
structure Comes (x : Rust) (brings : Raw → Seen) (marks : Mark) (course : Course) (a : Raw)
    (e : StoreSpec.Entry image.PacketDescriptor) : Prop where
  stored : packets x a.payload.val = some e
  brings : brings a = some (e.sourceTime, unmarked e.descriptor)
  alive : e.resident.terminal = false
  data : kindOf e.descriptor.kind = .data
  marked : e.descriptor.ecn_marked = marks a
  first : (course a.payload.val).head? = some a.target.val

/-- The run fixed the arriving descriptor and its CE bit. -/
theorem Comes.whole {x : Rust} {brings : Raw → Seen} {marks : Mark} {course : Course} {a : Raw}
    {e : StoreSpec.Entry image.PacketDescriptor} (came : Comes x brings marks course a e) :
    ({ unmarked e.descriptor with ecn_marked := marks a } : image.PacketDescriptor) = e.descriptor := by
  rw [← came.marked]

/-- **A host arm writes its own row, and one flow's segments.** No other host sends
    this flow, so the other rows stay. -/
theorem hosts_ledger {x y : Rust} {slot : Nat} {h' : image.HostState} {flow : event.FlowId}
    {mark : Option stage_index.HostStageSlot}
    (own : states y.hosts = (states x.hosts).set slot h') (index : layout y.hosts = relaid x.hosts slot mark)
    (net : y.image = x.image)
    (aside : TcpLedger.Aside flow x.tcp_sent_segments.entries y.tcp_sent_segments.entries)
    (lone : ∀ i s, i ≠ slot → (states x.hosts)[i]? = some s → ∀ g ∈ s.generators.val, g.flow ≠ flow) :
    hosts sentBits y = (hosts sentBits x).set slot
      (row sentBits (reindexed x.hosts slot mark) y.tcp_sent_segments x.image slot h') := by
  have index : indices y.hosts = reindexed x.hosts slot mark := congrArg Prod.fst index
  simp only [hosts, own, index, net]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
  by_cases here : slot = i
  · subst here
    by_cases fits : slot < (states x.hosts).length <;> simp [fits]
  · simp only [here, ite_false]
    cases at' : (states x.hosts)[i]? with
    | none => rfl
    | some s =>
      exact congrArg some ((row_index (reindexed_other x.hosts here mark) s).trans
        (TcpLedger.row_kept aside (lone i s (Ne.symm here) at') _ _ _))

/-- A constant-rate source stays one. -/
private theorem constant_kind {node : event.NodeId} {count stop seq seq' : U64} {parent : event.Event}
    {packet : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    {next : Option (image.PacketDescriptor × U64)}
    (run : scalar.source.constant node count stop parent packet g seq = ok (.Ok next, g', seq')) :
    ∃ c, g.kind = .Constant c ∧ g'.kind = .Constant c := by
  have all : Sizes.Holds (scalar.source.constant node count stop parent packet g seq) fun res =>
      ∀ next, res.1 = .Ok next → ∃ c, g.kind = .Constant c ∧ res.2.1.kind = .Constant c := by
    unfold scalar.source.constant
    unwind
    all_goals intro next eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, ‹g.kind = .Constant _›, ‹g.kind = .Constant _›⟩
  exact all _ run _ rfl

/-- Only a TCP sender takes a first segment. -/
private theorem tcp_grid {node : event.NodeId} {now sourced sourced' : U64} {packet : image.PacketDescriptor}
    {header : image.TcpDataHeader} {g g' : image.FlowGeneratorState}
    (run : scalar.tcp.initial node now packet header g sourced = ok (.Ok (), g', sourced')) : grid g = none := by
  have all : Sizes.Holds (scalar.tcp.initial node now packet header g sourced) fun res => res.1 = .Ok () → grid g = none := by
    unfold scalar.tcp.initial
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | (intro _; unfold grid; rw [show g.kind = .Tcp _ from ‹_›])
  exact all _ run rfl

/-- **A source keeps what the run says of the senders.** -/
theorem Sources.renewed {st : Source} {a : Raw} {d : image.PacketDescriptor} {b : Born} (step : Sources st a d b)
    (counted : ∀ g ∈ st.privateState.rest.state.generators.val, Counted st.privateState.rest.state.roce_selective g)
    (boards : Boarded st.privateState.rest.state.generators.val (scores st.privateState.rest.state.tcp_receivers)) :
    b.state.roce_selective = st.privateState.rest.state.roce_selective ∧
      receiversOf b.state = receiversOf st.privateState.rest.state ∧
      b.state.stages = st.privateState.rest.state.stages ∧
      b.state.generators.val.map fixedOf = st.privateState.rest.state.generators.val.map fixedOf ∧
      (∀ g ∈ b.state.generators.val, Counted st.privateState.rest.state.roce_selective g) ∧
      b.state.generators.val.map standing = st.privateState.rest.state.generators.val.map standing ∧
      b.state.pfc = st.privateState.rest.state.pfc ∧
      tickersOf (scores b.state.tcp_receivers) = tickersOf (scores st.privateState.rest.state.tcp_receivers) ∧
      (scores b.state.tcp_receivers).isSome = (scores st.privateState.rest.state.tcp_receivers).isSome := by
  have one : ∀ {position : Usize} {g g' : image.FlowGeneratorState} {generators : alloc.vec.Vec image.FlowGeneratorState},
      st.privateState.rest.state.generators.val[position.val]? = some g →
      generators.val = st.privateState.rest.state.generators.val.set position.val g' → fixedOf g' = fixedOf g → grid g = none →
      Counted st.privateState.rest.state.roce_selective g' →
      generators.val.map fixedOf = st.privateState.rest.state.generators.val.map fixedOf ∧
        (∀ g ∈ generators.val, Counted st.privateState.rest.state.roce_selective g) ∧
        generators.val.map standing = st.privateState.rest.state.generators.val.map standing := by
    intro position g g' generators here stored fixed plain now
    rw [stored]
    refine ⟨set_view here _ fixed, fun k mem => ?_, set_view here _ (standing_plain fixed plain)⟩
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact counted k old
    · exact now
  cases step with
  | preloaded => exact ⟨rfl, rfl, rfl, rfl, counted, rfl, rfl, rfl, rfl⟩
  | constant _ _ generator _ step _ stored =>
    obtain ⟨c, kind, kind'⟩ := constant_kind step
    obtain ⟨fixed, counts, stands⟩ := one generator stored (by unfold fixedOf; rw [kind, kind', (Arrival.minted step).2.1])
      (by unfold grid; rw [kind]) (by unfold Counted; rw [kind']; trivial)
    exact ⟨rfl, rfl, rfl, fixed, counts, stands, rfl, rfl, rfl⟩
  | tcp found kind _ _ generator first _ _ prepares _ stored _ =>
    obtain ⟨one', same'⟩ := TcpCounts.initial (counted _ (List.mem_of_getElem? generator)) first
    obtain ⟨two, same''⟩ := TcpCounts.prepared one' prepares
    obtain ⟨fixed, counts, stands⟩ := one generator stored (same''.trans same') (tcp_grid first) two
    exact ⟨rfl, rfl, rfl, fixed, counts, stands, rfl, rfl, rfl⟩
  | @sack _ position g g1 _ _ charged _ _ _ found kind _ _ generator first _ charges steps _ =>
    obtain ⟨one', same'⟩ := TcpCounts.initial (counted _ (List.mem_of_getElem? generator)) first
    have here : charged.val[position.val]? = some g1 := by
      rw [charges, List.getElem?_set_self (List.getElem?_eq_some_iff.mp generator).1]
    obtain ⟨k, k', s, m, s', zs, B⟩ := TcpTimeout.first_window (fun k s at' kind => by
      obtain rfl := Option.some.inj (at'.symm.trans here)
      have := (TcpCounts.counted_tcp kind).mp one'
      exact ⟨this.1.within, this.1.valid.mss⟩) steps
    obtain rfl := Option.some.inj (B.sender.symm.trans here)
    obtain ⟨two, same''⟩ := B.counted one'
    obtain ⟨table, senders, gens, cursor, sourced, board, set, rfl⟩ := B.frame
    have stored : gens.val = st.privateState.rest.state.generators.val.set position.val k' := by
      rw [set, show charged.val = _ from charges, List.set_set]
    obtain ⟨fixed, counts, stands⟩ := one generator stored (same''.trans same') (tcp_grid first) two
    have board : st.privateState.rest.state.tcp_receivers = .WithSack table := board
    exact ⟨rfl, by simp only [receiversOf, board, tcpRows], rfl, fixed, counts, stands, rfl, by rw [board]; rfl, by rw [board]; rfl⟩
  | paced found kind _ generator first _ mine charges steps _ _ =>
    obtain ⟨s, r, o, out, _, genR, _, same', one', flow, _, W, _, _, stored⟩ :=
      paced_went generator first mine charges steps (counted _ (List.mem_of_getElem? generator)) boards
    obtain ⟨two, same''⟩ := W.counted (genR ▸ one')
    obtain ⟨fixed, counts, stands⟩ := one generator stored (same''.trans (genR ▸ same')) (tcp_grid first) two
    have mode : st.privateState.rest.state.tcp_receivers = .WithSack r.table := W.rows.mode
    exact ⟨by rw [W.left.frame]; rfl, by rw [W.left.frame]; simp only [receiversOf, mode]; rfl, by rw [W.left.frame]; rfl, fixed, counts, stands,
      by rw [W.left.frame]; rfl, W.tickers, by rw [W.left.frame, mode]; rfl⟩

/-- **A departure keeps the ids of the TCP senders issued.** The first segment of a sender leaves with the id that
    the sender reserved. -/
theorem Sources.issued {st : Source} {a : Raw} {d : image.PacketDescriptor} {b : Born} (step : Sources st a d b)
    (counted : ∀ g ∈ st.privateState.rest.state.generators.val, Counted st.privateState.rest.state.roce_selective g)
    (boards : Boarded st.privateState.rest.state.generators.val (scores st.privateState.rest.state.tcp_receivers))
    (low : a.target.val < st.privateState.rest.net.nodes.val.length) (grows : st.privateState.rest.payloads ≤ b.state.next_payload_seq.val)
    {i : Nat} {g g' : image.FlowGeneratorState} (at' : st.privateState.rest.state.generators.val[i]? = some g)
    (now : b.state.generators.val[i]? = some g') (tcp : ∃ t, g.kind = .Tcp t)
    (old : IdsIssued st.privateState.rest.net.nodes.val.length st.privateState.rest.payloads g) :
    IdsIssued st.privateState.rest.net.nodes.val.length b.state.next_payload_seq.val g' := by
  cases step with
  | preloaded => obtain rfl := Option.some.inj (at'.symm.trans now); exact old.later grows
  | @constant position g1 g2 _ _ _ generators _ _ _ generator _ step _ stored =>
    change generators.val[i]? = some g' at now
    rw [stored] at now
    by_cases here : position.val = i
    · subst here
      obtain ⟨c, kind, _⟩ := constant_kind step
      obtain rfl := Option.some.inj (generator.symm.trans at')
      exact tcp.elim fun _ is => nomatch kind.symm.trans is
    · rw [List.getElem?_set_ne here] at now
      obtain rfl := Option.some.inj (at'.symm.trans now); exact old.later grows
  | @tcp header position g1 g2 g3 nodes _ _ _ _ _ _ generators _ _ _ _ _ generator first _ size prepares _ stored _ =>
    change generators.val[i]? = some g' at now
    rw [stored] at now
    by_cases here : position.val = i
    · subst here
      obtain rfl := Option.some.inj (generator.symm.trans at')
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp generator).1] at now
      obtain rfl := Option.some.inj now
      obtain ⟨one, over, _, kind⟩ := TcpIssued.started first old
      have := TcpIssued.planned (x := { node := a.target, nodes := nodes, flow := d.flow, now := a.key.time_ns })
        (by change _ < nodes.val; rw [size]; exact low) kind (TcpIssued.unreserved over) grows
        (by change IdsIssued nodes.val _ _; rw [size]; exact one) prepares
      change IdsIssued nodes.val _ _ at this
      rw [size] at this; exact this
    · rw [List.getElem?_set_ne here] at now
      obtain rfl := Option.some.inj (at'.symm.trans now); exact old.later grows
  | @sack _ position g1 g2 nodes _ charged _ _ _ _ _ _ _ generator first size charges steps _ =>
    have mine : charged.val[position.val]? = some g2 := by
      rw [charges, List.getElem?_set_self (List.getElem?_eq_some_iff.mp generator).1]
    obtain ⟨one', _⟩ := TcpCounts.initial (counted _ (List.mem_of_getElem? generator)) first
    obtain ⟨k, k', s, m, s', zs, B⟩ := TcpTimeout.first_window (fun k s at' kind => by
      obtain rfl := Option.some.inj (at'.symm.trans mine)
      have := (TcpCounts.counted_tcp kind).mp one'
      exact ⟨this.1.within, this.1.valid.mss⟩) steps
    obtain rfl := Option.some.inj (B.sender.symm.trans mine)
    obtain ⟨table, senders, gens, cursor, sourced, _, set, same'⟩ := B.frame
    rw [same'] at now
    change gens.val[i]? = some g' at now
    rw [set, show charged.val = _ from charges, List.set_set] at now
    by_cases here : position.val = i
    · subst here
      obtain rfl := Option.some.inj (generator.symm.trans at')
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp generator).1] at now
      obtain rfl := Option.some.inj now
      obtain ⟨issued, _⟩ := TcpIssued.started first old
      have := B.issued (by change _ < nodes.val; rw [size]; exact low) one' (by change IdsIssued nodes.val _ _; rw [size]; exact issued)
      change IdsIssued nodes.val _ _ at this
      rw [size] at this; exact this
    · rw [List.getElem?_set_ne here] at now
      obtain rfl := Option.some.inj (at'.symm.trans now); exact old.later grows
  | @paced _ position g1 g2 nodes _ charged _ _ _ _ _ _ generator first size mine charges steps _ _ =>
    obtain ⟨s, r, o, out, _, rfl, _, _, one', flow, _, W, _, _, stored⟩ :=
      paced_went generator first mine charges steps (counted _ (List.mem_of_getElem? generator)) boards
    rw [stored] at now
    by_cases here : position.val = i
    · subst here
      obtain rfl := Option.some.inj (generator.symm.trans at')
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp generator).1] at now
      obtain rfl := Option.some.inj now
      obtain ⟨issued, waits, _⟩ := TcpIssued.started first old
      have flight := ((TcpCounts.counted_tcp W.rows.kind).mp one').1.flight
      have := W.issued (by change _ < nodes.val; rw [size]; exact low) (by omega) (fun is => absurd is waits)
        (by change IdsIssued nodes.val _ _; rw [size]; exact issued)
      change IdsIssued nodes.val _ _ at this
      rw [size] at this; exact this
    · rw [List.getElem?_set_ne here] at now
      obtain rfl := Option.some.inj (at'.symm.trans now); exact old.later grows

open OnSpec.Sack in
/-- **A departure keeps the scoreboards right.** `issued` says that a sender whose first packet waits has no timer. `sole` says that a flow has
    one sender at the host. -/
theorem Sources.agreed {st : Source} {a : Raw} {d : image.PacketDescriptor} {b : Born} (step : Sources st a d b)
    (counted : ∀ g ∈ st.privateState.rest.state.generators.val, Counted st.privateState.rest.state.roce_selective g)
    (finds : ∀ {q : Usize} {g}, st.privateState.rest.finds d.flow (some q) → st.privateState.rest.state.generators.val[q.val]? = some g → g.flow = d.flow)
    (sole : ∀ {i j : Nat} {g g'}, st.privateState.rest.state.generators.val[i]? = some g → st.privateState.rest.state.generators.val[j]? = some g' →
      g.flow = g'.flow → i = j)
    (issued : ∀ g ∈ st.privateState.rest.state.generators.val, IdsIssued st.privateState.rest.net.nodes.val.length st.privateState.rest.payloads g)
    (old : Boarded st.privateState.rest.state.generators.val (scores st.privateState.rest.state.tcp_receivers)) :
    Boarded b.state.generators.val (scores b.state.tcp_receivers) := by
  cases step with
  | preloaded => exact old
  | constant _ _ generator _ step _ stored =>
    obtain ⟨c, kind, kind'⟩ := constant_kind step
    simp only [stored]
    exact Boarded.write old generator (by unfold fixedOf; rw [kind, kind', (Arrival.minted step).2.1]) fun t is => nomatch kind.symm.trans is
  | tcp found kind bare _ generator first _ _ prepares _ stored _ =>
    obtain ⟨one', same'⟩ := TcpCounts.initial (counted _ (List.mem_of_getElem? generator)) first
    obtain ⟨_, same''⟩ := TcpCounts.prepared one' prepares
    simp only [stored]
    exact Boarded.write old generator (same''.trans same') fun _ _ => .inr (finds found generator ▸ unsacked_sender bare)
  | @sack _ position g g1 nodes v charged' _ host _ found kind board free generator first _ charges steps _ =>
    have member := List.mem_of_getElem? generator
    obtain ⟨one', same'⟩ := TcpCounts.initial (counted _ member) first
    obtain ⟨waits, s, t, kindS, kindT, grows, rest⟩ := first_charged first
    have flow := finds found generator
    have flow1 : g1.flow = d.flow := (congrArg Prod.fst same').trans flow
    have good := ((TcpCounts.counted_tcp kindT).mp one').1.valid
    have total : t.total_bytes = s.total_bytes := by rw [rest]
    have clock : t.active_timer = s.active_timer := by rw [rest]
    have timer : deadline t = none := by
      rw [deadline, clock]
      cases armed : s.active_timer with
      | none => rfl
      | some e => exact absurd waits ((issued _ member s kindS).2.2 e armed).1
    have ready : Boarded charged'.val (scores st.privateState.rest.state.tcp_receivers) := by
      intro rows is
      obtain ⟨keys, agree, paced⟩ := old rows is
      refine ⟨keys, fun k inside u o kindU row => ?_, fun bbr has => ⟨(paced bbr has).1, fun k inside u row kindU mine => ?_⟩⟩
      rotate_left
      · rw [charges] at inside
        rcases List.mem_or_eq_of_mem_set inside with was | rfl
        · exact (paced bbr has).2 k was u row kindU mine
        · exact absurd ⟨(k.flow, row.token), by
            unfold tickersOf; rw [is, Option.bind_some, has]; exact List.mem_map_of_mem (f := fun e => (e.1, e.2.token)) mine, flow1⟩ free
      rw [charges] at inside
      rcases List.mem_or_eq_of_mem_set inside with was | rfl
      · exact agree k was u o kindU row
      · obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindT.symm.trans kindU)
        obtain ⟨rep, room⟩ := agree g member s o kindS (by rwa [flow, ← flow1])
        refine ⟨rep_grown (by rw [deadline, clock]; exact rep) (by rw [← total]; exact good.sent) (by omega) rest, by rw [total]; exact room⟩
    have here : charged'.val[position.val]? = some g1 := by
      rw [charges, List.getElem?_set_self (List.getElem?_eq_some_iff.mp generator).1]
    have boards : TcpTimeout.Boards { st.privateState.rest.state with generators := charged', sourced_packets := v } := TcpTimeout.Boards.boarded ready
    obtain ⟨rows, own, _, pre⟩ := boards.takes (position := position) (g := g1) (input := .Start)
      (src := { node := a.target, nodes := nodes, flow := d.flow, now := a.key.time_ns }) board here flow1 kindT good timer
    obtain ⟨out, kept, W⟩ := step_spec pre steps
    have new := ready.stepped pre W rfl (own ▸ here) (fun j k at3 same3 => by
      rw [charges] at at3
      by_cases eq : position.val = j
      · exact eq.symm
      · rw [List.getElem?_set_ne eq] at at3
        exact sole at3 generator (same3.trans flow.symm)) free
    have gens : host.generators.val = charged'.val.set position.val out.gen := by rw [W.frame]; exact alloc.vec.Vec.set_val_eq ..
    rw [gens]; exact new
  | paced found kind _ generator first _ mine charges steps _ _ =>
    obtain ⟨s, r, o, out, kindS, _, total, _, _, flow, _, W, _, _, stored⟩ :=
      paced_went generator first mine charges steps (counted _ (List.mem_of_getElem? generator)) old
    rw [stored]
    refine BbrCall.boarded_from ?_ W generator kindS flow total fun j k at3 same3 => sole at3 generator (same3.trans flow.symm)
    exact old

section

variable {SPRAY : Bool} {x y : Rust} {t : scalar.HostTables} {slot : Usize} {a : Raw}
  {e : StoreSpec.Entry image.PacketDescriptor} {h h' : image.HostState} {b : Born}
  {before out : Children} {carried : SideRecords}

/-- The row of the host after the call. -/
abbrev rowTo (sentBits : SentBits) (x y : Rust) (slot : Nat) (h' : image.HostState) : Row Kept :=
  row sentBits (indices x.hosts) y.tcp_sent_segments x.image slot h'

/-- The plan of the call. -/
abbrev planOf (sentBits : SentBits) (x : Rust) (slot : Nat) (h : image.HostState) (a : Raw)
    (d : image.PacketDescriptor) (carried : SideRecords) (b : Born) : Plan Kept :=
  inject (hostOf sentBits x slot h) a d carried b

theorem Left.queue (E : Left SPRAY x y t slot.val a e h h' b before out) (carried : SideRecords) :
    h'.queue.contents.map (·.val) = (planOf sentBits x slot.val h a e.descriptor carried b).join.queue := by
  have := congrArg Prod.fst E.line
  simp only [planOf, inject, waiting_sees]
  exact this

theorem Left.order (E : Left SPRAY x y t slot.val a e h h' b before out) :
    (h'.queue.contents.map (·.val)).Perm
      (h.queue.contents.map (·.val) ++ (e.descriptor.id.val :: b.fresh.map (·.id.val))) :=
  (List.Perm.of_eq (congrArg Prod.fst E.line)).trans (line_perm (ps := e.descriptor :: b.fresh) (by simp))

/-- What the call leaves of the run besides its packets. -/
theorem Left.frame (E : Left SPRAY x y t slot.val a e h h' b before out) (table : tableOf x.hosts = some t)
    (lone : ∀ i s, i ≠ slot.val → t.states.val[i]? = some s → TcpTimeout.sends h e.descriptor.flow = true →
      ∀ g ∈ s.generators.val, g.flow ≠ e.descriptor.flow) :
    states y.hosts = (states x.hosts).set slot.val h' ∧
    hosts sentBits y = (hosts sentBits x).set slot.val (rowTo sentBits x y slot.val h') ∧
    (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch := by
  obtain ⟨sts, hostsY, set⟩ := E.rows
  obtain ⟨_, net, switches, _⟩ := E.other
  have own : states y.hosts = (states x.hosts).set slot.val h' := by rw [hostsY, states_retable, table_states table]; exact set
  have index : layout y.hosts = layout x.hosts := by rw [hostsY]; exact layout_retable table
  have switchRows : (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch := by
    change y.switch_states.val.mapIdx _ = x.switch_states.val.mapIdx _
    rw [switches, E.tables.1, E.tables.2, net]
  refine ⟨own, ?_, switchRows⟩
  rcases E.aside with same | ⟨on, aside⟩
  · refine (hosts_set own index same net).trans ?_
    rw [← same]
  · exact hosts_ledger (mark := none) own index net aside fun i s ne at' => lone i s ne (by rw [table_states table] at at'; exact at') on

/-- The private rest of the new row is what the plan says. -/
theorem Left.rest (E : Left SPRAY x y t slot.val a e h h' b before out)
    (inv : SourceTick.Inv x.packets) (stored : packets x a.payload.val = some e)
    (record : (⟨recordIn (recordsOf h.pfc) a.payload.val, replyIn (optionsOf h.tcp_receivers) a.payload.val,
        replyIn (bitmapsOf h.swift_receivers) a.payload.val⟩ : SideRecords) = carried)
    (clear : ∀ p ∈ b.ids, recordIn (recordsOf h.pfc) p = none ∧ replyIn (optionsOf h.tcp_receivers) p = none ∧
      replyIn (bitmapsOf h.swift_receivers) p = none) :
    (rowTo sentBits x y slot.val h').rest = (planOf sentBits x slot.val h a e.descriptor carried b).rest := by
  have named : e.descriptor.id.val = a.payload.val := stored_id inv stored
  have flows : TcpTimeout.sends h' = TcpTimeout.sends h := by
    funext f
    have := congrArg (fun l : List event.FlowId => l.any fun g => g = f) E.flows
    simp only [List.any_map] at this
    exact this
  have mem : ∀ q, q ∈ h'.queue.contents.map (·.val) ↔
      q ∈ h.queue.contents.map (·.val) ∨ q = a.payload.val ∨ q ∈ b.fresh.map (·.id.val) := by
    intro q
    rw [E.order.mem_iff, List.mem_append, List.mem_cons, named]
  -- The arriving packet brings its own value, and a new packet has none.
  have joins : ∀ {V : Type} {inside : Nat → Option V} {brought : Option V}, inside a.payload.val = brought → (∀ p ∈ b.ids, inside p = none) →
      ∀ q, (if q ∈ h'.queue.contents.map (·.val) then inside q else none) =
        if q = a.payload.val then brought else if q ∈ h.queue.contents.map (·.val) then inside q else none := by
    intro V inside brought is none' q
    by_cases eq : q = a.payload.val
    · rw [ite_eq_left eq, ite_eq_left ((mem q).mpr (.inr (.inl eq))), eq, is]
    · rw [ite_eq_right eq]
      by_cases new : q ∈ b.fresh.map (·.id.val)
      · rw [none' q (List.mem_append_left _ new)]; simp
      · exact if_congr (by rw [mem q]; simp [eq, new]) rfl rfl
  have records : shown (h'.queue.contents.map (·.val)) (recordsOf h'.pfc) = fun q =>
      if q = a.payload.val then carried.1 else shown (h.queue.contents.map (·.val)) (recordsOf h.pfc) q := by
    funext q
    unfold shown
    rw [E.pfc]
    exact joins (inside := recordIn (recordsOf h.pfc)) (congrArg SideRecords.hops record) (fun p new => (clear p new).1) q
  have options : visible (h'.queue.contents.map (·.val)) (optionsOf h'.tcp_receivers) = fun q =>
      if q = a.payload.val then carried.2 else visible (h.queue.contents.map (·.val)) (optionsOf h.tcp_receivers) q := by
    funext q
    unfold visible
    rw [E.options]
    exact joins (inside := replyIn (optionsOf h.tcp_receivers)) (congrArg SideRecords.sack record) (fun p new => (clear p new).2.1) q
  have bitmaps : visible (h'.queue.contents.map (·.val)) (bitmapsOf h'.swift_receivers) = fun q =>
      if q = a.payload.val then carried.3 else visible (h.queue.contents.map (·.val)) (bitmapsOf h.swift_receivers) q := by
    funext q
    unfold visible
    rw [E.bitmaps]
    exact joins (inside := replyIn (bitmapsOf h.swift_receivers)) (congrArg SideRecords.bitmap record) (fun p new => (clear p new).2.2) q
  have ledger : (y.tcp_sent_segments.entries.filter fun s => TcpTimeout.sends h' s.1) = b.segments := by rw [flows]; exact E.ledger
  have all : (rowTo sentBits x y slot.val h').rest = ⟨erase h', (indices x.hosts)[slot.val]?,
      y.tcp_sent_segments.entries.filter fun s => TcpTimeout.sends h' s.1, x.image,
      shown (h'.queue.contents.map (·.val)) (recordsOf h'.pfc), visible (h'.queue.contents.map (·.val)) (optionsOf h'.tcp_receivers),
      visible (h'.queue.contents.map (·.val)) (bitmapsOf h'.swift_receivers)⟩ := rfl
  rw [all, E.erased, ledger, records, options, bitmaps]
  rfl

/-- **The call in rows.** -/
theorem Left.seats (E : Left SPRAY x y t slot.val a e h h' b before out)
    (real : Real (hostStorage sentBits) x) (table : tableOf x.hosts = some t)
    (lone : ∀ i s, i ≠ slot.val → t.states.val[i]? = some s → TcpTimeout.sends h e.descriptor.flow = true →
      ∀ g ∈ s.generators.val, g.flow ≠ e.descriptor.flow)
    (stored : packets x a.payload.val = some e) (mark : Bool) :
    Seats sentBits x y slot.val (rowOf sentBits x slot.val h) (rowTo sentBits x y slot.val h')
      (planOf sentBits x slot.val h a e.descriptor carried b).join mark h.next_origin_seq
      (planOf sentBits x slot.val h a e.descriptor carried b).ops.length := by
  obtain ⟨_, own, switchRows⟩ := E.frame (sentBits := sentBits) table lone
  obtain ⟨whole, net, switches, _⟩ := E.other
  obtain ⟨_, _, _, _, count, _⟩ := E.sends
  refine
    { old := row_at (by rw [table_states table]; exact E.old), own := own, switches := switchRows
      same := ?_, start := rfl, whole := whole, single := by rw [switches, net]; exact real.single
      store := E.inv, net := net, absent := fun p mem => (E.absent p mem).1, enter := fun p mem => ?_
      kept := fun p old e' now => ?_
      intact := fun p mem => by
        rintro ⟨e', stored', cut⟩
        obtain ⟨d, time, at', _, kind, _⟩ := E.enters p mem
        obtain rfl := Option.some.inj (at'.symm.trans stored')
        exact absurd (kind.symm.trans cut) (by decide)
      lengths := fun p _ => congrFun E.lengths p }
  · have busy : (rowTo sentBits x y slot.val h').busy = (rowOf sentBits x slot.val h).busy := by
      simp only [rowOf, rowTo, row, E.busy]; rfl
    have sent : (rowTo sentBits x y slot.val h').sent = (rowOf sentBits x slot.val h).sent := by
      simp only [rowOf, rowTo, row, E.busy]; rfl
    have departed : (rowTo sentBits x y slot.val h').departed = (rowOf sentBits x slot.val h).departed := by
      simp only [rowOf, rowTo, row, E.departed]
    have queue : (rowTo sentBits x y slot.val h').queue = _ := E.queue (sentBits := sentBits) carried
    have cursor : (rowTo sentBits x y slot.val h').cursor = _ := count
    change _ = Row.one (planOf sentBits x slot.val h a e.descriptor carried b).join.queue
      (rowOf sentBits x slot.val h).busy (rowOf sentBits x slot.val h).sent (rowTo sentBits x y slot.val h').wake
      (rowOf sentBits x slot.val h).departed (h.next_origin_seq.val + b.ops.length) (rowTo sentBits x y slot.val h').rest
    rw [← queue, ← cursor, ← busy, ← sent, ← departed]
    rfl
  · obtain ⟨d, time, at', _, _, plain⟩ := E.enters p mem
    exact ⟨_, at', by rw [plain]; simp [planOf, inject], rfl, rfl⟩
  · rw [E.kept p old, StoreSpec.Map.put] at now
    split at now
    · rename_i eq; subst eq
      obtain rfl := Option.some.inj now
      exact ⟨e, stored, .refl _, rfl, rfl⟩
    · exact ⟨e', now, .refl _, rfl, rfl⟩

end

/-- **A packet is whole at its source.** Only a switch cuts, and no switch sends a packet to its source. -/
theorem source_whole {S : StateFamily} {image : SimulationImage S} {course : Course} {source : Nat → Option CutSource} {s : MachineState S}
    {n : NodeDescriptor} {e : Event} {out : List Event} {x y known : Nat → Prop} (call : CutCall image course source s n e out x y known)
    (sourced : e.kind = .packetArrival) : ¬x e.payload := by
  intro seen
  have cut := (call.state.flying e call.pending (.inr sourced)).mpr seen
  have valid := call.valid (by rw [sourced]; decide)
  unfold EventCopyValid at valid
  unfold SimulationImage.headerAt at cut
  split at cut
  · cases cut
  · rename_i is
    rw [is] at valid
    simp [sourced] at valid
  · rename_i port key rest is
    rw [is] at valid
    have here : image.headerAt e.key.originNode e.payload = true := by unfold SimulationImage.headerAt; rw [is]; exact cut
    simp [here, sourced] at valid

/-- **The arm of a packet's arrival at its source**, with and without per-packet spraying.
    The premises that no other arm states are: how a packet arrives (`comes`), that data of one flow start at one
    LP (`starts`), and that one host has the generators of a flow. -/
theorem spray_arrival_arm {SPRAY : Bool} {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {brings : Raw → Seen}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity) (tokens : Tokens image net) (single : Edges.Single net) (full : Edges.Nonempty net fits)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (starts : ∀ {p q t u}, fix.identity p = some t → fix.identity q = some u → t.flow = u.flow →
      t.kind = .data → u.kind = .data → (course q).head? = (course p).head?)
    (dispatched : ∀ {x y n a old out}, d.ops.dispatch_into x n .HostPacketArrival a old = ok (.Ok (), y, out) →
      ∃ blank, blank.val = [] ∧
        scalar.host.TransitionState.host_packet_arrival SPRAY x n a blank = ok (.Ok (), y, out))
    (moded : SPRAY = true → net.spray.isSome = true) (charted : SPRAY = true → ∀ plan, net.spray = some plan → Charted plan)
    (tabled : ∀ {x s}, reached x s → ∃ t, tableOf x.hosts = some t)
    (lone : ∀ {x s} {i j : Nat} {h k : RustTime.image.HostState} {flow}, reached x s → (states x.hosts)[i]? = some h → (states x.hosts)[j]? = some k →
      TcpTimeout.sends h flow = true → j ≠ i → ∀ g ∈ k.generators.val, g.flow ≠ flow)
    (sole : ∀ {x s} {i p q : Nat} {h : RustTime.image.HostState} {g g'}, reached x s → (states x.hosts)[i]? = some h →
      h.generators.val[p]? = some g → h.generators.val[q]? = some g' → g.flow = g'.flow → p = q)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (comes : ∀ {x s} {a : Raw}, reached x s → project fix.marks a ∈ s.pending → a.kind = .PacketArrival →
      ¬IsHeader x a.payload.val →
      ∃ e, Comes x brings fix.marks course a e)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostPacketArrival
      (Queues image (Injects brings fix.marks fix.carried)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Queues image (Injects brings fix.marks fix.carried)) fix.marks .HostPacketArrival := by
  refine ⟨Queues.protocol ids oracle, ?_⟩
  intro x shown before n h' a old children slot this sync wf live mem owner role call read ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real : Real (hostStorage sentBits) x := sync.valid.2.2.1
  have on := sync.valid.2.2.2.2.2.1
  have called : Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x shown before n
      .HostPacketArrival a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there called
  have told := run.marked there called
  have cuts := run.cuts there called
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have shape : handler .HostPacketArrival = (.host, .packetArrival) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .PacketArrival := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  obtain ⟨t, table⟩ := tabled there
  obtain ⟨e, came⟩ := comes there live.1 kindA (source_whole cuts (congrArg kind kindA))
  obtain ⟨blank, empty, ran⟩ := dispatched ran
  have arrives : Arrives (project fix.marks a) := .inr (congrArg kind kindA)
  -- The course of the packet starts here, so the packet is nowhere yet.
  have nowhere : ∀ m ∈ image.nodes, a.payload.val ∉ (before.localState m).wireCopies := by
    intro m declared inside
    obtain ⟨_, _, less⟩ := (on.flying _ live.1 arrives).2 m declared inside
    have first := came.first
    obtain ⟨rest, eq⟩ : ∃ rest, course a.payload.val = a.target.val :: rest := by
      cases c : course a.payload.val with
      | nil => rw [c] at first; cases first
      | cons b rest => rw [c] at first; exact ⟨rest, by rw [Option.some.inj first]⟩
    change (course a.payload.val).idxOf m.id < (course a.payload.val).idxOf a.target.val at less
    rw [eq, List.idxOf_cons_self] at less
    exact Nat.not_lt_zero _ less
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  let slotU : Usize := UScalar.cast .Usize n.state_slot
  have cast : slotU.val = n.state_slot.val := by simp [slotU]
  rw [← cast] at place slotted
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  rw [slotted] at read
  -- The host before the call.
  obtain ⟨h, hostAt⟩ : ∃ h, t.states.val[slotU.val]? = some h := by
    have fits := sync.valid.2.1 _ mem
    have size : ((hostStorage sentBits).rows x .host).length = t.states.val.length := by
      exact List.length_mapIdx.trans (congrArg List.length (table_states table))
    exact ⟨_, List.getElem?_eq_getElem (size ▸ fits)⟩
  have stateAt : (states x.hosts)[slotU.val]? = some h := by rw [table_states table]; exact hostAt
  let R := rowOf sentBits x slotU.val h
  have oldR : ((hostStorage sentBits).rows x .host)[slotU.val]? = some R := row_at stateAt
  have here : before.localState ⟨id, .host, slotU.val⟩ = hostOf sentBits x slotU.val h := input read oldR
  have away : a.payload ∉ h.queue.contents := by
    have := nowhere _ mem
    rw [here] at this
    exact fun waits => this (List.mem_append_left _ (List.mem_map_of_mem waits))
  have still := run.still there
  have lengths : x.image.nodes.val.length = image.nodes.length := by rw [still.image]; exact nodes
  have low : id < image.nodes.length := small _ mem
  have sendersAt : (senders x)[slotU.val]? = some h.generators.val := by
    unfold senders; rw [List.getElem?_map, stateAt]; rfl
  have indexed : ∀ {q g}, SourceTick.Finds t slotU.val e.descriptor.flow q → h.generators.val[q.val]? = some g →
      g.flow = e.descriptor.flow := by
    rintro q g ⟨i, index, look⟩ at'
    have index' : (indices x.hosts)[slotU.val]? = some i := by rw [table_indices table]; exact index
    refine still.finds.at' sendersAt (o := ⟨h.roce_selective, some i.index.generators_by_flow, receiversOf h, h.stages.val,
      some i.index.stage_views, some i.index.receivers_by_flow, h.next_payload_seq.val,
      waitingOf h.pfc, turnsOf h.generators.val.length h.pfc, scores h.tcp_receivers⟩) ?_ rfl
      (first_position_of look) at'
    unfold HostArm.others
    rw [List.getElem?_mapIdx, stateAt, index']; rfl
  have issued := sync.valid.2.2.2.2.2.2.2.1
  have older : Older x a h := by
    intro p waits mine
    rw [lengths] at mine ⊢
    have := issued.held _ mem p.val (by rw [here]; exact List.mem_append_left _ (List.mem_map_of_mem waits)) _ mem
      (owner.trans mine.symm)
    rw [here] at this
    exact this
  have boardsR : Boarded h.generators.val (scores h.tcp_receivers) := by
    have := still.boarded.row (bits := sentBits) oldR
    rwa [show (othersOf R.rest).boards = scores h.tcp_receivers from scores_withoutOptions _] at this
  have boardsE : Boarded h.generators.val (scores (erase h).tcp_receivers) := by
    rw [show scores (erase h).tcp_receivers = scores h.tcp_receivers from scores_withoutOptions _]; exact boardsR
  obtain ⟨hN, b, E⟩ : ∃ hN b, Left SPRAY x shown t slotU.val a e h hN b blank children := by
    by_cases tcp : ∃ position header, SourceTick.Finds t n.state_slot.val e.descriptor.flow position ∧
        e.descriptor.kind = .TcpData header
    · obtain ⟨position, header, found, kind⟩ := tcp
      rw [cast] at hostAt ⊢
      exact first_left real.store real.whole table own (by rw [lengths, ← owner]; exact low) still.sent.order hostAt away older
        came.stored
        (fun found' at' => indexed (by rw [cast]; exact found') at') found kind (still.counted.row (bits := sentBits) oldR) boardsR ran
    · rw [cast] at hostAt ⊢
      obtain ⟨h0, hN, b, E⟩ := quiet_left real.store real.whole table own (by rw [lengths, ← owner]; exact low)
        (fun h0 at' => by obtain rfl := Option.some.inj (hostAt.symm.trans at'); exact ⟨away, older⟩) came.stored
        (fun position header found kind => tcp ⟨position, header, found, kind⟩) came.data ran
      obtain rfl := Option.some.inj (hostAt.symm.trans E.old)
      exact ⟨hN, b, E⟩
  have record : (⟨recordIn (recordsOf h.pfc) a.payload.val, replyIn (optionsOf h.tcp_receivers) a.payload.val,
        replyIn (bitmapsOf h.swift_receivers) a.payload.val⟩ : SideRecords) = fix.carried a.payload.val a.target.val := by
    have := run.flying there _ live.1 arrives _ mem owner
    have at' : HostArm.held x ⟨id, .host, slotU.val⟩ a.payload.val =
        (⟨recordIn (recordsOf h.pfc) a.payload.val, replyIn (optionsOf h.tcp_receivers) a.payload.val,
        replyIn (bitmapsOf h.swift_receivers) a.payload.val⟩ : SideRecords) := by
      simp only [HostArm.held, stateAt, Option.bind_some]
    rw [← at', ← owner]; exact this
  have others : ∀ i s, i ≠ slotU.val → t.states.val[i]? = some s → TcpTimeout.sends h e.descriptor.flow = true →
      ∀ g ∈ s.generators.val, g.flow ≠ e.descriptor.flow := fun i s ne at' on =>
    lone there stateAt (by rw [table_states table]; exact at') on ne
  obtain ⟨own', _, _⟩ := E.frame (sentBits := sentBits) table others
  obtain ⟨_, netY, switches, timers⟩ := E.other
  obtain ⟨rows, last, batch, wires, _, brought, sent⟩ := E.sends
  let plan := planOf sentBits x slotU.val h a e.descriptor (fix.carried a.payload.val a.target.val) b
  have seats := E.seats (sentBits := sentBits) (carried := fix.carried a.payload.val a.target.val) real table others
    came.stored (fix.marks a)
  have named : e.descriptor.id.val = a.payload.val := stored_id real.store came.stored
  have whole : kindOf e.descriptor.kind ≠ .roceTrimmed := by rw [came.data]; decide
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (identity_whole came.stored whole)
  have unissued : ∀ p ∈ b.ids, ¬Below image (reads (H := Kept) SPRAY net fits payloads).counter before p := by
    intro p inside below
    obtain ⟨l, r, _⟩ := E.numbered p inside
    rw [lengths] at l r
    have := below _ mem (owner.trans l.symm)
    rw [here] at this
    have this : p / image.nodes.length < h.next_payload_seq.val := this
    omega
  -- The packet and the new segments have no choice yet, so each of them gets its path here.
  have drawn : DrawnAll SPRAY x shown (e.descriptor :: b.fresh) := by
    refine (⟨still.choosing, fun on => still.sprays.trans (moded on), fun on plan is => charted on plan (still.image ▸ is)⟩ : Steers SPRAY x).injected
      E.draws (fun d inside => ?_) ?_
    · rcases List.mem_cons.mp inside with rfl | inside
      · rw [named]; exact run.unnoted there _ (.inr ⟨_, live.1, .inr (congrArg kind kindA), rfl⟩)
      · exact run.unnoted there _ (.inl (unissued _ (List.mem_append_left _ (List.mem_map_of_mem inside))))
    · rw [List.map_cons, List.nodup_cons, named]
      exact ⟨fun inside => (E.absent _ (List.mem_append_left _ inside)).2 rfl, (List.nodup_append.mp E.distinct).1⟩
  have blankAt : ∀ p ∈ b.ids, recordIn (recordsOf h.pfc) p = none ∧ replyIn (optionsOf h.tcp_receivers) p = none ∧
      replyIn (bitmapsOf h.swift_receivers) p = none := by
    intro p inside
    have none' : HostArm.held x ⟨id, .host, slotU.val⟩ p = SideRecords.empty := run.blank there p (unissued p inside) _ mem
    simpa only [HostArm.held, stateAt, Option.bind_some, SideRecords.empty, SideRecords.mk.injEq] using none'
  have rest := E.rest (sentBits := sentBits) real.store came.stored record blankAt
  have logs := E.logs
    (fun _ _ g inside flow u tcp => by
      obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp inside
      obtain ⟨s, inS, g₀, inG, eq, _⟩ := Edges.source still sendersAt here
      obtain ⟨u₀, tcp₀, _⟩ := TcpCounts.same_total eq tcp
      exact full _ (run.fits there a.payload.val (factsOf e.descriptor) (identity_whole came.stored whole)) came.data s inS g₀ inG
        ((congrArg Prod.fst eq).trans flow) ⟨u₀, tcp₀⟩)
    (still.counted.row (bits := sentBits) oldR)
  -- Each new packet meets the channel check of the validator.
  have met : ∀ p ∈ b.ids, ∀ f, packets shown p = some f → Edges.Fits net (factsOf f.descriptor) := by
    intro p inside f at'
    rcases List.mem_append.mp inside with new | new
    · obtain ⟨q, isNew, rfl⟩ := List.mem_map.mp new
      have is := E.fresh q isNew
      rw [at'] at is
      obtain rfl := Option.some.inj is
      exact Segments.fits still single stateAt logs _ isNew
    · obtain ⟨_, g, _, _, _, _, _, _, _, _, found, generator, step, flow, is⟩ := E.later p new
      rw [at'] at is
      obtain rfl := Option.some.inj is
      refine Edges.fits_data still single sendersAt generator ?_ (flow.trans (indexed found generator).symm) (Edges.constant_new step)
      unfold Idle
      rw [(Arrival.minted step).2.2]
      simp
  have fixed : ∀ p ∈ b.ids, ∀ f, packets shown p = some f → fix.identity p = some (factsOf f.descriptor) :=
    fun p inside f at' => run.made there called p _ (identity_whole at' (by
      obtain ⟨d, _, at2, _, kind, _⟩ := E.enters p inside
      obtain rfl := Option.some.inj (at2.symm.trans at')
      rw [show kindOf _ = _ from kind]; decide)) (unissued p inside) (sized _ (met p inside f at'))
  have old : a.payload.val ∉ b.ids := fun inside => (E.absent _ inside).2 rfl
  have entryA : packets shown a.payload.val = some { e with sourceTime := some a.key.time_ns.val } := by
    rw [E.kept _ old]; simp [StoreSpec.Map.put]
  have entryO : ∀ p, p ∉ b.ids → p ≠ a.payload.val → packets shown p = packets x p := by
    intro p old ne
    rw [E.kept _ old]; simp [StoreSpec.Map.put, ne]
  have segments : Segments net shown.tcp_sent_segments := .logs still single stateAt logs
  -- A source that is finished makes nothing, so it stays.
  have renewed : Renewed R.rest (rowTo sentBits x shown slotU.val hN).rest := by
    obtain ⟨selective, receivers, stages, fixed', counted, stands, port, tickers, sacks⟩ := (E.sources sentBits).renewed
      (still.counted.row (bits := sentBits) oldR) boardsE
    rw [← E.erased] at selective receivers stages fixed' counted stands port tickers sacks
    have agrees := (E.sources sentBits).agreed (still.counted.row (bits := sentBits) oldR)
      (fun {q g} look at' => indexed (by
        obtain ⟨i, index, look⟩ := look
        exact ⟨i, by rw [← table_indices table]; exact index, look⟩) at')
      (fun at' at2 flow => sole there stateAt at' at2 flow) (by have old := still.issued.row (bits := sentBits) oldR; rw [← still.image] at old; exact old) boardsE
    rw [← E.erased] at agrees
    refine .sends (fun i g at' idle => ⟨g, ?_, rfl, idle⟩) (fun _ => ?_) fixed' (congrArg recorded selective) rfl receivers
      (fun i g g' at' now tcp => ?_) (.still stands (congrArg waitingOf port) fun n round => (congrArg (turnsOf n) port).trans round)
      ?boards (.of stages) (.still (congrArg (·.val) stages) rfl) tickers sacks
    · have status : g.next_emission.status = .Finished := idle
      have made := (E.sources sentBits).rests (i := i) (g := g) at' (by rw [status]; simp)
      rw [← E.erased] at made
      exact made
    · intro g inside
      change Counted (erase hN).roce_selective g
      rw [selective]; exact counted g inside
    · have flow : g'.flow = g.flow := by
        have := congrArg (·[i]?) fixed'
        simp only [List.getElem?_map] at this
        rw [show (erase hN).generators.val[i]? = some g' from now] at this
        change _ = Option.map fixedOf (h.generators.val[i]?) at this
        rw [show h.generators.val[i]? = some g from at'] at this
        exact congrArg Prod.fst (Option.some.inj this)
      refine ⟨fun waits => ⟨fun free => ?_, fun on => agrees.watched (List.mem_of_getElem? now) (by
        obtain ⟨e, inside, eq⟩ := on
        exact ⟨e, tickers.symm ▸ inside, eq⟩)⟩, fun grows old => ?_⟩
      · have unsent := waits.1 (flow ▸ free)
        have made := (E.sources sentBits).rests (i := i) (g := g) at' (by rw [unsent.1]; simp)
        rw [← E.erased] at made
        obtain rfl := Option.some.inj (made.symm.trans now)
        exact unsent
      · have made := (E.sources sentBits).issued (still.counted.row (bits := sentBits) oldR) boardsE (by change a.target.val < x.image.nodes.val.length; rw [lengths, ← owner]; exact low) (by rw [← E.erased]; exact grows) at'
          (by rw [← E.erased]; exact now) tcp old
        rw [← E.erased] at made
        exact made
    case boards => exact fun _ => agrees
  refine Seats.shown (plan := plan) seats ?apart (filled there) owned ids distinct run.quiet told buf held rest' sync wf live
    mem owner role ?event (by simp [kindA]) (by simp [kindA]) (by simp [kindA]) (fun _ => .inl kindA) ?arrives ?order ?grows E.distinct
    ?counted rfl (brought _ rfl) ?own ?again ?starts ?heads ?home ?onward (run.booked there) (run.carried there) empty batch wires ?does ?wake rest ?waiting
    timers still (drawn.preserves seats.store fun p inside => by
      rw [List.map_cons, named] at inside
      rcases List.mem_cons.mp inside with rfl | new
      · right
        intro f stored
        obtain rfl := Option.some.inj (stored.symm.trans entryA)
        change kindOf e.descriptor.kind ≠ _
        rw [came.data]; decide
      · exact .inl (E.absent p (List.mem_append_left _ new)).1)
    (fun p now => (drawn.noted p now).imp_right fun is => by
      exact (List.Perm.of_eq (E.queue (sentBits := sentBits) (fix.carried a.payload.val a.target.val)).symm).mem_iff.mpr
        (E.order.mem_iff.mpr (List.mem_append_right _ is))) renewed E.flag (by obtain ⟨_, hostsY, _⟩ := E.rows; rw [hostsY]; exact tabled_retable table) segments ?shows ?fit ?laters ?queued ?records
    (E.sources sentBits).due (fun off => nomatch off) ?logs stays cuts (fun o inside is => .inl ?names) run.mode
    ⟨e.descriptor :: b.fresh, E.books, ?books, drawn.drives ?distinct ?data nofun⟩
  case distinct =>
    rw [List.map_cons, List.nodup_cons, named]
    exact ⟨fun inside => (E.absent _ (List.mem_append_left _ inside)).2 rfl, (List.nodup_append.mp E.distinct).1⟩
  case data =>
    intro q inside
    right
    rcases List.mem_cons.mp inside with rfl | isNew
    · exact came.data
    · obtain ⟨f, at', eq⟩ := Option.map_eq_some_iff.mp (E.fresh q isNew)
      obtain ⟨d, _, at2, _, kind, _⟩ := E.enters _ (List.mem_append_left _ (List.mem_map_of_mem isNew))
      rw [at'] at at2
      rw [← eq, Option.some.inj at2]; exact kind
  case books =>
    have marked : ∀ {p}, p ∈ (before.localState ⟨id, .host, slotU.val⟩).marked → p ∈ (before.localState ⟨id, .host, slotU.val⟩).wireCopies :=
      fun inside => ((sync.valid.2.2.2.2.1.marks _ mem).2 _ inside).1
    refine joined_same listed (by rw [List.map_cons, named]; rfl) fun d inside => ?_
    rcases List.mem_cons.mp inside with rfl | isNew
    · refine ⟨by rw [named]; exact identity, ?_⟩
      have gone : a.payload.val ∉ (before.localState ⟨id, .host, slotU.val⟩).marked := fun is => nowhere _ mem (marked is)
      rw [named, came.marked]
      simp [Join.bit, Join.own, plan, planOf, inject, gone]
    · have isId : d.id.val ∈ b.ids := List.mem_append_left _ (List.mem_map_of_mem isNew)
      obtain ⟨f, at', eq⟩ := Option.map_eq_some_iff.mp (E.fresh d isNew)
      obtain ⟨d', _, at2, _, _, plain⟩ := E.enters _ isId
      obtain rfl := Option.some.inj (at'.symm.trans at2)
      obtain rfl : d' = d := eq
      have gone : d'.id.val ∉ (before.localState ⟨id, .host, slotU.val⟩).marked := fun is =>
        unissued _ isId (issued.held _ mem _ (marked is))
      have other : ¬d'.id.val = a.payload.val := fun eq => old (eq ▸ isId)
      refine ⟨fixed _ isId _ at', plain.trans ?_⟩
      simp [Join.bit, Join.own, plan, planOf, inject, gone, other]
  case logs =>
    refine seats.logs unissued E.adds fun d inside => ⟨?_, ?_⟩
    · rcases List.mem_cons.mp inside with rfl | isNew
      · exact ⟨_, (congrArg (packets shown) named).trans entryA, rfl⟩
      · obtain ⟨f, at', eq⟩ := Option.map_eq_some_iff.mp (E.fresh d isNew)
        exact ⟨f, at', congrArg (·.flow) eq⟩
    · exact (List.Perm.of_eq (E.queue (sentBits := sentBits) (fix.carried a.payload.val a.target.val)).symm).mem_iff.mpr
        (E.order.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem (f := fun (q : RustTime.image.PacketDescriptor) => q.id.val) inside)))
  case names =>
    rw [← E.queue (sentBits := sentBits) (fix.carried a.payload.val a.target.val)]
    rcases (E.sources sentBits).names o inside is with same | waits
    · rw [same]
      exact E.order.mem_iff.mpr (List.mem_append_right _ (by rw [named]; exact List.mem_cons_self))
    · rw [E.queue (sentBits := sentBits) (fix.carried a.payload.val a.target.val)]; exact waits
  case apart =>
    refine ⟨fun p old => ?_, fun p f old at' gone => ?_, fun p old gone => ?_⟩
    rotate_right
    · by_cases eq : p = a.payload.val
      · exact absurd (eq ▸ gone) (content_alive came.stored came.alive)
      · unfold content at gone ⊢
        rw [entryO p old eq]; exact gone
    · by_cases eq : p = a.payload.val
      · exact .inr (eq ▸ nowhere)
      · exact .inl (congrArg (Option.map resident) (entryO p old eq))
    · by_cases eq : p = a.payload.val
      · subst eq
        obtain rfl := Option.some.inj (entryA.symm.trans at')
        exact absurd (came.alive.symm.trans gone) (by simp)
      · exact .inl ⟨f, (entryO p old eq).symm.trans at', gone⟩
  case event =>
    intro _
    have data : (image.packetIdentity a.payload.val).kind = .data := by
      rw [listed.packet (identity)]; exact came.data
    refine ⟨?_, .inl ⟨by simp [EventProof.wire, kindA, kind], data⟩⟩
    change (image.packetIdentity a.payload.val).kind.carriesMark
    rw [data]; simp [PacketKind.carriesMark]
  case arrives =>
    refine fun _ => ⟨⟨_, entryA, came.alive⟩, ?_⟩
    change ((packets x a.payload.val).map resident).any Resident.marked = _
    rw [came.stored, ← came.marked]; rfl
  case order =>
    have order := E.order
    rw [E.queue (sentBits := sentBits) (fix.carried a.payload.val a.target.val), named] at order
    refine order.trans (List.Perm.of_eq ?_)
    change _ = h.queue.contents.map (·.val) ++ [a.payload.val] ++ b.fresh.map (·.id.val)
    simp
  case grows => rw [rest]; exact E.grows
  case counted =>
    intro p inside
    obtain ⟨l, r, u⟩ := E.numbered p inside
    rw [lengths] at l r u
    exact ⟨l.trans owner.symm, r, by rw [rest]; exact u⟩
  case own =>
    intro r inside
    obtain ⟨target, plain, kind | kind | kind | ⟨kind, tick⟩⟩ := sent r inside
    · exact .inl ⟨target, plain, .inl kind⟩
    · exact .inl ⟨target, plain, .inr (.inr (.inl kind))⟩
    · exact .inl ⟨target, plain, .inr (.inr (.inr kind))⟩
    · exact .inl ⟨target, plain, .inr (.inl ⟨kind, .inl (tokens.departing still (List.mem_of_getElem? stateAt) tick)⟩)⟩
  case onward =>
    intro r inside is
    obtain ⟨_, _, k | k | ⟨k, _⟩ | ⟨k, _⟩⟩ := sent r inside <;> rw [is] at k <;> cases k
  case again =>
    intro r inside _ _ books
    obtain ⟨first', note⟩ := books
    obtain ⟨_, _, k | k | ⟨k, _⟩ | ⟨k, tick⟩⟩ := sent r inside
    · simp [Recorded.wire, EventProof.wire, k, kind] at first'
    · simp [Recorded.wire, EventProof.wire, k, kind] at first'
    · simp [Recorded.wire, EventProof.wire, k, kind] at first'
    · have token := tokens.departing still (List.mem_of_getElem? stateAt) tick
      simp only [Recorded.wire, EventProof.wire] at note
      rw [token] at note
      simp [Deferred] at note
  case starts =>
    intro p inside
    obtain ⟨d, time, at', flow, kind, _⟩ := E.enters p inside
    have first := starts (identity) (fixed p inside _ at') flow.symm came.data kind
    rw [came.first] at first
    rw [owner]
    exact List.mem_of_mem_head? first
  case heads =>
    intro r inside is
    obtain ⟨_, _, k | k | ⟨_, later⟩ | ⟨k, _⟩⟩ := sent r inside
    · rw [is] at k; cases k
    · rw [is] at k; cases k
    rotate_left
    · rw [is] at k; cases k
    · obtain ⟨d, time, at', flow, kind, _⟩ := E.enters _ (List.mem_append_right _ later)
      have known := fixed _ (List.mem_append_right _ later) _ at'
      refine ⟨by rw [listed.packet known]; exact kind, ?_⟩
      rw [starts (identity) known flow.symm came.data kind, came.first, owner]
  case home =>
    intro _ books
    have := books.1
    simp [EventProof.wire, kindA, kind] at this
  case does =>
    rw [here]
    refine ⟨_, _, b, came.brings, ?_, ?_⟩
    · rw [came.whole]; exact E.sources sentBits
    · rw [came.whole]
  case wake =>
    change hN.tx_ready_pending = (h.tx_ready_pending || idle (hostOf sentBits x slotU.val h))
    rw [idle_host]; exact E.wake
  case waiting =>
    change (line _ (_, (hostOf sentBits x slotU.val h).privateState.waiting) _).2 =
      (line _ (_, (hostOf sentBits x slotU.val h).privateState.waiting) _).1.map _
    rw [waiting_sees]
    have queue := congrArg Prod.fst E.line
    have waiting := congrArg Prod.snd E.line
    refine (waiting.symm.trans ?_)
    refine Eq.trans ?_ (congrArg (List.map _) queue)
    exact List.map_congr_left fun p _ => (seesIn_table sentBits shown p).symm
  case shows =>
    intro p old
    by_cases eq : p = a.payload.val
    · exact .inr (.inr (.inl ⟨arrives, eq.symm⟩))
    · exact .inl (by unfold content; rw [entryO p old eq])
  case fit =>
    intro p inside f at'
    exact sized _ (met p inside f at')
  case laters =>
    intro r inside is later
    obtain ⟨_, _, k | k | ⟨k, _⟩ | ⟨_, tick⟩⟩ := sent r inside
    · rw [is] at k; cases k
    · rw [is] at k; cases k
    · rw [is] at k; cases k
    · have isId : r.event.payload.val ∈ b.ids := List.mem_append_right _ later
      obtain ⟨d, _, at', _, kind, _⟩ := E.enters _ isId
      have token := tokens.departing still (List.mem_of_getElem? stateAt) tick
      rw [listed.packet (fixed _ isId _ at')] at token
      exact nomatch (show kindOf d.kind = .rocePacingTimer from token).symm.trans kind
  case queued =>
    intro p inside
    obtain ⟨f, at', data, new⟩ : ∃ f, packets shown p = some f ∧ kindOf f.descriptor.kind = .data ∧ f.descriptor ∈ e.descriptor :: b.fresh := by
      rcases List.mem_append.mp inside with mine | new
      · obtain rfl : p = a.payload.val := by simpa [plan, planOf, inject, Join.own] using mine
        exact ⟨_, entryA, came.data, List.mem_cons_self⟩
      · obtain ⟨d, _, at', _, kind, _⟩ := E.enters p (List.mem_append_left _ new)
        obtain ⟨q, isNew, rfl⟩ := List.mem_map.mp (show p ∈ b.fresh.map (·.id.val) from new)
        have is := E.fresh q isNew
        rw [at'] at is
        obtain rfl := Option.some.inj is
        exact ⟨_, at', kind, List.mem_cons_of_mem _ isNew⟩
    refine ⟨⟨f, at', ?_⟩, drawn.chosen netY new at'⟩
    simp [SwitchArm.Facts.travels, factsOf, data, PacketKind.deliveryLane]
  case records =>
    intro m _ p
    left
    exact held_host (slot := slotU.val) (t := h) (t' := hN) stateAt own' switches (fun _ _ => by rw [E.pfc])
      (fun _ _ => by rw [E.options]) (fun _ _ => by rw [E.bitmaps])

/-- The arm for a run without per-packet spraying. -/
theorem arrival_arm {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {brings : Raw → Seen}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity) (tokens : Tokens image net) (single : Edges.Single net) (full : Edges.Nonempty net fits)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (starts : ∀ {p q t u}, fix.identity p = some t → fix.identity q = some u → t.flow = u.flow →
      t.kind = .data → u.kind = .data → (course q).head? = (course p).head?)
    (dispatched : ∀ {x y n a old out}, d.ops.dispatch_into x n .HostPacketArrival a old = ok (.Ok (), y, out) →
      ∃ blank, blank.val = [] ∧
        scalar.host.TransitionState.host_packet_arrival false x n a blank = ok (.Ok (), y, out))
    (tabled : ∀ {x s}, reached x s → ∃ t, tableOf x.hosts = some t)
    (lone : ∀ {x s} {i j : Nat} {h k : RustTime.image.HostState} {flow}, reached x s → (states x.hosts)[i]? = some h → (states x.hosts)[j]? = some k →
      TcpTimeout.sends h flow = true → j ≠ i → ∀ g ∈ k.generators.val, g.flow ≠ flow)
    (sole : ∀ {x s} {i p q : Nat} {h : RustTime.image.HostState} {g g'}, reached x s → (states x.hosts)[i]? = some h →
      h.generators.val[p]? = some g → h.generators.val[q]? = some g' → g.flow = g'.flow → p = q)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (comes : ∀ {x s} {a : Raw}, reached x s → project fix.marks a ∈ s.pending → a.kind = .PacketArrival →
      ¬IsHeader x a.payload.val →
      ∃ e, Comes x brings fix.marks course a e)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads false net fits payloads) course fix .HostPacketArrival
      (Queues image (Injects brings fix.marks fix.carried)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Queues image (Injects brings fix.marks fix.carried)) fix.marks .HostPacketArrival :=
  spray_arrival_arm owned ids oracle distinct listed tokens single full nodes small starts dispatched (fun is => by cases is) (fun is => by cases is)
    tabled lone sole filled comes sized run buf held rest'

/-- What the scheduling results need of this arm. -/
theorem arrival_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → SideRecords} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (Queues image (Injects brings marks carried)) :=
  Queues.lawful Injects.once machine

end DispatchProof.HostArm
