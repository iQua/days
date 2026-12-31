import Proof.Dispatch.PairSpares
import Proof.Dispatch.SelectiveTurn

/-! # The frame that a queue pair builds

When the card of the host takes a sender, the sender builds one packet (`pair::frame`). It numbers the packet, counts it, finds
the end of its transmission, and decides what it does after that. `Frames` states this step without the trace, which changes
only the records. `frame_ships` says for the four transports what the step makes and what it keeps: the packet carries the
next id of the host, it lies inside the data of the pair, and the counters of the pair stay in order. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion Sizes FelProof.Live

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- What a sender builds at its turn, and what it leaves. -/
structure Shipment where
  /-- The pair after its turn, its next tick and its timeout. -/
  new : Renewal
  packet : image.PacketDescriptor
  /-- The next number for a packet id of this host, and the number of packets that the host has built. -/
  next : U64
  sourced : U64
  ends : Option image.SwiftHostReceivers
  superseded : Option U64

def Shipment.frame (o : Shipment) : scalar.host.pair.Frame :=
  { data := o.packet, timer_ns := o.new.deadline, superseded_ns := o.superseded, tick_ns := o.new.tick }

/-- The same call without a trace. -/
def untraced (c : scalar.host.pair.Context) : scalar.host.pair.Context := { c with full := false }

/-- **The step of the pair `g` at its turn.** -/
def Frames (c : scalar.host.pair.Context) (link : image.LinkDescriptor) (sel : Option roce_selective.HostSelectiveRoceState)
    (ends : Option image.SwiftHostReceivers) (next sourced : U64) (g : image.FlowGeneratorState) (o : Shipment) : Prop :=
  ∃ rows, scalar.host.pair.frame (untraced c) g (sel, ends) next sourced link ⟨none, none⟩ =
    ok (.Ok o.frame, o.new.generator, (o.new.selective, o.ends), o.next, o.sourced, rows)

theorem Frames.once {c : scalar.host.pair.Context} {link : image.LinkDescriptor}
    {sel : Option roce_selective.HostSelectiveRoceState} {next sourced : U64} {g : image.FlowGeneratorState} {o o' : Shipment}
    {ends : Option image.SwiftHostReceivers}
    (one : Frames c link sel ends next sourced g o) (two : Frames c link sel ends next sourced g o') : o = o' := by
  obtain ⟨_, one⟩ := one
  obtain ⟨_, two⟩ := two
  have e := same (one.symm.trans two)
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, Shipment.frame, scalar.host.pair.Frame.mk.injEq, and_true, true_and] at e
  obtain ⟨⟨a, b, z, c⟩, d, ⟨e, h⟩, f, g, _⟩ := e
  cases o with | mk new _ _ _ _ _ =>
  cases o' with | mk new' _ _ _ _ _ =>
  cases new; cases new'
  simp_all

/-- **What the step makes and keeps.** -/
structure Shipped (c : scalar.host.pair.Context) (sel : Option roce_selective.HostSelectiveRoceState) (next : U64)
    (g : image.FlowGeneratorState) (o : Shipment) : Prop where
  kept : Advanced sel g o.new
  flow : o.packet.flow = g.flow
  plain : o.packet.ecn_marked = false
  /-- The packet has the next id of the host. -/
  id : event.PayloadId.from_node_sequence c.node c.node_count next = ok (some o.packet.id)
  next' : o.next.val = next.val + 1
  /-- The packet lies inside the data of the flow. -/
  made : Edges.Made (fixedOf g).2 o.packet

/-! ## The number of the packet -/

/-- The packet id is the next one of the host. -/
def Numbered (node : event.NodeId) (count next : U64) (id : event.PayloadId) (next' : U64) : Prop :=
  event.PayloadId.from_node_sequence node count next = ok (some id) ∧ next'.val = next.val + 1

/-- Both checked steps of the counters were possible. -/
private theorem numbered {node : event.NodeId} {count next next' : U64} {id : event.PayloadId}
    {o o' : Option _} {r : core.result.Result event.PayloadId scalar.ExecutionError}
    {r' : core.result.Result U64 scalar.ExecutionError} {e e' : scalar.ExecutionError}
    (alloc : scalar.allocate_payload_id node count next = ok o) (named : core.option.Option.ok_or o e = ok r)
    (one : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue id))
    (grown : lift (U64.checked_add next 1#u64) = ok o') (room : core.option.Option.ok_or o' e' = ok r')
    (two : core.result.Result.Insts.CoreOpsTry.branch r' = ok (.Continue next')) : Numbered node count next id next' := by
  cases present one named
  cases present two room
  exact ⟨alloc, plus (same grown)⟩

section
attribute [local irreducible] U64.checked_add

local macro "allocates" f:ident : tactic => `(tactic| (
  unfold $f
  unwind
  all_goals intro id eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact numbered ‹scalar.allocate_payload_id _ _ _ = _› ‹_› ‹_› ‹_› ‹_› ‹_›)))

variable {node : event.NodeId} {count next sourced : U64}

private theorem qp_allocates : Holds (scalar.qp.allocate node count next sourced) fun res =>
    ∀ id, res.1 = .Ok id → Numbered node count next id res.2.1 := by
  allocates scalar.qp.allocate

private theorem hpcc_allocates : Holds (scalar.hpcc.allocate node count next sourced) fun res =>
    ∀ id, res.1 = .Ok id → Numbered node count next id res.2.1 := by
  allocates scalar.hpcc.allocate

private theorem selective_allocates : Holds (scalar.selective.allocate node count next sourced) fun res =>
    ∀ id, res.1 = .Ok id → Numbered node count next id res.2.1 := by
  allocates scalar.selective.allocate

theorem swift_allocates : Holds (scalar.swift.allocate node count next sourced) fun res =>
    ∀ id, res.1 = .Ok id → Numbered node count next id res.2.1 := by
  allocates scalar.swift.allocate

end

/-! ## The four emissions -/

/-- **What the emission of a new packet does to the pair**, apart from its next sequence number. -/
structure Emitted (node : event.NodeId) (count next : U64) (g g' : image.FlowGeneratorState) (una una' : U64) (total : Nat)
    (id : event.PayloadId) (next' : U64) : Prop where
  flow : g'.flow = g.flow
  una : una' = una
  /-- The pair has built no byte past the end of its data. -/
  bytes : g.bytes_emitted.val ≤ total → g'.bytes_emitted.val ≤ total
  numbered : Numbered node count next id next'

private theorem sum {x y z : U64} (run : x + y = ok z) : z.val = x.val + y.val := by
  have value := UScalar.add_equiv x y
  rw [run] at value
  simp only [Result.match.ok] at value
  exact value.2.1

/-- The packet at the next sequence number ends inside the data. -/
private theorem ends {psn size end' : U64} {mtu total : Nat} (value : size.val = min mtu (total - psn.val))
    (moved : psn + size = ok end') (more : psn.val < total) : end'.val ≤ total := by
  have := sum moved
  omega

section
attribute [local irreducible] U64.checked_add scalar.qp.allocate scalar.hpcc.allocate scalar.selective.allocate scalar.swift.allocate

variable {node : event.NodeId} {count next sourced now : U64} {flow : event.FlowId} {g : image.FlowGeneratorState}

private theorem qp_emits {r : image.RoceGenerator} (more : r.next_psn.val < r.pacer.total_bytes.val) :
    Holds (scalar.qp.emit g r next sourced node count now flow) fun res => ∀ e timer, res.1 = .Ok (e, timer) →
      Emitted node count next g res.2.1 r.snd_una res.2.2.1.snd_una r.pacer.total_bytes.val e.payload res.2.2.2.1 := by
  unfold scalar.qp.emit
  refine Holds.bind fun size eq => ?_
  have value := packet_size eq
  unwind
  all_goals intro e timer eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       refine ⟨rfl, rfl, ?_, qp_allocates _ ‹scalar.qp.allocate _ _ _ _ = _› _ (went ‹_›)⟩
       first | exact id | exact fun _ => ends value ‹r.next_psn + _ = ok _› more)

private theorem hpcc_emits {q : hpcc.HpccGenerator} (more : q.next_psn.val < q.pacer.total_bytes.val) :
    Holds (scalar.hpcc.emit g q next sourced node count now flow) fun res => ∀ sent timer, res.1 = .Ok (sent, timer) →
      Emitted node count next g res.2.1 q.snd_una res.2.2.1.snd_una q.pacer.total_bytes.val sent.1.payload res.2.2.2.1 := by
  unfold scalar.hpcc.emit
  refine Holds.bind fun size eq => ?_
  have value := hpcc_payload eq
  unwind
  all_goals intro sent timer eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       refine ⟨rfl, rfl, ?_, hpcc_allocates _ ‹scalar.hpcc.allocate _ _ _ _ = _› _ (went ‹_›)⟩
       first | exact id | exact fun _ => ends value ‹q.next_psn + _ = ok _› more)

private theorem swift_emits {q : image.SwiftGenerator} {bytes packets : U64} (more : q.next_psn.val < q.total_bytes.val) :
    Holds (swift.emit q bytes packets now) fun res => ∀ sent, res.1 = .Ok sent →
      res.2.1.snd_una = q.snd_una ∧ (bytes.val ≤ q.total_bytes.val → res.2.2.1.val ≤ q.total_bytes.val) := by
  unfold swift.emit
  refine Holds.bind fun _ _ => ?_
  split
  · exact Holds.pure nofun
  refine Holds.bind fun size sized => Holds.bind fun _ _ => Holds.bind fun after moved => ?_
  have last := ends (swift_size sized) moved more
  unwind
  all_goals intro sent eq
  all_goals first
    | (simp at eq; done)
    | (refine ⟨rfl, ?_⟩; first | exact id | exact fun _ => last)

/-- **The packet of a Swift pair**, and what its emission does to the pair. -/
private theorem swift_builds {q q' : image.SwiftGenerator} {g' : image.FlowGeneratorState} {parent : event.Event} {next' sourced' : U64}
    {data : image.PacketDescriptor} {timer : Option U64} (more : q.next_psn.val < q.total_bytes.val)
    (run : scalar.swift.frame g q next sourced node count parent flow = ok (.Ok (data, timer), g', q', next', sourced')) :
    g'.flow = g.flow ∧ q'.snd_una = q.snd_una ∧ (g.bytes_emitted.val ≤ q.total_bytes.val → g'.bytes_emitted.val ≤ q.total_bytes.val) ∧
      (data.flow = flow ∧ data.ecn_marked = false) ∧ Numbered node count next data.id next' := by
  unfold scalar.swift.frame at run
  obtain ⟨⟨res, q1, b1, p1⟩, emit, run⟩ := bound run
  dsimp only [uncurry] at run
  cases res with
  | Err e => obtain ⟨_, _, run⟩ := bound run; cases same run
  | Ok sent =>
  obtain ⟨e, timer1⟩ := sent
  dsimp only at run
  obtain ⟨⟨res, n1, s1⟩, alloc, run⟩ := bound run
  dsimp only [uncurry] at run
  cases res with
  | Err e => simp at run
  | Ok id =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨pd, built, run⟩ := bound run
  cases same run
  cases same built
  obtain ⟨una, bytes⟩ := swift_emits more _ emit _ rfl
  exact ⟨rfl, una, bytes, ⟨rfl, rfl⟩, swift_allocates _ alloc _ rfl⟩

/-- **The packet of an HPCC pair.** -/
private theorem hpcc_packet {e : roce.RoceEmission} {wire : U64} {data : image.PacketDescriptor}
    (run : scalar.hpcc.data_packet flow now e wire = ok (.Ok data)) : e.payload = data.id ∧ data.flow = flow ∧ data.ecn_marked = false := by
  unfold scalar.hpcc.data_packet at run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  exact ⟨rfl, rfl, rfl⟩

/-- A new timer has a generation that is not 0. -/
private theorem generation {E : Type} {x v : U64} {o : Option U64} {e : E} {r : core.result.Result U64 E}
    (more : lift (U64.checked_add x 1#u64) = ok o) (some' : core.option.Option.ok_or o e = ok r)
    (go : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : v.val ≠ 0 := by
  have := plus ((same more).trans (present go some'))
  have one : (1#u64 : U64).val = 1 := rfl
  omega

/-- **The emission of a selective pair.** It sends a missing packet, or its first new one. -/
private theorem selective_emits {r : image.RoceGenerator} {s : Record} {total : U64}
    (total' : roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok total) (most : s.high_ord.val ≤ total.val)
    (order : s.una_ord.val ≤ s.high_ord.val) :
    Holds (scalar.selective.emit g r s next sourced node count now flow) fun res => ∀ e timer, res.1 = .Ok (e, timer) →
      res.2.1.flow = g.flow ∧ Kin r res.2.2.1 s res.2.2.2.1 ∧ res.2.2.2.1.high_ord.val ≤ total.val ∧
        Numbered node count next e.payload res.2.2.2.2.1 := by
  unfold scalar.selective.emit
  unwind
  all_goals intro e timer eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       have numbered := selective_allocates _ ‹scalar.selective.allocate _ _ _ _ = _› _ (went ‹_›)
       first
         -- A missing packet moves no counter.
         | exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, le_refl _, id, id⟩, most, numbered⟩
         | (obtain ⟨inside, first⟩ := ordinal_inside total' most ‹roce_selective.next_ordinal _ _ = _›
            have grows : _ = s.high_ord.val + 1 := sum ‹s.high_ord + 1#u64 = ok _›
            have own := congrArg UScalar.val (first ‹_›)
            first
              | (have flies : s.una_ord.val < s.high_ord.val := ‹s.una_ord < s.high_ord›
                 exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, le_refl _, fun _ => by dsimp only; omega, fun old => ⟨old.1, fun left => by
                   have := old.2 left
                   dsimp only; exact ⟨fun _ => by omega, fun _ => this.mpr flies⟩⟩⟩, by dsimp only; omega, numbered⟩)
              | (have started := generation ‹lift (U64.checked_add s.timer_generation 1#u64) = ok _› ‹_› ‹_›
                 exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, le_refl _, fun _ => by dsimp only; omega, fun old => ⟨old.1, fun _ =>
                   ⟨fun _ => by dsimp only; omega, fun _ => started⟩⟩⟩, by dsimp only; omega, numbered⟩)))

end

/-! ## The four frames -/

section Frames

variable {c : scalar.host.pair.Context} {link : image.LinkDescriptor} {sel : Option roce_selective.HostSelectiveRoceState}
  {g g' : image.FlowGeneratorState} {rows rows' : scalar.host.RoceRows} {f : scalar.host.pair.Frame}
  {next sourced next' sourced' : U64}

/-- Without a view of the sender before the step there is no record. -/
private theorem no_record {key : event.EventKey} {node : event.NodeId} {flow : event.FlowId} {kind : roce.RoceSenderKind}
    {class' : U8} {r : image.RoceGenerator} {ends : Option U64} {input : Option image.RoceAckHeader} {emitted : Option roce.RoceEmission} :
    scalar.roce_sender_record key node flow kind class' r ends input emitted none g = ok none := by
  unfold scalar.roce_sender_record
  simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

/-- What the pair does after it has built the packet starts from a pair without a turn. -/
private theorem released {se : image.ScheduledEmission} {b : Bool} {old : image.ScheduledEmission} {armed : Bool}
    (freed : scalar.card.release old armed = ok (se, b)) : se.status ≠ .Finished := by
  cases same freed
  exact nofun

private theorem go_back_n_ships {view : Option image.SwiftHostReceivers} {r r' : image.RoceGenerator} {back} (counted : Counted sel g) (kind : g.kind = .Roce r)
    (absent : scalar.selective.find_sender_mut sel g.flow = ok (none, back)) (waits : scalar.card.waits g = ok true) (own : c.flow = g.flow)
    (run : scalar.host.pair.go_back_n_frame c g r next sourced link rows = ok (.Ok f, g', r', next', sourced', rows')) :
    scalar.host.pair.go_back_n_frame (untraced c) g r next sourced link ⟨none, none⟩ =
        ok (.Ok f, g', r', next', sourced', ⟨none, none⟩) ∧
      f.superseded_ns = none ∧ Shipped c sel next g ⟨⟨g', sel, f.tick_ns, f.timer_ns⟩, f.data, next', sourced', view, f.superseded_ns⟩ := by
  have tally := Edges.roce_tally counted kind absent
  have more : r.next_psn.val < r.pacer.total_bytes.val := by
    have counted := counted
    unfold Counted at counted; rw [kind] at counted
    exact (counted.1 back absent).2.2.2.2 waits
  have keeps := Edges.roce_frame tally.whole _ run
  have made := Edges.roce_new run tally.whole more
  unfold scalar.host.pair.go_back_n_frame at run ⊢
  obtain ⟨before, _, run⟩ := bound run
  obtain ⟨⟨res, g1, r1, n1, s1⟩, emit, run⟩ := bound run
  dsimp only [uncurry] at run
  cases res with
  | Err e => simp at run
  | Ok val =>
  obtain ⟨e, timer⟩ := val
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨o, ctrl⟩, phase, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨res, ending, run⟩ := bound run
  cases res with
  | Err e => simp at run
  | Ok val1 =>
  simp only [bind_ok] at run
  obtain ⟨⟨res, g2, r2⟩, settle, run⟩ := bound run
  dsimp only [uncurry] at run
  cases res with
  | Err e => simp at run
  | Ok tick =>
  simp only [bind_ok] at run
  obtain ⟨o1, _, run⟩ := bound run
  obtain ⟨data, built, run⟩ := bound run
  cases same run
  obtain ⟨flow1, una, bytes, id, grows⟩ := qp_emits more _ emit _ _ rfl
  dsimp only at keeps flow1 una bytes id grows made
  refine ⟨?_, rfl, ?_⟩
  · have silent : scalar.pfc.host.snapshot (untraced c).full g r = ok none := by simp [scalar.pfc.host.snapshot, untraced]
    rw [silent, bind_ok, show scalar.qp.emit _ _ _ _ (untraced c).node (untraced c).node_count (untraced c).parent.key.time_ns
      (untraced c).flow = _ from emit, bind_ok]
    dsimp only [uncurry]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [freed, bind_ok]
    dsimp only [uncurry]
    rw [show scalar.pfc.host.phase_one (untraced c).parent (untraced c).flow (untraced c).full _ _ = _ from phase_quiet phase, bind_ok]
    dsimp only [uncurry]
    rw [show scalar.host.pair.end_ns _ (untraced c).parent.key.time_ns _ = _ from ending, bind_ok]
    simp only [bind_ok]
    rw [show scalar.qp.settle _ _ _ (untraced c).stop_time_ns = _ from settle, bind_ok]
    dsimp only [uncurry]
    simp only [bind_ok]
    rw [no_record, bind_ok, show scalar.qp.data (untraced c).flow (untraced c).parent.key.time_ns _ = _ from built, bind_ok]
  · obtain ⟨armed, rfl, kind1, S⟩ := roce_settles settle
    cases same built
    exact ⟨(roce_kept counted kind absent keeps una kind1 S flow1 bytes fun idle => absurd idle (released freed)).advanced,
      own, rfl, id, grows, by unfold fixedOf; rw [kind]; exact made⟩

private theorem selective_ships {view : Option image.SwiftHostReceivers} {r r' : image.RoceGenerator} {s s' : Record} {ctrl ctrl' : Option nscc.NsccSender}
    {back} (counted : Counted sel g) (kind : g.kind = .Roce r)
    (found : scalar.selective.find_sender_mut sel g.flow = ok (some (s, ctrl), back)) (own : c.flow = g.flow)
    (run : scalar.host.pair.selective_frame c g r s ctrl next sourced link rows =
      ok (.Ok f, g', r', s', ctrl', next', sourced', rows')) :
    scalar.host.pair.selective_frame (untraced c) g r s ctrl next sourced link ⟨none, none⟩ =
        ok (.Ok f, g', r', s', ctrl', next', sourced', ⟨none, none⟩) ∧
      f.superseded_ns = none ∧ Shipped c sel next g ⟨⟨g', back (some (s', ctrl')), f.tick_ns, f.timer_ns⟩, f.data, next', sourced', view, f.superseded_ns⟩ := by
  obtain ⟨total, count, C, order, timed⟩ : ∃ total, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok total ∧
      Counts (Idle g) s.high_ord.val s.una_ord.val total.val ∧ s.una_ord.val ≤ s.high_ord.val ∧ Timed r s := by
    have counted := counted
    unfold Counted at counted; rw [kind] at counted
    exact counted.2 _ _ found
  have made := Edges.selective_new run fun ord chosen => ordinal_starts count (ordinal_inside count C.within chosen).1
  unfold scalar.host.pair.selective_frame at run ⊢
  obtain ⟨before, _, run⟩ := bound run
  obtain ⟨⟨res, g1, r1, t1, n1, s1⟩, emit, run⟩ := bound run
  dsimp only [uncurry] at run
  cases res with
  | Err e => simp at run
  | Ok val =>
  obtain ⟨e, timer⟩ := val
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨o, dc⟩, phase, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨res, ending, run⟩ := bound run
  cases res with
  | Err e => simp at run
  | Ok val1 =>
  simp only [bind_ok] at run
  obtain ⟨⟨ctrl1, put⟩, framed, run⟩ := bound run
  have shape : ∀ c', (put c').isSome = ctrl.isSome := by
    cases ctrl with
    | none => cases same framed; exact fun _ => rfl
    | some _ =>
      unfold scalar.selective.framed at framed
      obtain ⟨_, _, framed⟩ := bound framed
      obtain ⟨_, _, framed⟩ := bound framed
      cases same framed; exact fun _ => rfl
  dsimp only [uncurry] at run
  obtain ⟨⟨res, g2, r2, ctrl2⟩, settle, run⟩ := bound run
  dsimp only [uncurry] at run
  cases res with
  | Err e => simp at run
  | Ok tick =>
  simp only [bind_ok] at run
  obtain ⟨o1, _, run⟩ := bound run
  obtain ⟨data, built, run⟩ := bound run
  cases same run
  obtain ⟨flow1, kin, most, id, grows⟩ := selective_emits count C.within order _ emit _ _ rfl
  dsimp only at flow1 kin most id grows made
  refine ⟨?_, rfl, ?_⟩
  · have silent : scalar.selective.snapshot (untraced c).full g r s = ok none := by simp [scalar.selective.snapshot, untraced]
    rw [silent, bind_ok, show scalar.selective.emit _ _ _ _ _ (untraced c).node (untraced c).node_count (untraced c).parent.key.time_ns
      (untraced c).flow = _ from emit, bind_ok]
    dsimp only [uncurry]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [freed, bind_ok]
    dsimp only [uncurry]
    rw [show scalar.pfc.host.phase_one (untraced c).parent (untraced c).flow (untraced c).full _ _ = _ from phase_quiet phase, bind_ok]
    dsimp only [uncurry]
    rw [show scalar.host.pair.end_ns _ (untraced c).parent.key.time_ns _ = _ from ending, bind_ok]
    simp only [bind_ok]
    rw [framed, bind_ok]
    dsimp only [uncurry]
    rw [show scalar.selective.settle _ _ _ _ _ (untraced c).stop_time_ns = _ from settle, bind_ok]
    dsimp only [uncurry]
    simp only [bind_ok]
    rw [show scalar.qp.data (untraced c).flow (untraced c).parent.key.time_ns _ = _ from built, bind_ok]
  · obtain ⟨_, armed, rfl, kind1, S⟩ := selective_settles settle
    cases same built
    refine ⟨(selective_moved (r1 := { r1 with controller := dc, pacer_armed := armed }) counted kind found (shape ctrl2)
      ⟨kin.token, kin.mtu, kin.total, kin.flow, kin.una, kin.order, kin.timed⟩
      (fun n is _ => by cases same (count.symm.trans is); exact most) kind1 S flow1 fun idle => absurd idle (released freed)).1,
      own, rfl, id, grows, by unfold fixedOf; rw [kind]; exact made⟩

/-- **The frame of a pair**, for the four transports: the trace changes only the records, and what the step makes and keeps. -/
theorem frame_ships {sel' : Option roce_selective.HostSelectiveRoceState} (counted : Counted sel g)
    (waits : scalar.card.waits g = ok true) (own : c.flow = g.flow)
    (other : ∀ h, g.kind ≠ .Falcon h) (view : Option image.SwiftHostReceivers) {ends ends' : Option image.SwiftHostReceivers}
    (run : scalar.host.pair.frame c g (sel, ends) next sourced link rows = ok (.Ok f, g', (sel', ends'), next', sourced', rows')) :
    let o : Shipment := ⟨⟨g', sel', f.tick_ns, f.timer_ns⟩, f.data, next', sourced', view, f.superseded_ns⟩
    ends' = ends ∧ f.superseded_ns = none ∧ Frames c link sel view next sourced g o ∧ Shipped c sel next g o := by
  unfold Frames
  unfold scalar.host.pair.frame at run ⊢
  cases kind : g.kind <;> simp only [kind, uncurry] at run ⊢
  case Falcon h => exact (other h kind).elim
  case Roce r =>
    obtain ⟨⟨o, back⟩, found, run⟩ := bound run
    rw [show scalar.selective.find_sender_mut sel (untraced c).flow = _ from found, bind_ok]
    rw [own] at found
    dsimp only [uncurry] at run ⊢
    cases o with
    | none =>
      obtain ⟨⟨r1, g1, q1, n1, s1, rows1⟩, ran, run⟩ := bound run
      dsimp only [uncurry] at run
      cases same run
      obtain ⟨quiet, superseded, ships⟩ := go_back_n_ships (view := view) counted kind found waits own ran
      refine ⟨rfl, superseded, ⟨_, by dsimp only; rw [quiet, bind_ok]; rfl⟩, ?_⟩
      rw [unchanged found]; exact ships
    | some s =>
      obtain ⟨s, ctrl⟩ := s
      obtain ⟨⟨r1, g1, q1, t1, ctrl1, n1, s1, rows1⟩, ran, run⟩ := bound run
      dsimp only [uncurry] at run
      cases same run
      obtain ⟨quiet, superseded, ships⟩ := selective_ships (view := view) counted kind found own ran
      exact ⟨rfl, superseded, ⟨_, by dsimp only; rw [quiet, bind_ok]; rfl⟩, ships⟩
  case Swift q =>
    obtain ⟨counts, whole⟩ := Edges.swift_whole counted kind
    have more : q.next_psn.val < q.total_bytes.val := by
      have counted := counted
      unfold Counted at counted; rw [kind] at counted
      exact counted.2.2.2 waits
    obtain ⟨⟨res, g1, q1, n1, s1⟩, build, run⟩ := bound run
    rw [show scalar.swift.frame _ _ _ _ (untraced c).node (untraced c).node_count (untraced c).parent (untraced c).flow = _ from build, bind_ok]
    dsimp only [uncurry] at run ⊢
    cases res with
    | Err e => simp at run
    | Ok val =>
    obtain ⟨data, timer⟩ := val
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
    obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
    rw [freed, bind_ok]
    dsimp only [uncurry] at run ⊢
    obtain ⟨res, ending, run⟩ := bound run
    rw [show scalar.host.pair.end_ns _ (untraced c).parent.key.time_ns _ = _ from ending, bind_ok]
    cases res with
    | Err e => simp at run
    | Ok val1 =>
    simp only [bind_ok] at run ⊢
    obtain ⟨⟨res, g2, q2⟩, settle, run⟩ := bound run
    rw [show scalar.swift.settle _ _ _ (untraced c).stop_time_ns = _ from settle, bind_ok]
    dsimp only [uncurry] at run ⊢
    cases res with
    | Err e => simp at run
    | Ok tick =>
    simp only [bind_ok] at run ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : f = { data, timer_ns := timer, superseded_ns := none, tick_ns := tick } ∧ g2 = g' ∧ sel = sel' ∧ ends = ends' ∧ n1 = next' ∧ s1 = sourced' := by
      split at run
      · obtain ⟨_, _, run⟩ := bound run
        cases same run; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases same run; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, rfl, ⟨_, ite_eq_right (by simp [untraced])⟩, ?_⟩
    have keeps := Edges.swift_frame whole _ build
    have made := Edges.swift_new build whole more
    obtain ⟨armed, rfl, kind1, S⟩ := swift_settles settle
    obtain ⟨flow1, una, bytes, made', id, grows⟩ := swift_builds more build
    exact ⟨(swift_kept (q1 := { q1 with pacer_armed := armed }) counted kind keeps una kind1 S flow1 bytes fun idle => absurd idle (released freed)).advanced,
      made'.1.trans own, made'.2, id, grows, by unfold fixedOf; rw [kind]; exact made⟩
  case Hpcc q =>
    have tally := Edges.hpcc_tally counted kind
    have more : q.next_psn.val < q.pacer.total_bytes.val := by
      have counted := counted
      unfold Counted at counted; rw [kind] at counted
      exact counted.2.2.2.2 waits
    obtain ⟨⟨res, g1, q1, n1, s1⟩, emit, run⟩ := bound run
    rw [show scalar.hpcc.emit _ _ _ _ (untraced c).node (untraced c).node_count (untraced c).parent.key.time_ns (untraced c).flow = _
      from emit, bind_ok]
    dsimp only [uncurry] at run ⊢
    cases res with
    | Err e => simp at run
    | Ok val =>
    obtain ⟨⟨e, wire⟩, timer⟩ := val
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
    obtain ⟨res, built, run⟩ := bound run
    rw [show scalar.hpcc.data_packet (untraced c).flow (untraced c).parent.key.time_ns _ _ = _ from built, bind_ok]
    cases res with
    | Err e => simp at run
    | Ok data =>
    simp only [bind_ok] at run ⊢
    obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
    rw [freed, bind_ok]
    dsimp only [uncurry] at run ⊢
    obtain ⟨res, ending, run⟩ := bound run
    rw [show scalar.host.pair.end_ns _ (untraced c).parent.key.time_ns _ = _ from ending, bind_ok]
    cases res with
    | Err e => simp at run
    | Ok val1 =>
    simp only [bind_ok] at run ⊢
    obtain ⟨⟨res, g2, q2⟩, settle, run⟩ := bound run
    rw [show scalar.hpcc.settle _ _ (untraced c).parent.key.time_ns _ (untraced c).stop_time_ns = _ from settle, bind_ok]
    dsimp only [uncurry] at run ⊢
    cases res with
    | Err e => simp at run
    | Ok tick =>
    simp only [bind_ok] at run ⊢
    cases same run
    refine ⟨rfl, rfl, ⟨_, rfl⟩, ?_⟩
    have keeps := Edges.hpcc_emit tally.whole _ emit
    have made := Edges.hpcc_new emit built tally.whole more
    obtain ⟨armed, rfl, kind1, S⟩ := hpcc_settles settle
    obtain ⟨flow1, una, bytes, id, grows⟩ := hpcc_emits more _ emit _ _ rfl
    obtain ⟨named, plain⟩ := hpcc_packet built
    dsimp only at id
    rw [named] at id
    exact ⟨(hpcc_kept (q1 := { q1 with pacer_armed := armed }) counted kind keeps una kind1 S flow1 bytes fun idle => absurd idle (released freed)).advanced,
      plain.1.trans own, plain.2, id, grows, by unfold fixedOf; rw [kind]; exact made⟩
  all_goals
    obtain ⟨_, _, run⟩ := bound run
    cases same run

end Frames

end DispatchProof.HostArm
