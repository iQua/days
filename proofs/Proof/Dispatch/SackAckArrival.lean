import Proof.Dispatch.ArrivalRoute
import Proof.Dispatch.AckStepped
import Proof.Dispatch.SackCalled

/-! # The SACK case of an acknowledgment

`sack_ack_arrival` is the whole arm for an acknowledgment at a sender with a SACK row, from the shipped `host_remote_arrival` to the run. `AckStep.Stepped` gives it the step, with and without BBR. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpSend (issues issues_due)
open TcpTimeout (sends)

variable {sentBits : SentBits}

/-- The reply of a host with one reply. -/
private theorem one_reply (id : event.PayloadId) (r : Option RustTime.image.SackReply) :
    OnSpec.Sack.readOption ⟨(r.map (id, ·)).toList⟩ id = r := by cases r <;> simp [OnSpec.Sack.readOption]

/-- No call changes the size of a flow. -/
theorem Positive.still {net : RustTime.image.SimulationImage} {x : Rust} (all : Positive net) (still : Still net x)
    {h : RustTime.image.HostState} (host : h ∈ states x.hosts) {g : RustTime.image.FlowGeneratorState}
    (sender : g ∈ h.generators.val) {t : RustTime.image.TcpGenerator} (kind : g.kind = .Tcp t) : 0 < t.total_bytes.val := by
  have one : h.generators.val.map fixedOf ∈ (senders x).map (·.map fixedOf) :=
    List.mem_map_of_mem (List.mem_map_of_mem host)
  rw [still.fixed] at one
  obtain ⟨h0, host0, eq⟩ := List.mem_map.mp one
  have two : fixedOf g ∈ h.generators.val.map fixedOf := List.mem_map_of_mem sender
  rw [← eq] at two
  obtain ⟨g0, sender0, eq⟩ := List.mem_map.mp two
  obtain ⟨t0, kind0, total⟩ := TcpCounts.same_total eq kind
  rw [← total]; exact all h0 host0 g0 sender0 t0 kind0

/-- Both forms of an acknowledgment reach the SACK sender. -/
private theorem tried {HPCC SPRAY : Bool} {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {blank out : Children}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {s : RustTime.image.HostState} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (stored : packets x a.payload.val = some e)
    (role : sackRole e.descriptor.kind = some true) (host : (states x.hosts)[node.state_slot.val]? = some s)
    (hit : sacked s.tcp_receivers e.descriptor.flow true = true)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY true x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.try_sack_arrival SPRAY x node a e.descriptor blank = ok (.Ok true, y, out) := by
  have never : scalar.sack.TransitionState.sack_endpoint x node e.descriptor.flow true ≠ ok (.Ok false) := by
    intro miss
    obtain ⟨s', there, no⟩ := sacked_host whole miss
    obtain rfl := Option.some.inj (there.symm.trans host)
    rw [hit] at no; cases no
  cases kind : e.descriptor.kind <;> rw [kind] at role <;> try (cases role; done)
  · obtain ⟨_, _, ⟨_, ran⟩ | ⟨miss, _⟩⟩ := tcp_ack_routed store stored kind run
    · exact ran
    · exact absurd miss never
  · obtain ⟨_, _, ⟨_, ran⟩ | ⟨miss, _⟩⟩ := tcp_sack_ack_routed store stored kind run
    · exact ran
    · exact absurd miss never

/-- **The arm for an acknowledgment at a SACK sender.** -/
theorem sack_ack_arrival {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : ArrivalRoutes d HPCC SPRAY reached)
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers) (positive : Positive net)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (includes : ∀ {input a plan timer}, sackAckReplies fix.content fix.carried .host input a plan timer → replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (given : Fits image net reached) (begin' : Starting SPRAY image net course fix.identity reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival SackAck := by
  intro x shown before n arm a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  obtain ⟨_, _, real, _, _, on, _, issued, _, there⟩ := sync.valid
  have still := run.still there
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes sync mem role ran
  obtain ⟨e, s, stored, role', hostX, hit⟩ := case
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran := tried real.whole real.store stored role' hostX hit ran
  have inside := List.mem_of_getElem? hostX
  have boards := at_host still.boarded hostX
  obtain ⟨w, z, y1, out1, s0, s1, h', i, b, position, nodes, plan, superseded, ended, events, ready, C, act⟩ :=
    sack_called real.whole real.store own role' (fun {s2 i h1 position nodes step} there slot first run c is => by
      obtain rfl := Option.some.inj (there.symm.trans hostX)
      obtain ⟨g, t0, generator, kind0⟩ := BbrCall.ran_sender run
      obtain ⟨a, _, _, _, _, _, _, _, _, _, _, W, _⟩ := AckStep.paced_went generator kind0 (found_flow still hostX slot first generator)
        (at_host still.counted hostX g (List.mem_of_getElem? generator)) boards run
      rw [(W.departs is).1]
      exact ⟨rfl, rfl⟩) ran
  obtain rfl : s0 = s := Option.some.inj (C.taken.host.symm.trans hostX)
  have T0 := C.taken
  have L := C.left
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have brought' := (brought run there live.1 call stored).1
  have whole : kindOf e.descriptor.kind ≠ .roceTrimmed := by
    cases k : e.descriptor.kind <;> rw [k] at role' <;> first | (simp [kindOf]; done) | cases role'
  have packet := listed.packet (run.known there _ _ (identity_whole stored whole))
  have feedback : (image.packetIdentity a.payload.val).kind = .feedback := by
    rw [packet]; change kindOf e.descriptor.kind = _
    cases k : e.descriptor.kind <;> rw [k] at role' <;> first | rfl | cases role'
  have flowOf : (image.packetIdentity a.payload.val).flow = e.descriptor.flow.val := by rw [packet]; rfl
  obtain ⟨g, t, generator, kind0⟩ := C.hears.sender
  have sender := List.mem_of_getElem? generator
  have mine : g.flow = e.descriptor.flow := found_flow still hostX C.slot C.first generator
  have counts := at_host still.counted hostX g sender
  let src : scalar.tcp.Source := { node := n.id, nodes := nodes, flow := e.descriptor.flow, now := a.key.time_ns }
  -- The ids of the packets of a state are below the counter of their node.
  have nodesX : x.image.nodes.val.length = image.nodes.length := by rw [still.image]; exact begin'.nodes
  have low : a.target.val < x.image.nodes.val.length := by rw [nodesX, ← owner]; exact begin'.small _ mem
  have small : src.node.val < src.nodes.val := by
    change n.id.val < nodes.val; rw [C.size, own]; exact low
  obtain ⟨⟨g', t', kept, W⟩, leaves⟩ := C.hears.stepped generator kind0 mine rfl role' hit counts boards small (positive.still still inside sender kind0)
  let m := descriptor n
  have hostKind : m.kind = .host := (Prod.mk.inj role).1.symm
  have came : Arrives (project fix.marks a) := .inl (by change kind a.kind = _; rw [call]; rfl)
  have older : ∀ o ∈ s0.queue.contents, o.val % x.image.nodes.val.length = a.target.val →
      o.val / x.image.nodes.val.length < s0.next_payload_seq.val := by
    intro o waits home
    rw [nodesX] at home ⊢
    by_contra not
    exact new_id mem hostKind sync hostX (home.trans owner.symm) (Nat.not_lt.mp not) (issued.held m mem _ (held_queue mem hostKind sync hostX waits))
  have differs : ∀ p, p % x.image.nodes.val.length = a.target.val →
      s0.next_payload_seq.val ≤ p / x.image.nodes.val.length → p ≠ a.payload.val := by
    intro p home low' eq
    rw [nodesX] at home low'
    exact new_id mem hostKind sync hostX (home.trans owner.symm) low' (eq ▸ issued.flying _ live.1 came)
  -- The host after the step and its segments.
  obtain ⟨table0, table, mode0, rows', receivers', lives, frame⟩ := W.frame
  obtain ⟨q', pending, seq, shape⟩ : ∃ q pending seq, h' = { s0 with
        generators := s0.generators.set position g', stages := b.stages, tcp_receivers := .WithSack table, next_payload_seq := s1.next_payload_seq
        sourced_packets := s1.sourced_packets, queue := q, tx_ready_pending := pending, next_origin_seq := seq } := by
    obtain ⟨q, pending, seq, port⟩ := L.port
    exact ⟨q, pending, seq, by rw [port, frame]⟩
  have gens1 : s1.generators = s0.generators.set position g' := by rw [frame]
  have stages1 : s1.stages = s0.stages := by rw [frame]
  have queue1 : s1.queue = s0.queue := by rw [frame]
  have sel1 : s1.roce_selective = s0.roce_selective := by rw [frame]
  have busy1 : s1.in_service = s0.in_service ∧ s1.tx_ready_pending = s0.tx_ready_pending ∧ s1.next_origin_seq = s0.next_origin_seq := by
    rw [frame]; exact ⟨rfl, rfl, rfl⟩
  have gens : h'.generators = s0.generators.set position g' := by rw [shape]
  have next' : h'.next_payload_seq = s1.next_payload_seq := by rw [shape]
  have pfc : h'.pfc = s0.pfc := by rw [shape]
  have sel : h'.roce_selective = s0.roce_selective := by rw [shape]
  have tables : h'.tcp_receivers = .WithSack table := by rw [shape]
  have tables1 : s1.tcp_receivers = .WithSack table := by rw [frame]
  have writes : h'.generators.val = s0.generators.val.set position.val g' := by rw [gens]; exact alloc.vec.Vec.set_val_eq ..
  have grows : s0.next_payload_seq.val ≤ h'.next_payload_seq.val := by rw [next']; exact W.grows
  have each : ∀ p ∈ plan.packets.val, p.flow = e.descriptor.flow ∧ (∃ d, p.kind = .TcpData d) ∧ p.ecn_marked = false ∧
      TcpLedger.Inside t.total_bytes p ∧ p.id.val % x.image.nodes.val.length = a.target.val ∧
        s0.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧ p.id.val / x.image.nodes.val.length < h'.next_payload_seq.val := by
    intro p is
    obtain ⟨a1, a2, a3, a4, home, above, below⟩ := W.each p is
    rw [← C.size, next']
    exact ⟨a1, a2, a3, a4, home.trans (congrArg (·.val) own), above, below⟩
  have minted : ∀ p ∈ plan.packets.val, p.id.val % image.nodes.length = a.target.val ∧
      s0.next_payload_seq.val ≤ p.id.val / image.nodes.length ∧ p.id.val / image.nodes.length < h'.next_payload_seq.val := by
    rw [← nodesX]; exact fun p is => (each p is).2.2.2.2
  -- What the starts need stays.
  have K1 : Keeps' s0.roce_selective (boardOf x s0 i noCauses) (boardOf x s1 i noCauses) :=
    (Keeps'.sender (sel := s0.roce_selective) (b := boardOf x s0 i noCauses) (position := position) generator W.fixed
      (fun idle => (W.idle idle).2) (fun _ => W.counted) (fun _ _ rests => by
        have now := W.rest rests
        unfold AtRest WithBbr at now ⊢
        rw [W.tickers] at now; exact now)
      (standing_plain W.fixed (by rw [grid, kind0]))).alike ⟨rfl, rfl, rfl, rfl⟩ ⟨gens1, stages1, rfl, W.tickers⟩
  let i' : stage_index.HostStageSlot := { i with index := b.index }
  have senders2 : h'.generators = b.senders := by rw [gens, C.ended.senders]; exact gens1.symm
  have stages2 : h'.stages = b.stages := by rw [shape]
  have K : Keeps' s0.roce_selective (boardOf x s0 i noCauses) (boardOf y1 h' i' b.causes) :=
    (K1.trans (sel1 ▸ C.keeps)).alike ⟨rfl, rfl, rfl, rfl⟩ ⟨senders2, stages2, rfl, by
      rw [C.keeps.tickers]; change tickersOf (scores h'.tcp_receivers) = tickersOf (scores s1.tcp_receivers); rw [tables, tables1]⟩
  have fixed : h'.generators.val.map fixedOf = s0.generators.val.map fixedOf := K.fixed
  obtain ⟨hs, cs, rfl, stateZ, slotsZ, formZ, cancels⟩ := C.state
  have moved : HostMoved x y1 n.state_slot.val h' i' := by
    refine ⟨?_, (congrArg Prod.fst L.slots).trans slotsZ, (congrArg Prod.snd L.slots).trans formZ, ?_⟩
    · refine L.hosts.trans ?_
      change (states hs).set _ _ = _
      rw [stateZ, List.set_set]
    · obtain ⟨o1, o2, o3, o4, o5, _, o7⟩ := L.other
      exact ⟨o1.trans T0.whole, o2.trans T0.net, o3.trans T0.switches.1, o4.trans T0.switches.2.1, o5.trans T0.switches.2.2, o7.trans T0.flag⟩
  have ledger : y1.tcp_sent_segments = x.tcp_sent_segments := L.segments.trans T0.ledger
  have ends : StoreSpec.drop (packets x) a.payload.val false = .ok (packets w) := named ▸ T0.ends
  have H : Holds' w y1 a plan.packets.val := ⟨L.holds.store, L.holds.fresh, L.holds.kept, L.holds.distinct, L.holds.lengths⟩
  have joined : (∀ o ∈ s0.queue.contents, ∀ p ∈ plan.packets.val, o.val ≠ p.id.val) →
      (h'.queue.contents.map (·.val), (h'.queue.contents.map (·.val)).map (seesIn (packets y1))) =
        line a.key.time_ns (s0.queue.contents.map (·.val), (s0.queue.contents.map (·.val)).map (seesIn (packets w))) plan.packets.val := by
    have joins := L.line
    dsimp only at joins
    rw [queue1] at joins
    exact joins
  -- The replies and the records of the queue stay. The arriving packet waits in no queue.
  have perm : (h'.queue.contents.map (·.val)).Perm (s0.queue.contents.map (·.val) ++ plan.packets.val.map (·.id.val)) := by
    have lined := joined fun o waits p is eq => by
      obtain ⟨_, _, _, _, home, low', _⟩ := each p is
      exact absurd (older o waits (eq ▸ home)) (Nat.not_lt.mpr (eq ▸ low'))
    rw [show h'.queue.contents.map (·.val) = _ from congrArg Prod.fst lined]
    exact line_perm (by simp)
  have unmarked : ∀ r ∈ plan.packets.val, recordIn (recordsOf s0.pfc) r.id.val = none ∧ replyIn (optionsOf s0.tcp_receivers) r.id.val = none ∧
      replyIn (bitmapsOf s0.swift_receivers) r.id.val = none := by
    intro r is
    have none' : HostArm.held x (descriptor n) r.id.val = SideRecords.empty :=
      run.blank there _ (new_id mem hostKind sync hostX ((minted r is).1.trans owner.symm) (minted r is).2.1) _ mem
    unfold HostArm.held at none'
    rw [show (descriptor n).kind = .host from hostKind] at none'
    dsimp only at none'
    rw [show (states x.hosts)[(descriptor n).stateSlot]? = some s0 from hostX] at none'
    simpa only [SideRecords.empty, SideRecords.mk.injEq, Option.bind_some] using none'
  have sharedRows : h'.swift_receivers = s0.swift_receivers := by rw [shape]
  have bitmaps : SwitchArm.visible (h'.queue.contents.map (·.val)) (bitmapsOf h'.swift_receivers) =
      SwitchArm.visible (s0.queue.contents.map (·.val)) (bitmapsOf s0.swift_receivers) := by
    rw [sharedRows]; exact shown_joined (replyIn (bitmapsOf s0.swift_receivers)) perm fun r is => (unmarked r is).2.2
  have live' : ∀ q, q ≠ a.payload.val → replyIn (optionsOf h'.tcp_receivers) q = replyIn (optionsOf s0.tcp_receivers) q := by
    intro q other
    rw [tables, mode0]
    exact lives q (by rw [named]; exact other)
  have away := not_waiting mem hostKind sync hostX live.1 (by rw [call]; rfl)
  have records : SwitchArm.shown (h'.queue.contents.map (·.val)) (recordsOf h'.pfc) =
      SwitchArm.shown (s0.queue.contents.map (·.val)) (recordsOf s0.pfc) := by
    rw [pfc]; exact shown_joined (recordIn (recordsOf s0.pfc)) perm fun r is => (unmarked r is).1
  have options : SwitchArm.visible (h'.queue.contents.map (·.val)) (optionsOf h'.tcp_receivers) =
      SwitchArm.visible (s0.queue.contents.map (·.val)) (optionsOf s0.tcp_receivers) := by
    refine (shown_joined (replyIn (optionsOf h'.tcp_receivers)) perm fun r is => ?_).trans ?_
    · rw [live' _ (differs _ (each r is).2.2.2.2.1 (each r is).2.2.2.2.2.1)]; exact (unmarked r is).2.1
    · funext p
      unfold SwitchArm.visible
      by_cases waits : p ∈ s0.queue.contents.map (·.val)
      · rw [ite_eq_left waits, ite_eq_left waits]; exact live' p fun eq => away (eq ▸ waits)
      · rw [ite_eq_right waits, ite_eq_right waits]
  have fitsS := (List.getElem?_eq_some_iff.mp hostX).1
  have host1 : (states y1.hosts)[n.state_slot.val]? = some h' := by rw [moved.hosts, List.getElem?_set_self fitsS]
  have index1 : (indices y1.hosts)[n.state_slot.val]? = some i' := by
    rw [moved.slots, List.getElem?_set_self (List.getElem?_eq_some_iff.mp C.slot).1]
  have agreed : Boarded s0.generators.val (scores s0.tcp_receivers) → Boarded h'.generators.val (scores h'.tcp_receivers) := fun old => by
    rw [tables, writes, ← tables1]
    exact W.boards _ _ old generator fun j g1 at' flow => (OneSender.still begin'.lone still hostX hostX at' generator (flow.trans mine.symm)).2
  have supplied := (supplied_start mem hostKind begin'.nodes begin'.small begin'.lone sync still hostX C.slot).moved moved H.store sel K
    (agreed boards) C.keyed (ledger ▸ still.sent.order) fun o waits home => by
      rcases List.mem_append.mp (perm.mem_iff.mp (List.mem_map_of_mem (f := fun o : event.PayloadId => o.val) waits)) with was | new
      · obtain ⟨o', waits', eq⟩ := List.mem_map.mp was
        rw [← eq] at home ⊢
        exact (older o' waits' (home.trans owner)).trans_le grows
      · obtain ⟨p, is, eq⟩ := List.mem_map.mp new
        rw [← eq]; exact (each p is).2.2.2.2.2.2
  obtain ⟨c, ms, q, last, S⟩ := stages_started supplied own host1 index1 (stage_releases act)
  have E := S.ends host1 index1
  have rests := rest_after (sentBits := sentBits) (indices := indices y1.hosts) (ledger := x.tcp_sent_segments)
    (ledger' := y1.tcp_sent_segments) (net := x.image) (slot := n.state_slot.val) (s := s0) (s' := h') records options bitmaps
    (flows_of generator gens W.flow)
  have single := OneSender.single begin'.lone
  have distinct0 := given.distinct still inside
  have distinct1 := flows_apart fixed distinct0
  have before' : armedOf s0.roce_selective g = t.active_timer.map shown' := by unfold armedOf; rw [kind0]; rfl
  have after' : armedOf s0.roce_selective g' = t'.active_timer.map shown' := by unfold armedOf; rw [W.kind]; rfl
  have notes : TcpBurst.Notes s0.generators.val x.tcp_sent_segments y1.tcp_sent_segments plan.packets.val := by rw [ledger]; exact .refl _ _ _
  have data : ∀ p ∈ plan.packets.val, p.ecn_marked = false ∧ sends s0 p.flow = true ∧ kindOf p.kind = .data := by
    intro p is
    obtain ⟨flow, ⟨d, kind⟩, plain, _⟩ := each p is
    exact ⟨plain, List.any_eq_true.mpr ⟨g, sender, by simp [mine, flow]⟩, by rw [kind]; rfl⟩
  have F : FirstPart SPRAY x y1 n.state_slot.val a s0 h' i' plan.packets.val [] :=
    { host := hostX, moved := moved, slot := index1, calm := by rw [shape]; exact ⟨rfl, rfl⟩, grows := grows
      stock := ⟨_, ends, H.entered, joined⟩, answers := by simp
      lengths := fun p stored => by
        rw [H.lengths]
        by_cases new : p ∈ plan.packets.val.map (·.id.val)
        · obtain ⟨r, is, rfl⟩ := List.mem_map.mp new
          have none' := (H.fresh r is).1
          have other : packets w r.id.val = packets x r.id.val :=
            drop_other ends (differs _ (each r is).2.2.2.2.1 (each r is).2.2.2.2.2.1)
          rw [saved_absent none', saved_absent (other ▸ none')]
        · exact T0.lengths p (H.kept p (fun r is eq => new (eq ▸ List.mem_map_of_mem (f := fun r : RustTime.image.PacketDescriptor => r.id.val) is)) ▸ stored)
      own := fun p is => .inr (data p is), notes := notes
      paths := (DrawnAll.kept T0.paths still.choosing (fun _ => False.elim) (by simp) : DrawnAll SPRAY x w [] [] _).more (begin'.sprayer.steers still) T0.net
        (L.injects.before rfl rfl)
        (fun p now was => (stored_at _ p).mpr (by
          have now := (stored_at _ p).mp now
          have was := (stored_at _ p).mp was
          by_cases new : p ∈ plan.packets.val.map (·.id.val)
          · obtain ⟨r, is, rfl⟩ := List.mem_map.mp new
            exact (drop_other ends (differs _ (each r is).2.2.2.2.1 (each r is).2.2.2.2.2.1)) ▸ was
          · exact H.kept p (fun r is eq => new (eq ▸ List.mem_map_of_mem (f := fun r : RustTime.image.PacketDescriptor => r.id.val) is)) ▸ now))
        (fun p is => run.unnoted there _ (.inl (new_id mem hostKind sync hostX ((minted p is).1.trans owner.symm) (minted p is).2.1))) H.distinct }
  -- The protocol.
  let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
    (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s0)
  let first : Plan Kept := { advances input a (erase { h' with stages := s0.stages }) (TcpLedger.slice (sends s0) y1.tcp_sent_segments) plan.packets.val
    plan.timer ready with ops := issues a plan.timer ready ++ events }
  have line : (TcpBurst.portOf (sends h') y1 h').queue = landedLine (sentBits := sentBits) x n.state_slot.val a s0 plan.packets.val :=
    F.line mem hostKind owner sync live.1 call fun p is => ⟨(minted p is).1, (minted p is).2.1⟩
  have board : { boardAfter input first i b.causes with stages := b.stages, index := b.index } = boardOf y1 h' i' b.causes := by
    have port : portAfter input first = TcpBurst.portOf (sends h') y1 h' := by
      unfold portAfter
      rw [show (first.join.queue, first.waiting) = landedLine (sentBits := sentBits) x n.state_slot.val a s0 plan.packets.val from rfl, ← line,
        show first.wake = h'.tx_ready_pending from (by rw [L.wake.2]; dsimp only; rw [busy1.2.1]; rfl)]
      unfold TcpBurst.portOf
      rw [sends_same fixed, show h'.in_service = s0.in_service by rw [shape]]
      simp only [first, advances, erase, scores_withoutOptions]
      rfl
    unfold boardAfter boardOf
    rw [port, stages2]
    rfl
  have woken : ready.map (·.val) = TcpTimeout.wakes input.committedService input.privateState.wake
      (HostArm.line a.key.time_ns (input.serviceQueue, input.privateState.waiting) plan.packets.val).1 := by
    have now := L.wake.1
    dsimp only at now
    rw [busy1.1, busy1.2.1, show h'.queue.contents.map (·.val) = _ from congrArg Prod.fst line] at now
    exact now
  have arrived : (fix.carried a.payload.val a.target.val).2 = replyIn (optionsOf s0.tcp_receivers) a.payload.val := by
    have now : HostArm.held x (descriptor n) a.payload.val = fix.carried a.payload.val a.target.val :=
      (run.flying there _ live.1 came _ mem owner).trans (congrArg (fix.carried a.payload.val) owner)
    rw [← now]
    unfold HostArm.held
    rw [show (descriptor n).kind = .host from hostKind]
    dsimp only
    rw [show (states x.hosts)[(descriptor n).stateSlot]? = some s0 from hostX]
    rfl
  let timer : Option ArmedTimer := superseded.map fun t => ⟨.tcp t.payload.val, t.deadline_ns.val⟩
  have does : replies .host input a (withStarts first i c ms) timer := by
    obtain ⟨next, steps, g1, c1, v1, t1⟩ := C.hears.framed generator kind0 mine rfl role' hit counts boards
      (k := withReply (erase s0) e.descriptor.id (fix.carried a.payload.val a.target.val).2)
      (live := ⟨((fix.carried a.payload.val a.target.val).2.map (e.descriptor.id, ·)).toList⟩) rfl rfl rfl mode0
      (by simp only [withReply, erase, mode0, withoutOptions]) (by
        rw [← TcpTimeout.reads_reply, one_reply, arrived, mode0, named]; rfl)
    refine includes ⟨e.descriptor, i, position, nodes, plan, superseded, ended, events, next, ready, first, { b with port := portIn input }, ms, c, brought', role',
      (sacked_withoutOptions ..).trans hit, C.slot, C.first, C.size, ?_, woken, ?_, ?_, ?_, rfl, rfl⟩
    · change AckHeard (scores (withoutOptions s0.tcp_receivers)) _ _ _ _ _ _ _ _ _
      rw [own] at steps
      rw [scores_withoutOptions]; exact steps
    · have state : erase { h' with stages := s0.stages } = { erase s0 with
          generators := s1.generators, next_payload_seq := s1.next_payload_seq, sourced_packets := s1.sourced_packets
          tcp_receivers := withoutOptions s1.tcp_receivers } := by rw [shape, gens1, tables1]; rfl
      refine congrArg (fun q : Plan Kept => ({ q with ops := issues a plan.timer ready ++ events } : Plan Kept)) ?_
      rw [g1, c1, v1, t1, ledger, state]
      rfl
    · have ended := C.ended.port (portIn input)
      unfold boardOf at ended
      rw [stages1, sel1] at ended
      rw [g1, c1]
      exact ended
    · have follows := S.follows
      rw [moved.others.2.1, own, ← board] at follows
      exact follows
  -- Stages start only if the acknowledgment ends the flow. Then no stage starts the sender again, and it has no timer.
  have over : ms ≠ [] → (Idle g' ∨ t'.next_sequence.val ≠ 0 ∧ ¬ WithBbr (scores s1.tcp_receivers) g'.flow) ∧ t'.active_timer = none := by
    intro some'
    have causes : b.causes.causes.val ≠ [] := by
      rcases S.follows with ⟨_, none', _⟩ | ⟨causes, _⟩
      · exact absurd none' some'
      · exact causes
    refine W.done fun none' => causes ?_
    have same' := C.ended
    rw [none'] at same'
    rw [show b = _ from same']; rfl
  have at2 : (s0.generators.val.set position.val g')[position.val]? = some g' :=
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp generator).1
  have own2 : g' ∈ h'.generators.val := by rw [writes]; exact List.mem_of_getElem? at2
  have now : (armedIn first.rest.state.roce_selective first.rest.state.generators.val).lookup g.flow.val = t'.active_timer.map shown' := by
    change (armedIn h'.roce_selective h'.generators.val).lookup _ = _
    rw [writes] at distinct1 ⊢
    rw [sel, ← W.flow]; exact (armed_lookup distinct1 at2).trans after'
  have apart : ∀ entry ∈ ms.flatMap Begun.armed, entry.1 ≠ g'.flow.val := by
    intro entry inside
    obtain ⟨way, none'⟩ := over fun none' => by rw [none'] at inside; cases inside
    rcases way with idle | ⟨begun, free⟩
    · exact E.apart distinct1 own2 (fun _ => idle) entry inside
    · exact E.begun distinct1 own2 W.kind (fun _ => ⟨begun, none'⟩) (by rw [tables, ← tables1]; exact free) entry inside
  -- The released timer, and the one that the step arms.
  obtain ⟨sup, supIs, takes⟩ : ∃ sup : Option RustTime.image.TcpTimerState, superseded = sup.map (cancelled n.id) ∧
      ((kept = t.active_timer ∧ sup = none) ∨ (kept = none ∧ sup = t.active_timer)) := by
    rcases W.releases with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact ⟨none, a2, .inl ⟨a1, rfl⟩⟩
    · exact ⟨_, a2, .inr ⟨a1, rfl⟩⟩
  have timerIs : timer = sup.map shown' := by
    change superseded.map _ = _
    rw [supIs]; cases sup <;> rfl
  have issue : Writes a s0.next_origin_seq h'.next_origin_seq blank out1 (issues a plan.timer ready ++ events) := by
    have issue := L.writes fun o is => by
      rcases List.mem_append.mp is with is | is
      · unfold issues at is
        generalize plan.timer = timer at is
        cases timer <;> cases ready <;> simp at is <;> rcases is with rfl | rfl <;> simp
      · exact .inr (.inr (leaves o is).2.1)
    dsimp only at issue
    rw [busy1.2.2] at issue
    exact issue
  refine arrival_starts (sentBits := sentBits) (ops := issues a plan.timer ready ++ events) (echoes := false) (req := superseded) (timer := timer)
    owned ids distinct listed begin' sized run given buf held rest' sync wf live mem owner rfl role ran' F E fixed empty
    issue (fun o is => ?_) ?_ ?_ ?_
    (fun news {_ _ _ _} _ => feedback_starts once armed hostKind owner call (flow := g.flow.val) feedback (by rw [flowOf, mine])
      (host_state mem hostKind sync hostX) does (own ▸ E.begins) E.recovery E.timers (by rw [E.port]; exact news) (E.sole distinct1)
      (fun entry inside => W.flow ▸ apart entry inside) ?_ (fun seq => HostExchange.ordinary
        (begin'.ordinary.here still inside sender (by simp [fixedOf, kind0, Transport.isFalcon])) ?_) fun some' => now.trans (by rw [(over some').2]; rfl))
    minted (fun p is => sized _ ?_) (by simp) (by simp) (fun m declared p => ?_) ?_
    (ends := some .Feedback) (logged := ⟨e, stored, .trans (es := [.arrived e.descriptor a.key .Feedback]) C.books (L.books.frame rfl rfl)⟩) (now := fun o inside is => by
      rcases List.mem_append.mp inside with inside | inside
      · exact issues_due o inside is
      · rw [(leaves o inside).2.1] at is; cases is)
    (names := fun o inside wake => .inl (show _ ∈ (TcpBurst.portOf (sends h') y1 h').queue.1 by
      rw [line]
      rcases List.mem_append.mp inside with inside | inside
      · exact TcpTimeout.names_queue woken o inside wake
      · rw [(leaves o inside).2.1] at wake; cases wake))
    (trimmed := untrimmed stored whole (by simp)) (silenced := by simp)
  · unfold issues at is
    rcases List.mem_append.mp is with is | is
    · rcases List.mem_append.mp is with is | is
      · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp is)
        exact ⟨own.symm, .inr (.inr rfl)⟩
      · obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp is)
        exact ⟨own.symm, .inl rfl⟩
    · obtain ⟨at', kind', ticks⟩ := leaves o is
      exact ⟨at', .inr (.inl ⟨kind', begin'.tokens.departing still inside ticks⟩)⟩
  · refine Keeps'.renewed (x := x) K rfl C.slot index1 rfl rfl (by rw [sel]; exact .refl _)
      (by rw [shape]; simp only [receiversOf, tcpRows, mode0, rows', receivers'])
      (by rw [shape, mode0]; rfl) ⟨by rw [shape], fun _ => by rw [shape]⟩ (ids := fun old k inside => ?_)
      (agreed := agreed)
    rw [writes] at inside
    rcases List.mem_or_eq_of_mem_set inside with there | rfl
    · exact (old k there).later grows
    · have old := old g sender
      rw [← C.size] at old ⊢
      rw [next']
      exact W.issued old
  · change Request superseded _ (superseded.map _)
    cases sup : superseded with
    | none => simp [Request]
    | some t =>
      rw [supIs] at sup
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp sup
      simp [Request, MatchesRequest, cancelled, own, TimerToken.payload]; rfl
  · rw [L.other.2.2.2.2.2.1]; exact cancels
  · change besides _ (armedIn h'.roce_selective h'.generators.val) = _
    rw [sel, writes]; exact armed_others W.flow (fun _ _ => rfl) generator
  · rw [now, armed_row, timerIs]
    refine Eq.mpr (congrArg (Swap _ _ · _ _ _) ((armed_lookup distinct0 generator).trans before')) ?_
    have none' : ∀ number, (emits a number events).filter (fun child => child.kind == .retransmissionTimeout) = [] := by
      intro number
      refine List.filter_eq_nil_iff.mpr fun c inside => ?_
      obtain ⟨i, at', eq⟩ := List.mem_mapIdx.mp inside
      rw [← eq, (leaves _ (List.getElem_mem at')).2.1]
      exact (by decide : ¬(kind event.EventKind.PacingTimer == EventKind.retransmissionTimeout) = true)
    dsimp only [first, withStarts, advances]
    rw [emits_append, List.filter_append, none', List.append_nil]
    exact acked_swap takes W.arms
  · obtain ⟨flow, ⟨d, kind⟩, _, ⟨full, d', kind', within⟩, _⟩ := each p is
    obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp sender
    refine Edges.fits_data still single (slot := n.state_slot.val) (by unfold senders; rw [List.getElem?_map, hostX]; rfl) at' (fun idle => ?_)
      (flow.trans mine.symm) (by simp only [fixedOf, kind0]; exact Edges.tcp_new kind' full within)
    rw [(W.idle idle).1] at is
    cases is
  · by_cases here : m.kind = .host ∧ m.stateSlot = n.state_slot.val ∧ a.payload.val = p
    · exact .inr ⟨private_slot owned declared mem (here.1.trans hostKind.symm) here.2.1,
        .inr ⟨.inl (by change kind a.kind = _; rw [call]; rfl), here.2.2⟩⟩
    · exact .inl (held_host hostX moved.hosts moved.others.2.2.1 (fun _ _ => by rw [pfc]) (fun kind' slot => live' p fun eq => here ⟨kind', slot, eq.symm⟩) fun _ _ => by rw [sharedRows])
  · intro R N l
    have rest : N.rest.after i' c = first.rest.after i c := by
      rw [show N.rest = _ from rests]; rfl
    have plan : withStarts { rest := N.rest, wake := N.wake, waiting := l.2, join := ⟨false, plan.packets.val.map (·.id.val), [], [], l.1⟩, ops := issues a plan.timer ready ++ events, ends := some .Feedback } i' c ms =
        withStarts first i c ms := by
      unfold withStarts
      dsimp only
      rw [rest]; rfl
    exact Eq.mpr (congrArg (fun plan => replies .host _ a plan _) plan) does

end DispatchProof.HostArm
