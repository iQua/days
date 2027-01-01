import Proof.Accept.NsccBegin
import Proof.Accept.SenderKinds
import Proof.Accept.AcceptedOptions
import Proof.Dispatch.OnSpec.BbrWhole

/-! # The history of a flow with BBR begins at the first cut

`BbrSource` names a sender with BBR of an accepted image. If it has sent nothing, the first state of the run agrees with the book `asleep`
(`initial`): the rows of the sender are those of a new flow, nothing has arrived at the receiver, and no packet of the flow waits or is on a
link. The first packet of a flow that starts at once belongs to the event that starts it. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open DispatchProof.Start Model Completion SwitchArm HostArm Assembly OnSpec
open OnSpec.Bbr (Flow Placed Pin history)

/-- A sender with BBR of the image. -/
structure BbrSource (im : Image) where
  node : image.NodeDescriptor
  host : image.HostState
  index : Nat
  generator : image.FlowGeneratorState
  tcp : image.TcpGenerator
  member : node ∈ im.nodes.val
  role : node.kind = .Host
  slot : im.host_states.val[node.state_slot.val]? = some host
  atIndex : host.generators.val[index]? = some generator
  kind : generator.kind = .Tcp tcp
  paced : WithBbr (scores host.tcp_receivers) generator.flow

namespace BbrSource

variable {HeapT M A Y : Type} {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes} {mode : scalar.ObservationMode}

/-- The flow has sent nothing. -/
def Unsent (e : BbrSource im) : Prop := e.tcp.next_sequence.val = 0

/-- The place and the parameters of the flow. -/
def flow (e : BbrSource im) (row : sack.bbr.BbrSender) : Flow :=
  ⟨DispatchProof.descriptor e.node, e.index, e.generator.flow, row.token, e.tcp.mss_bytes.val, e.tcp.total_bytes.val, row.seed.val, row.key.val,
    BbrProof.knownOf row⟩

/-- The two rows of the sender at its host. -/
structure Found (e : BbrSource im) (b : sack.SackSender) (r : sack.bbr.BbrSender) : Prop where
  board : Bbr.boardOf (scores e.host.tcp_receivers) e.generator.flow = some b
  row : Bbr.rowOf (scores e.host.tcp_receivers) e.generator.flow = some r
  checked : BbrRow im e.node.id e.generator e.tcp b r

theorem hosted (e : BbrSource im) : e.host ∈ im.host_states.val := List.mem_of_getElem? e.slot
theorem mem (e : BbrSource im) : e.generator ∈ e.host.generators.val := List.mem_of_getElem? e.atIndex

private theorem entry {α : Type} {l : List (event.FlowId × α)} (once : (l.map Prod.fst).Nodup) {flow : event.FlowId} {a : α} (mem : (flow, a) ∈ l) :
    (l.find? (·.1 = flow)).map (·.2) = some a := by
  cases look : l.find? (·.1 = flow) with
  | none => exact absurd (List.find?_eq_none.mp look _ mem) (by simp)
  | some e =>
    have same : e.1 = flow := by simpa using List.find?_some look
    obtain rfl : e = (flow, a) := List.inj_on_of_nodup_map once (List.mem_of_find?_eq_some look) mem same
    rfl

/-- **The validator found both rows** and accepted them. -/
theorem rows (e : BbrSource im) (a : Accepted HPCC SPRAY SWIFT TRIM im last) : ∃ board row, e.Found board row := by
  obtain ⟨t, table, row, is, on, inside⟩ := HostArm.paced_row.mp e.paced
  obtain ⟨g, mg, flow, u, board, kind, listed, checked⟩ := a.bbrs.senders e.node e.member e.role e.host e.slot t table is on _ inside
  obtain ⟨_, rfl⟩ := sender_once a.lone e.hosted e.hosted e.mem mg flow.symm
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (e.kind.symm.trans kind)
  obtain ⟨rows, mode, rfl⟩ := HostArm.scores_table.mp is
  refine ⟨board, row, ?_, ?_, checked⟩
  · rw [Bbr.boardOf, is]
    exact entry (a.sacked.keys e.host e.hosted rows mode).1 listed
  · rw [Bbr.rowOf, is]
    change (((rows.bbr.map _).getD []).find? _).map _ = _
    rw [show rows.bbr = some table from on]
    exact entry (a.bbrs.keys e.host e.hosted _ table is on) inside

variable {e : BbrSource im} {board : sack.SackSender} {row : sack.bbr.BbrSender}

/-- The packet of the departure events, in the list of these packets. -/
theorem Found.ticker (rows : e.Found board row) : (e.generator.flow, row.token) ∈ tickersOf (scores e.host.tcp_receivers) := by
  obtain ⟨⟨f, r⟩, look, rfl⟩ := Option.map_eq_some_iff.mp rows.row
  have mem := List.mem_of_find?_eq_some look
  have same : f = e.generator.flow := by simpa using List.find?_some look
  subst same
  unfold tickersOf
  cases has : (scores e.host.tcp_receivers).bind (·.bbr) with
  | none => rw [has] at mem; cases mem
  | some t => rw [has] at mem; exact List.mem_map.mpr ⟨_, mem, rfl⟩

/-- A flow has one packet for its departure events. -/
theorem Found.sole (rows : e.Found board row) (a : Accepted HPCC SPRAY SWIFT TRIM im last) {token : event.PayloadId}
    (mem : (e.generator.flow, token) ∈ tickersOf (scores e.host.tcp_receivers)) : token = row.token := by
  have once : ((tickersOf (scores e.host.tcp_receivers)).map Prod.fst).Nodup := by
    unfold tickersOf
    cases table : scores e.host.tcp_receivers with
    | none => exact .nil
    | some t =>
      cases on : t.bbr with
      | none => simp [on]
      | some host => simpa [on, Function.comp_def] using a.bbrs.keys e.host e.hosted t host table on
  exact congrArg Prod.snd (List.inj_on_of_nodup_map once mem rows.ticker rfl)

/-- **The packet of the departure events belongs to this flow alone**: it is no timer packet of a queue pair, of another sender with BBR or of a
    receiver. -/
theorem Found.alone (rows : e.Found board row) (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Bbr.Alone im (e.flow row) := by
  obtain ⟨q, mq, id, run⟩ := rows.checked.token
  obtain ⟨own, kind, _⟩ := token_spec run
  have one : ∀ d ∈ im.initial_packets.val, d.id = row.token → d = q := fun d md same =>
    List.inj_on_of_nodup_map (packet_ids_nodup a.packetIds) md mq (congrArg UScalar.val (same.trans id.symm))
  constructor
  · intro s ms g mg is
    obtain ⟨_, passed⟩ := a.passed
    have own : Start.tokenOf g = some row.token := by
      change tokenIn (fixedOf g) = some row.token at is
      cases kind : g.kind <;> simp only [tokenIn, fixedOf, kind, reduceCtorEq] at is <;> simpa [Start.tokenOf, kind] using is
    obtain ⟨d, md, same, _, kinds⟩ := a.kinds passed ms mg own
    rw [one d md same, kind] at kinds
    rcases kinds with ⟨_, k, _⟩ | ⟨_, k, _⟩ | ⟨_, k | k, _⟩ | ⟨_, k, _⟩ <;> cases k
  · intro s ms k mk is
    obtain ⟨d, md, same, flow, _⟩ := a.ticking.named s ms k mk
    rw [← flow, one d md (same.trans is)]
    exact own
  · intro s ms mem
    obtain ⟨r, mr, same⟩ := List.mem_map.mp mem
    obtain ⟨d, md, id', is⟩ := drained_of a.vetted s ms r mr
    cases kind.symm.trans (one d md (id'.trans same) ▸ is)
  · intro s ms mem
    obtain ⟨r, mr, same⟩ := List.mem_map.mp mem
    obtain ⟨d, md, id', is⟩ := a.falcons.acked a.lone s ms r mr
    cases kind.symm.trans (one d md (id'.trans same) ▸ is)

omit e board in
theorem departs_unsent {t : image.TcpGenerator} {b : sack.SackSender} {status : image.GeneratorStatus} {ticks : Slice U64}
    (run : validate.bbr.departs t b row status ticks = ok (.Ok ())) (zero : t.next_sequence = 0#u64) : ticks.val = [] := by
  have done : ∀ {u : Result (core.result.Result Unit Str)}, (do
      let b ← core.slice.Slice.is_empty ticks
      if b then ok (.Ok ()) else u) = ok (.Ok ()) → (∀ v, u ≠ ok (.Ok v)) → ticks.val = [] := by
    intro u run off
    obtain ⟨b, empty, run⟩ := Start.bound run
    cases b with
    | true => simpa [core.slice.Slice.is_empty] using Start.same empty
    | false => exact absurd run (off ())
  unfold validate.bbr.departs at run
  simp only [zero, ↓reduceIte] at run
  split at run
  · cases Start.same run
  split at run
  · obtain ⟨_, _, run⟩ := Start.bound run
    split at run
    · cases Start.same run
    · exact done run fun _ is => by cases Start.same is
  · exact done run fun _ is => by cases Start.same is

/-- A flow that has sent nothing has no departure event (`bbr::departs`). -/
theorem Found.quiet (rows : e.Found board row) (fresh : e.Unsent) : ∀ b ∈ im.initial_events.val, b.kind = .PacingTimer → b.target = e.node.id →
    b.payload ≠ row.token := by
  intro b mb kind target same
  have zero : e.tcp.next_sequence = 0#u64 := UScalar.eq_of_val_eq fresh
  obtain ⟨ticks, run, all, perm, first⟩ := rows.checked.departs
  have mem : b.key.time_ns ∈ all := perm.mem_iff.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨mb, by simp [kind, target, same]⟩))
  have none' : ticks.val = [] := departs_unsent run zero
  rw [first] at none'
  cases all with
  | nil => cases mem
  | cons x l => cases none'

/-- **The rows of the sender are those of a new flow.** -/
theorem Found.sends (rows : e.Found board row) (a : Accepted HPCC SPRAY SWIFT TRIM im last) (fresh : e.Unsent) (m : MachineState Rows) :
    Bbr.Sends (e.flow row) m .asleep e.host.generators.val (scores e.host.tcp_receivers) e.host.stages.val := by
  have zero : e.tcp.next_sequence = 0#u64 := UScalar.eq_of_val_eq fresh
  obtain ⟨t, _, _, is, _, _⟩ := HostArm.paced_row.mp e.paced
  obtain ⟨table, mode, rfl⟩ := HostArm.scores_table.mp is
  have listed : (e.generator.flow, board) ∈ table.senders.entries := by
    have has := rows.board
    rw [Bbr.boardOf, is] at has
    obtain ⟨⟨f, b⟩, look, eq⟩ := Option.map_eq_some_iff.mp has
    have same : f = e.generator.flow := by simpa using List.find?_some look
    cases eq; subst same
    exact List.mem_of_find?_eq_some look
  have rep := ((a.sacked.boards (fun h mh g mg t kind => by
    have counted := (a.asks h mh g mg).counted
    unfold HostArm.Counted at counted
    rw [kind] at counted
    exact counted.2.2.2.2.2) e.host e.hosted table mode).2 e.generator e.mem e.tcp board e.kind listed).1
  refine ⟨e.generator, e.tcp, board, row, e.atIndex, rfl, e.kind, rows.board, rows.row, rfl, rfl, rfl,
    .asleep (Bbr.fresh_dormant (rows.checked.fresh zero) rows.checked.accepted (a.positive e.host e.hosted e.generator e.mem e.tcp e.kind) rep.room
      rep.good) rfl rfl rfl ?_⟩
  rintro ⟨stage, here, off⟩ scheduled
  obtain ⟨_, run⟩ := a.unstarted e.host e.hosted e.index e.generator e.tcp stage e.atIndex here off e.kind
  cases scheduled.symm.trans (pristine_of run).1

/-! ## The receiver -/

/-- **Nothing of the flow has arrived**, at any host. -/
theorem hears (e : BbrSource im) (row : sack.bbr.BbrSender) (a : Accepted HPCC SPRAY SWIFT TRIM im last) (fresh : e.Unsent) {h : image.HostState}
    (mh : h ∈ im.host_states.val) : Bbr.Hearing (e.flow row) h.tcp_receivers := by
  intro r mr own
  change r.flow = e.generator.flow at own
  obtain ⟨d, md, host, at'⟩ := host_of a.hosts mh
  obtain ⟨f, found, _⟩ := a.sent e.hosted e.mem
  obtain ⟨n, mn, id, u, here, table, held, mode, inside, rx, mrx, flow, ack, run, _⟩ :=
    a.bbrs.silent e.host e.hosted e.generator e.mem e.paced e.tcp e.kind (UScalar.eq_of_val_eq fresh) f found
  have same : d = n := List.inj_on_of_nodup_map a.nodup md mn
    (congrArg UScalar.val ((a.aimed d md host h at' r mr f (own ▸ found)).symm.trans id.symm))
  subst same
  obtain rfl := Option.some.inj (at'.symm.trans here)
  obtain ⟨once, keys, holds⟩ := a.sacked.ranged h mh table mode
  rw [mode] at mr
  obtain rfl : r = rx := List.inj_on_of_nodup_map once mr mrx (own.trans flow.symm)
  obtain ⟨edge, empty, _⟩ := unsent_spec run
  refine ⟨by rw [mode]; exact HostArm.sacked_receiver.mpr (List.mem_map.mpr ⟨_, inside, rfl⟩), fun rows is held' inside' => ?_⟩
  cases mode.symm.trans is
  cases List.inj_on_of_nodup_map keys inside' inside rfl
  obtain ⟨total, _, _, H⟩ := holds _ inside r mr flow
  have none' : SackProof.Ring.view held.recent = [] := by
    have perm := H.perm
    rw [SackProof.Ring.view, empty] at perm
    exact H.view.trans perm.symm.eq_nil
  rw [none', edge]
  exact .initial

/-! ## The packets -/

/-- **A packet of the flow in the image is its first one**, and the event that starts the flow brings it. -/
theorem packets (e : BbrSource im) (a : Accepted HPCC SPRAY SWIFT TRIM im last) (fresh : e.Unsent) {q : Packet} (mq : q ∈ im.initial_packets.val)
    (own : q.flow = e.generator.flow) (tells : Bbr.Tells q.kind) : ∃ b ∈ im.initial_events.val, b.kind = .PacketArrival ∧ b.payload = q.id := by
  have zero : e.tcp.next_sequence = 0#u64 := UScalar.eq_of_val_eq fresh
  have silent : ¬TcpAnswer q.kind := by
    obtain ⟨f, found, _⟩ := a.sent e.hosted e.mem
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ack, run, none'⟩ := a.bbrs.silent e.host e.hosted e.generator e.mem e.paced e.tcp e.kind zero f found
    exact none' (unsent_spec run).2.2 q mq own
  cases kind : q.kind <;> rw [kind] at tells silent <;> first | exact tells.elim | exact (silent trivial).elim | skip
  obtain ⟨_, _, _, _, reads, listed, run⟩ := a.streamed e.host e.hosted e.generator e.mem e.tcp e.kind
  obtain ⟨r, again, all⟩ := TcpProof.Admit.sequences e.tcp e.generator.next_emission reads
  have allowed := all.mp (Start.same (again.symm.trans run)) q (listed q mq own)
  simp only [TcpProof.Admit.Allowed, kind, TcpHost.PacketAllowed, zero] at allowed
  obtain ⟨scheduled, id, _⟩ := allowed.2.resolve_left (Nat.not_lt_zero _)
  have status : e.generator.next_emission.status = .Scheduled := by
    revert scheduled; cases e.generator.next_emission.status <;> simp [TcpProof.Admit.scheduled]
  obtain ⟨b, mb, brings, payload⟩ := a.bbrs.entering e.host e.hosted e.generator e.mem e.paced status
  exact ⟨b, mb, brings, payload.trans (UScalar.eq_of_val_eq id.symm)⟩

/-- Such a packet waits at no LP. -/
theorem unqueued (e : BbrSource im) (a : Accepted HPCC SPRAY SWIFT TRIM im last) (fresh : e.Unsent) {q : Packet} (mq : q ∈ im.initial_packets.val)
    (own : q.flow = e.generator.flow) (tells : Bbr.Tells q.kind) {d : image.NodeDescriptor} (md : d ∈ im.nodes.val) (w : Bool) : (q.id.val, w) ∉ heldAt im d := by
  intro held
  obtain ⟨b, mb, kind, payload⟩ := e.packets a fresh mq own tells
  obtain ⟨_, passed⟩ := a.passed
  refine (passed.claimed.2 b mb).input (.inl kind) w ?_
  rw [payload]
  exact List.mem_flatMap.mpr ⟨d, md, held⟩

/-- Such a packet is on no link. -/
theorem unsent (e : BbrSource im) (a : Accepted HPCC SPRAY SWIFT TRIM im last) (fresh : e.Unsent) {q : Packet} (mq : q ∈ im.initial_packets.val)
    (own : q.flow = e.generator.flow) (tells : Bbr.Tells q.kind) : ∀ b ∈ im.initial_events.val, b.kind = .RemoteArrival → b.payload.val ≠ q.id.val := by
  intro b mb remote same
  obtain ⟨c, mc, kind, payload⟩ := e.packets a fresh mq own tells
  obtain ⟨_, _, _, run, _⟩ := a.positions
  have single := Placed.positions run
  cases remote.symm.trans (single.input c (by simpa [slice_val] using mc) b (by simpa [slice_val] using mb) kind (by rw [payload, same]))

/-! ## The first state -/

variable [Ord M] {l : Start.Launch HeapT M A Y} {e : BbrSource l.im} {board : sack.SackSender} {row : sack.bbr.BbrSender} {x : Rust}

/-- The packet of the departure events, also of a flow that has no such event at the first cut. -/
theorem Found.pin (rows : e.Found board row) (a : Accepted HPCC SPRAY SWIFT TRIM l.im last) (start : Start.Starts l.im mode l.x)
    (intact : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) : Pin l.setting (e.flow row) := by
  obtain ⟨q, mq, id, run⟩ := rows.checked.token
  obtain ⟨flow, kind, _⟩ := token_spec run
  have ticks : kindOf q.kind = .rocePacingTimer := by rw [kind]; rfl
  have packet := Senders.token_imported mq ticks
  obtain ⟨_, passed⟩ := a.passed
  have known := (passed.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start intact (log := l.log)).packets q packet
  rw [Start.originalOf_intact (by rw [ticks]; decide), id] at known
  refine ⟨(congrArg PacketIdentity.kind known).trans ticks, (congrArg PacketIdentity.flow known).trans (congrArg UScalar.val flow), ?_, ?_⟩
  swap
  · rintro i _ ⟨u, loaded, kind'⟩ named
    have loaded : content l.x i = some u := loaded
    obtain ⟨e', stored, is⟩ := Option.bind_eq_some_iff.mp loaded
    split at is <;> cases is
    obtain ⟨mem, same, _⟩ := start.entry stored
    have known' := (passed.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start intact (log := l.log)).packets _ mem
    rw [Start.originalOf_intact (by rw [show e'.descriptor.kind = _ from kind']; decide), same] at known'
    have flow' : e'.descriptor.flow = e.generator.flow := UScalar.eq_of_val_eq ((congrArg PacketIdentity.flow known').symm.trans named)
    have entry := a.ticking.owners _ (Start.image_packet mem) kind' e.host e.hosted e.generator e.mem flow'.symm
    rw [flow'] at entry
    rw [← same]
    exact congrArg UScalar.val (rows.sole a entry)
  obtain ⟨entry, stored, rfl⟩ := start.stored packet
  obtain ⟨_, _, live⟩ := start.entry stored
  refine ⟨(entry.sourceTime, entry.descriptor), ?_, kind⟩
  change content l.x row.token.val = _
  rw [← id]
  simp [content, stored, live]

/-- **The first state of the run is the one of a flow that has not started.** -/
theorem Found.initial (rows : e.Found board row) (a : Accepted HPCC SPRAY SWIFT TRIM l.im last) (fresh : e.Unsent)
    (start : Start.Starts l.im mode l.x) (intact : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) {m : MachineState Rows}
    (init : InitialMachine l.setting.image m) (sync : Synced l.setting.image l.setting.shape l.x m) :
    (history l.setting (e.flow row)).At m .asleep := by
  obtain ⟨_, passed⟩ := a.passed
  have imports := passed.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start intact (log := l.log)
  -- No packet of the flow waits.
  have quiet {node : NodeDescriptor} (mem : node ∈ l.setting.image.nodes) {time : Option Nat} {d : image.PacketDescriptor}
      (waiting : some (time, d) ∈ (m.localState node).privateState.waiting) (own : d.flow = e.generator.flow) (tells : Bbr.Tells d.kind) : False := by
    obtain ⟨q, mq, id, flow, kind⟩ := NsccSource.waiting_from start sync mem waiting
    obtain ⟨i, at'⟩ := List.getElem?_of_mem waiting
    have queued := List.mem_of_getElem? (Falcon.queued_id sync mem at')
    obtain ⟨n, mn, rfl, r, here, same⟩ := imports.toProjects.state mem (init.2.2.2.2.2.2.2.2.1 node mem).1
    refine e.unqueued a fresh mq (flow ▸ own) (kind ▸ tells) mn true ?_
    rw [same] at queued
    rw [(row_at passed.one here).mem_iff, ← id]
    simpa [decode] using queued
  refine ⟨?_, ?_⟩
  · rintro ⟨id, role, slot⟩ mem
    cases role with
    | switch => exact fun _ _ waiting _ own tells => (quiet mem waiting own tells).elim
    | host =>
      obtain ⟨h, here, state, _⟩ := host_at sync mem
      obtain ⟨len, copies⟩ := List.forall₂_iff_get.mp start.hosts
      have inside := (List.getElem?_eq_some_iff.mp here).1
      have low : slot < l.im.host_states.val.length := by rw [len]; exact inside
      have copy := copies slot low inside
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp here).2] at copy
      let initial := l.im.host_states.val[slot]
      have gens : h.generators = initial.generators := by rw [copy.1]
      have stages : h.stages = initial.stages := by rw [copy.1]
      have ends : h.tcp_receivers = initial.tcp_receivers := by rw [copy.1]
      refine fun _ => ⟨fun source => ?_, fun source _ b mem home kind same => ?_, ?_, fun _ _ waiting own tells => (quiet mem waiting own tells).elim⟩
      · have eq : slot = e.node.state_slot.val := congrArg NodeDescriptor.stateSlot source
        have own : initial = e.host := Option.some.inj ((List.getElem?_eq_getElem low).symm.trans (by rw [eq]; exact e.slot))
        rw [state]
        change Bbr.Sends _ _ _ h.generators.val (scores (withoutOptions h.tcp_receivers)) h.stages.val
        rw [scores_withoutOptions, gens, stages, ends, own]
        exact rows.sends a fresh m
      · rw [init.1, canonicalizeEvents] at mem
        have mem : b ∈ l.setting.image.initialEvents := by simpa using (mem_insertEvents_iff ..).mp mem
        rw [show l.setting.image.initialEvents = _ from imports.events] at mem
        obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mem
        exact rows.quiet fresh c mc (kind_injective kind) (UScalar.eq_of_val_eq home) (UScalar.eq_of_val_eq same)
      · rw [state]
        change Bbr.Hearing _ (withoutOptions h.tcp_receivers)
        rw [ends]
        exact (e.hears row a fresh (List.getElem_mem low)).congr (receiverSide_withoutOptions _)
  · intro b mem remote d carries _ own tells
    obtain ⟨mq, id⟩ := NsccSource.pending_from start sync mem remote carries
    rw [init.1, canonicalizeEvents] at mem
    have mem : b ∈ l.setting.image.initialEvents := by simpa using (mem_insertEvents_iff ..).mp mem
    rw [show l.setting.image.initialEvents = _ from imports.events] at mem
    obtain ⟨c, mc, rfl⟩ := List.mem_map.mp mem
    refine (e.unsent a fresh mq own tells c mc ?_ id.symm).elim
    change EventProof.kind c.kind = _ at remote
    cases is : c.kind <;> rw [is] at remote <;> first | rfl | cases remote

end BbrSource

end DispatchProof.Accept
