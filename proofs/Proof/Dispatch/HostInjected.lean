import Proof.Dispatch.HostSource
import Proof.Dispatch.Injection

/-! # `host_packet_arrival` in rows

`Left` collects what the shipped code leaves. `quiet_left` proves it for a packet
without a source here and for a constant-rate source, `first_left` in
`HostFirst.lean` for a TCP sender's first segment. `Left.seats` and `Left.rest` in
`ArrivalArm.lean` turn it into the rows and the plan of `Injects`. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Arrival
open SourceTick hiding Children
open TcpTimeout (sends)

/-- The descriptor of a stored packet without its CE bit. -/
abbrev unmarked (d : image.PacketDescriptor) : image.PacketDescriptor := { d with ecn_marked := false }

/-- The row of host `slot` before the call, if it has the state `h`. -/
abbrev rowOf (sentBits : SentBits) (x : Rust) (slot : Nat) (h : image.HostState) : Row Kept :=
  row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot h

/-- The model's state of that host. -/
abbrev hostOf (sentBits : SentBits) (x : Rust) (slot : Nat) (h : image.HostState) : Source :=
  decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) (rowOf sentBits x slot h)

/-- The queue's ids are below the counter that numbers the new packets. -/
def Older (x : Rust) (a : Raw) (h : image.HostState) : Prop :=
  ∀ p ∈ h.queue.contents, p.val % x.image.nodes.val.length = a.target.val →
    p.val / x.image.nodes.val.length < h.next_payload_seq.val

/-- The packet that an event brings here later. -/
def laterOf (o : scalar.ChildEmission) : Option Nat :=
  match o.kind with
  | .PacketArrival => some o.payload.val
  | _ => none

/-- The rows bring what the events say, unless a timer is among them. -/
theorem rows_bring {rows : List Recorded} {ops : List scalar.ChildEmission}
    (kinds : rows.map (fun r => (r.event.kind, r.event.payload)) = ops.map (fun o => (o.kind, o.payload)))
    (plain : ∀ o ∈ ops, o.kind ≠ .PacingTimer) (j : Join) : rows.filterMap j.brings = ops.filterMap laterOf := by
  let g : event.EventKind × event.PayloadId → Option Nat := fun r => match r.1 with
    | .PacketArrival => some r.2.val
    | .PacingTimer => if r.2.val ∈ j.later then some r.2.val else none
    | _ => none
  have through : rows.filterMap j.brings = (rows.map fun r => (r.event.kind, r.event.payload)).filterMap g := by
    rw [List.filterMap_map]; rfl
  rw [through, kinds, List.filterMap_map]
  refine List.filterMap_congr fun o mem => ?_
  have other := plain o mem
  simp only [Function.comp, g, laterOf]
  cases k : o.kind <;> first | rfl | exact absurd k other

/-- **What `host_packet_arrival` leaves** for the stored packet `e`: the host `h` at
    `slot` becomes `h'`, and its source makes `b`. With per-packet spraying `e` gets its path, and so does each segment
    that the sender adds. -/
structure Left (SPRAY : Bool) (x y : Rust) (t : scalar.HostTables) (slot : Nat) (a : Raw)
    (e : StoreSpec.Entry image.PacketDescriptor) (h h' : image.HostState) (b : Born)
    (before out : Children) : Prop where
  other : y.local_node = x.local_node ∧ y.image = x.image ∧
    y.switch_states = x.switch_states ∧ y.superseded_timers = x.superseded_timers
  /-- Only a TCP sender sends more. -/
  draws : DrawsAll x y (drawing SPRAY (e.descriptor :: b.fresh))
  /-- The packet that arrives is recorded first, and then each new segment. -/
  books : Completion.Wrote ((e.descriptor :: b.fresh).map .sourced) x y
  tables : y.switch_queue_bytes = x.switch_queue_bytes ∧ y.switch_pfc_orders = x.switch_pfc_orders
  flag : y.has_selective_roce = x.has_selective_roce
  /-- The new segments are recorded, and lie within the flow. -/
  logs : (∀ header, e.descriptor.kind = .TcpData header → ∀ g ∈ h.generators.val, g.flow = e.descriptor.flow →
      ∀ t, g.kind = .Tcp t → 1 ≤ e.descriptor.size_bytes.val) →
    (∀ g ∈ h.generators.val, Counted h.roce_selective g) →
    TcpLedger.Logs h x.tcp_sent_segments y.tcp_sent_segments b.fresh
  adds : TcpLedger.Adds x.tcp_sent_segments y.tcp_sent_segments (e.descriptor :: b.fresh)
  rows : ∃ states, y.hosts = retable x.hosts { t with states := states } ∧ states.val = t.states.val.set slot h'
  old : t.states.val[slot]? = some h
  erased : erase h' = b.state
  flows : h'.generators.val.map (·.flow) = h.generators.val.map (·.flow)
  ledger : (y.tcp_sent_segments.entries.filter fun s => sends h s.1) = b.segments
  aside : y.tcp_sent_segments = x.tcp_sent_segments ∨ sends h e.descriptor.flow = true ∧
    TcpLedger.Aside e.descriptor.flow x.tcp_sent_segments.entries y.tcp_sent_segments.entries
  sources : ∀ sentBits, Sources (hostOf sentBits x slot h) a e.descriptor b
  line : (h'.queue.contents.map (·.val), (h'.queue.contents.map (·.val)).map (seesIn (packets y))) =
    line a.key.time_ns (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x)))
      (e.descriptor :: b.fresh)
  wake : h'.tx_ready_pending = (h.tx_ready_pending || (h.in_service.isNone && !h.tx_ready_pending))
  busy : h'.in_service = h.in_service
  departed : h'.departed_packets = h.departed_packets
  pfc : h'.pfc = h.pfc
  sends : ∃ rows last, Batch a h.next_origin_seq before rows last out ∧
    rows.map Recorded.wire = emits a h.next_origin_seq.val b.ops ∧
    h'.next_origin_seq.val = h.next_origin_seq.val + b.ops.length ∧
    (∀ j : Join, j.later = b.later → rows.filterMap j.brings = b.later) ∧
    ∀ r ∈ rows, r.event.target = a.target ∧ r.marked = false ∧ (r.event.kind = .TxReady ∨
      r.event.kind = .RetransmissionTimeout ∨ r.event.kind = .PacketArrival ∧ r.event.payload.val ∈ b.later ∨
      r.event.kind = .PacingTimer ∧ (e.descriptor.flow, r.event.payload) ∈ tickersOf (scores h.tcp_receivers))
  inv : Inv y.packets
  /-- No packet gets a length to remember. -/
  lengths : saved y.packets = saved x.packets
  /-- The SACK blocks of the queued acknowledgments stay. -/
  options : optionsOf h'.tcp_receivers = optionsOf h.tcp_receivers
  bitmaps : bitmapsOf h'.swift_receivers = bitmapsOf h.swift_receivers
  distinct : b.ids.Nodup
  absent : ∀ p ∈ b.ids, packets x p = none ∧ p ≠ a.payload.val
  enters : ∀ p ∈ b.ids, ∃ (d : image.PacketDescriptor) (time : Option Nat), packets y p = some ⟨d, time, ⟨0, false⟩⟩ ∧
    d.flow = e.descriptor.flow ∧ kindOf d.kind = .data ∧ d.ecn_marked = false
  fresh : ∀ q ∈ b.fresh, (packets y q.id.val).map (·.descriptor) = some q
  /-- The packet that comes here later is the next one of a constant source. -/
  later : ∀ p ∈ b.later, ∃ (position : Usize) (g g' : image.FlowGeneratorState) (nodes stop seq seq' at' : U64)
    (node : event.NodeId) (made : image.PacketDescriptor), SourceTick.Finds t slot e.descriptor.flow position ∧
      h.generators.val[position.val]? = some g ∧
      scalar.source.constant node nodes stop a e.descriptor g seq = ok (.Ok (some (made, at')), g', seq') ∧
      made.flow = e.descriptor.flow ∧ (packets y p).map (·.descriptor) = some made
  kept : ∀ p, p ∉ b.ids → packets y p =
    StoreSpec.Map.put (packets x) a.payload.val { e with sourceTime := some a.key.time_ns.val } p
  grows : h.next_payload_seq.val ≤ b.state.next_payload_seq.val
  numbered : ∀ p ∈ b.ids, p % x.image.nodes.val.length = a.target.val ∧
    h.next_payload_seq.val ≤ p / x.image.nodes.val.length ∧
    p / x.image.nodes.val.length < b.state.next_payload_seq.val

/-- The injection writes only the sprayer, and gives its packet the path. -/
theorem _root_.DispatchProof.Arrival.Injection.draws {SPRAY : Bool} {w z : Rust} {packet : image.PacketDescriptor} {now : U64}
    (inject : Arrival.Injection SPRAY w z packet now) : ∃ sprayer, z = { w with spray := sprayer } ∧
      ∀ {x y : Rust}, y.image = x.image → w.image = x.image → w.spray = x.spray → y.spray = sprayer → Draws SPRAY x y packet := by
  cases SPRAY with
  | false => cases inject; exact ⟨w.spray, rfl, fun net _ old new => ⟨net, new.trans old⟩⟩
  | true =>
    obtain ⟨sprayer, rfl⟩ := injection_rest inject
    exact ⟨sprayer, rfl, fun net netW old new => ⟨net, w, _, now, netW, old, inject, new⟩⟩

theorem seesIn_table (sentBits : SentBits) (x : Rust) (p : Nat) :
    ((hostStorage sentBits).table x p).map Resident.seen = seesIn (packets x) p := by
  change ((packets x p).map resident).map _ = _
  unfold seesIn
  rw [Option.map_map]; rfl

theorem waiting_sees (sentBits : SentBits) (x : Rust) (slot : Nat) (h : image.HostState) :
    (hostOf sentBits x slot h).privateState.waiting = (h.queue.contents.map (·.val)).map (seesIn (packets x)) :=
  List.map_congr_left fun p _ => seesIn_table sentBits x p

theorem idle_host (sentBits : SentBits) (x : Rust) (slot : Nat) (h : image.HostState) :
    idle (hostOf sentBits x slot h) = (h.in_service.isNone && !h.tx_ready_pending) := by
  change ((h.in_service.map (·.val)).toList.isEmpty && !h.tx_ready_pending) = _
  cases h.in_service <;> rfl

theorem index_host (sentBits : SentBits) {x : Rust} {t : scalar.HostTables} (table : tableOf x.hosts = some t)
    {slot : Nat} (h : image.HostState) :
    (hostOf sentBits x slot h).privateState.rest.index = t.indices.val[slot]? := by
  change (indices x.hosts)[slot]? = _
  rw [table_indices table]

/-- **Without a TCP sender.** One new packet at most, and it arrives here later. -/
theorem quiet_left {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {before out : Children}
    {t : scalar.HostTables} (inv : Inv x.packets)
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (owner : node.id = a.target)
    (low : a.target.val < x.image.nodes.val.length)
    (away : ∀ h, t.states.val[node.state_slot.val]? = some h → a.payload ∉ h.queue.contents ∧ Older x a h)
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : packets x a.payload.val = some e)
    (plain : ∀ position header, SourceTick.Finds t node.state_slot.val e.descriptor.flow position →
      e.descriptor.kind ≠ .TcpData header)
    (data : kindOf e.descriptor.kind = .data)
    (run : scalar.host.TransitionState.host_packet_arrival SPRAY x node a before = ok (.Ok (), y, out)) :
    ∃ h h' b, Left SPRAY x y t node.state_slot.val a e h h' b before out := by
  obtain ⟨e', w, stored', ⟨ps, rfl⟩, inv', count', lengths', entries', case⟩ := arrived inv whole table run
  obtain rfl := Option.some.inj (stored.symm.trans stored')
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id inv stored)
  have reads := TcpSend.reads_of inv'
  have looks : ∀ p : event.PayloadId, p.val ≠ a.payload.val →
      ((StoreProof.storeView ps p.val).map TcpTimeout.shows) = seesIn (packets x) p.val := by
    intro p ne
    have := congrFun entries' p.val
    rw [StoreSpec.Map.put, if_neg ne] at this
    unfold seesIn
    rw [← show (StoreProof.storeView ps p.val).map StoreProof.entryOf = packets x p.val from this, Option.map_map]
    rfl
  -- The table of the packets after the call, from what the source made.
  have after : ∀ {h : image.HostState} {port : scalar.HostPort} {z : Rust},
      t.states.val[node.state_slot.val]? = some h →
      port.queue.contents = placed (fun p => StoreProof.storeView ps p.val) e.descriptor a.key.time_ns h.queue.contents →
      (∀ p ∈ h.queue.contents, p ≠ a.payload → packets z p.val = packets x p.val) →
      packets z a.payload.val = some { e with sourceTime := some a.key.time_ns.val } →
      (port.queue.contents.map (·.val), (port.queue.contents.map (·.val)).map (seesIn (packets z))) =
        line a.key.time_ns (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x)))
          [e.descriptor] := by
    intro h port z hostAt queue others here
    have gone := (away h hostAt).1
    refine entered_line (packet := e.descriptor) queue (fun p mem => looks p fun eq => gone (UScalar.eq_of_val_eq eq ▸ mem))
      (fun p mem => ?_) ?_
    · unfold seesIn; rw [others p mem fun eq => gone (eq ▸ mem)]
    · unfold seesIn; rw [congrArg UScalar.val named, here]; rfl
  have carried : ∀ {next : Option (image.PacketDescriptor × U64)} {st : Source},
      ((arriving a.target next).toList ++ sourceWake st a).filterMap laterOf = (next.map (·.1.id.val)).toList ∧
      ∀ o ∈ (arriving a.target next).toList ++ sourceWake st a, o.kind ≠ .PacingTimer := by
    intro next st
    unfold sourceWake
    cases next <;> cases idle st <;> simp [arriving, laterOf]
  have events : ∀ {h : image.HostState} {next : Option (image.PacketDescriptor × U64)} {port : scalar.HostPort},
      Departs (fun p => StoreProof.storeView ps p.val) a e.descriptor (arriving a.target next) (Arrival.portOf h ps) port before out →
      ∃ rows last, Batch a h.next_origin_seq before rows last out ∧
        rows.map Recorded.wire = emits a h.next_origin_seq.val ((arriving a.target next).toList ++
          sourceWake (hostOf (fun _ _ _ => false) x node.state_slot.val h) a) ∧
        port.next_origin_seq.val = h.next_origin_seq.val + ((arriving a.target next).toList ++
          sourceWake (hostOf (fun _ _ _ => false) x node.state_slot.val h) a).length ∧
        (∀ j : Join, j.later = (next.map (·.1.id.val)).toList → rows.filterMap j.brings = (next.map (·.1.id.val)).toList) ∧
        ∀ r ∈ rows, r.event.target = a.target ∧ r.marked = false ∧ (r.event.kind = .TxReady ∨
          r.event.kind = .RetransmissionTimeout ∨
          r.event.kind = .PacketArrival ∧ r.event.payload.val ∈ (next.map (·.1.id.val)).toList) := by
    intro h next port went
    obtain ⟨mid, some', first, second⟩ := went.events
    obtain ⟨rows, batch, wires, kinds, count, all⟩ := offered first
    obtain ⟨rows', batch', wires', kinds', count', all'⟩ := offered second
    have wake : (if SourceTick.idle (Arrival.portOf h ps) then some (ready a.target a e.descriptor) else none).toList =
        sourceWake (hostOf (fun _ _ _ => false) x node.state_slot.val h) a := by
      unfold sourceWake
      rw [idle_host]
      simp only [SourceTick.idle, Arrival.portOf, ready, named]
      cases h.in_service.isNone && !h.tx_ready_pending <;> rfl
    rw [wake] at wires' kinds' count'
    have starts : (Arrival.portOf h ps).next_origin_seq = h.next_origin_seq := rfl
    rw [starts] at batch wires count
    refine ⟨rows ++ rows', _, batch_append batch batch', ?_, ?_, ?_, fun r mem => ?_⟩
    · rw [List.map_append, wires, wires', emits_append, count]
    · rw [List.length_append, count', count, Nat.add_assoc]
    · intro j _
      have all : (rows ++ rows').map (fun r => (r.event.kind, r.event.payload)) = ((arriving a.target next).toList ++
          sourceWake (hostOf (fun _ _ _ => false) x node.state_slot.val h) a).map (fun o => (o.kind, o.payload)) := by
        rw [List.map_append, List.map_append, kinds, kinds']
      exact (rows_bring all (carried (st := hostOf (fun _ _ _ => false) x node.state_slot.val h)).2 j).trans carried.1
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨o, is, target, kind, payload, plain⟩ := all r mem
        cases next with
        | none => cases is
        | some p =>
          obtain rfl := Option.some.inj is
          exact ⟨target, plain, .inr (.inr ⟨kind, by rw [payload]; exact List.mem_singleton.mpr rfl⟩)⟩
      · obtain ⟨o, is, target, kind, payload, plain⟩ := all' r mem
        split at is
        · obtain rfl := Option.some.inj is
          exact ⟨target, plain, .inl kind⟩
        · cases is
  have sameWake : ∀ sb h, sourceWake (hostOf sb x node.state_slot.val h) a =
      sourceWake (hostOf (fun _ _ _ => false) x node.state_slot.val h) a := by
    intro sb h; unfold sourceWake; rw [idle_host, idle_host]
  cases case with
  | tcp position found header kind run => exact absurd kind (plain position header found)
  | preloaded none' run =>
    obtain ⟨w1, w2, leave, inject, kept, books⟩ := preloaded_stored (by rw [data_kind, data]; rfl) run
    obtain ⟨h, port, sourced, hostAt, count, went, states, rfl, set⟩ :=
      preloaded_departed (x := { x with packets := ps }) whole table owner reads leave
    obtain ⟨sprayer, rfl, draws⟩ := inject.draws
    obtain ⟨summary, observed, departures, mechanism, rfl⟩ := kept
    obtain ⟨i, indexAt, looked⟩ := none'
    have ev := events (next := none) went
    have queue := went.queue
    have pending := went.pending
    have others : ∀ p, p ≠ a.payload.val → packets { x with packets := ps } p = packets x p := by
      intro p ne
      have := congrFun entries' p
      rwa [StoreSpec.Map.put, if_neg ne] at this
    have here : packets { x with packets := ps } a.payload.val = some { e with sourceTime := some a.key.time_ns.val } := by
      have := congrFun entries' a.payload.val
      rwa [StoreSpec.Map.put, if_pos rfl] at this
    refine ⟨h, _, ⟨{ erase h with sourced_packets := sourced },
      (hostOf (fun _ _ _ => false) x node.state_slot.val h).privateState.rest.segments, [], [],
      sourceWake (hostOf (fun _ _ _ => false) x node.state_slot.val h) a⟩,
      { other := ⟨rfl, rfl, rfl, rfl⟩, draws := Draws.injects (draws rfl rfl rfl rfl), books := books.frame rfl rfl, tables := ⟨rfl, rfl⟩, flag := rfl, logs := fun _ _ _ => .inl ⟨rfl, rfl⟩, adds := .refl _ _
        rows := ⟨states, rfl, set⟩
        old := hostAt, erased := rfl, flows := rfl, ledger := rfl, aside := .inl rfl
        sources := fun sb => by
          rw [← sameWake sb h]
          exact .preloaded ⟨i, (index_host sb table h).trans indexAt, looked⟩ count
        line := after (z := { x with packets := ps }) hostAt queue
          (fun p mem ne => others _ fun eq => ne (UScalar.eq_of_val_eq eq)) here
        wake := pending, busy := rfl, departed := rfl, pfc := rfl
        sends := by
          obtain ⟨rows, last, batch, wires, cursor, brings, all⟩ := ev
          exact ⟨rows, last, batch, wires, cursor, brings, fun r mem => (all r mem).imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.imp_right .inl⟩
        inv := inv', lengths := lengths', options := rfl, bitmaps := rfl, distinct := List.nodup_nil, absent := by simp [Born.ids], enters := by simp [Born.ids], fresh := by simp, later := by simp
        kept := fun p _ => congrFun entries' p
        grows := Nat.le_refl _, numbered := by simp [Born.ids] }⟩
  | constant position found kind run =>
    obtain ⟨w1, w2, next, leave, inject, enter⟩ := constant_stored run
    obtain ⟨sprayer, rfl, draws⟩ := inject.draws
    obtain ⟨h, h', g, g', nodes, seq, sourced, port, hostAt, generatorAt, size, step, count, went, stored', states, rfl,
      set⟩ := constant_departed (x := { x with packets := ps }) whole table owner reads leave
    obtain ⟨⟨ps', summary, observed, departures, mechanism, rfl⟩, books, inv2, lengths2, table'⟩ := enter rfl inv'
    obtain ⟨⟨generators, eq⟩, set'⟩ := stored'
    obtain ⟨i, indexAt, looked⟩ := found
    obtain ⟨issue, flow, _⟩ := minted step
    have went : Departs (fun p => StoreProof.storeView ps p.val) a e.descriptor (arriving a.target next)
        (Arrival.portOf h ps) port before out := owner ▸ went
    have ev := events went
    have flows : h'.generators.val.map (·.flow) = h.generators.val.map (·.flow) := by
      rw [set', List.map_set, flow]
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_set]
      split
      · rename_i here; subst here
        obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp generatorAt
        simp [fits, at']
      · rfl
    let z : Rust := { x with
      hosts := retable x.hosts { t with states := states }, packets := ps', spray := sprayer, summary := summary
      observed_packets := observed, departures := departures, mechanism_transitions := mechanism }
    have made : ∀ d time, next = some (d, time) → packets z d.id.val = some ⟨d, some time.val, ⟨0, false⟩⟩ ∧
        packets x d.id.val = none ∧ d.id.val ≠ a.payload.val ∧
        ∀ p, p ≠ d.id.val → packets z p = StoreSpec.Map.put (packets x) a.payload.val
          { e with sourceTime := some a.key.time_ns.val } p := by
      rintro d time rfl
      have gone : entries { x with packets := ps } d.id.val = none := table'.1
      have full : packets z = StoreSpec.Map.put (entries { x with packets := ps }) d.id.val ⟨d, some time.val, ⟨0, false⟩⟩ :=
        table'.2
      rw [full]
      refine ⟨by rw [StoreSpec.Map.put, if_pos rfl], ?_⟩
      rw [entries', StoreSpec.Map.put] at gone
      split at gone
      · cases gone
      · rename_i ne
        refine ⟨gone, ne, fun p other => ?_⟩
        rw [StoreSpec.Map.put, if_neg other]
        exact congrFun entries' p
    have kept : ∀ p, p ∉ (next.map (·.1.id.val)).toList → packets z p = StoreSpec.Map.put (packets x) a.payload.val
          { e with sourceTime := some a.key.time_ns.val } p := by
      intro p old
      cases next with
      | none => exact (congrFun table' p).trans (congrFun entries' p)
      | some q => exact (made q.1 q.2 rfl).2.2.2 p fun eq => old (by simp [eq])
    have fresh : ∀ p ∈ (next.map (·.1.id.val)).toList, ∃ d time, next = some (d, time) ∧ d.id.val = p := by
      intro p mem
      cases next with
      | none => simp at mem
      | some q => exact ⟨q.1, q.2, rfl, by simpa [eq_comm] using mem⟩
    have numbered : ∀ d time, next = some (d, time) → d.id.val % x.image.nodes.val.length = a.target.val ∧
        d.id.val / x.image.nodes.val.length = h.next_payload_seq.val ∧ seq.val = h.next_payload_seq.val + 1 := by
      rintro d time rfl
      obtain ⟨more, issue, _⟩ := issue
      have size : nodes.val = x.image.nodes.val.length := size
      obtain ⟨l, r⟩ := cursor_refines _ _ _ _ issue (by rw [size, owner]; exact low)
      rw [size, owner] at l
      rw [size] at r
      exact ⟨l, r, more⟩
    have counter : h'.next_payload_seq = seq := by rw [eq]
    have ids : ∀ p, p ∈ Born.ids ⟨erase h', (hostOf (fun _ _ _ => false) x node.state_slot.val h).privateState.rest.segments, [],
        (next.map (·.1.id.val)).toList, (arriving a.target next).toList ++
          sourceWake (hostOf (fun _ _ _ => false) x node.state_slot.val h) a⟩ → p ∈ (next.map (·.1.id.val)).toList :=
      fun p mem => mem
    have old : a.payload.val ∉ (next.map (·.1.id.val)).toList := by
      intro mem
      obtain ⟨d, time, is, same⟩ := fresh _ mem
      exact (made d time is).2.2.1 same
    refine ⟨h, h', ⟨erase h', (hostOf (fun _ _ _ => false) x node.state_slot.val h).privateState.rest.segments, [],
      (next.map (·.1.id.val)).toList, (arriving a.target next).toList ++
        sourceWake (hostOf (fun _ _ _ => false) x node.state_slot.val h) a⟩,
      { other := ⟨rfl, rfl, rfl, rfl⟩, draws := Draws.injects (draws rfl rfl rfl rfl), books := books.frame rfl rfl, tables := ⟨rfl, rfl⟩, flag := rfl, logs := fun _ _ _ => .inl ⟨rfl, rfl⟩, adds := .refl _ _
        rows := ⟨states, rfl, set⟩
        old := hostAt, erased := rfl, flows := flows, ledger := rfl, aside := .inl rfl
        sources := fun sb => ?_
        line := ?_
        wake := by rw [eq]; exact went.pending
        busy := by rw [eq], departed := by rw [eq], pfc := by rw [eq]
        sends := by
          obtain ⟨rows, last, batch, wires, cursor, brings, all⟩ := ev
          exact ⟨rows, last, batch, wires, by rw [eq]; exact cursor, brings, fun r mem => (all r mem).imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.imp_right .inl⟩
        inv := inv2, lengths := lengths2.trans lengths', options := by rw [eq], bitmaps := by rw [eq]
        distinct := by change (([] : List Nat) ++ (next.map (·.1.id.val)).toList).Nodup; cases next <;> simp
        absent := fun p mem => by
          obtain ⟨d, time, is, rfl⟩ := fresh p (ids p mem)
          exact ⟨(made d time is).2.1, (made d time is).2.2.1⟩
        enters := fun p mem => by
          obtain ⟨d, time, rfl, rfl⟩ := fresh p (ids p mem)
          obtain ⟨_, _, same, kind, plain⟩ := issue
          exact ⟨d, _, (made d time rfl).1, same, by rw [kind]; rfl, plain⟩
        fresh := fun _ mem => absurd mem List.not_mem_nil
        later := fun p mem => by
          obtain ⟨d, time, rfl, rfl⟩ := fresh p mem
          obtain ⟨_, _, same, _⟩ := issue
          exact ⟨position, g, g', _, _, _, _, _, _, d, ⟨i, indexAt, looked⟩, generatorAt, step, same,
            congrArg (Option.map _) (made d time rfl).1⟩
        kept := kept
        grows := by
          change _ ≤ h'.next_payload_seq.val
          rw [counter]
          cases next with
          | none => rw [show seq = h.next_payload_seq from issue]
          | some q => have := (numbered q.1 q.2 rfl).2.2; omega
        numbered := fun p mem => by
          obtain ⟨d, time, is, rfl⟩ := fresh p (ids p mem)
          obtain ⟨l, r, more⟩ := numbered d time is
          refine ⟨l, le_of_eq r.symm, ?_⟩
          change _ < h'.next_payload_seq.val
          rw [counter, r]; omega }⟩
    · rw [owner] at step
      have made := Sources.constant (st := hostOf sb x node.state_slot.val h) (a := a) (d := e.descriptor)
        (generators := h'.generators) ⟨i, (index_host sb table h).trans indexAt, looked⟩ (fun header => plain position header ⟨i, indexAt, looked⟩)
        generatorAt size step count set'
      rw [sameWake sb h] at made
      convert made using 1
      rw [eq]; rfl
    · have queue : h'.queue = port.queue := by rw [eq]
      rw [queue]
      refine after hostAt went.queue (fun p mem ne => ?_) ?_
      · have away' : p.val ∉ (next.map (·.1.id.val)).toList := by
          intro inside
          obtain ⟨d, time, is, same⟩ := fresh _ inside
          obtain ⟨l, r, _⟩ := numbered d time is
          have := (away h hostAt).2 p mem (by rw [← same]; exact l)
          rw [← same, r] at this
          exact Nat.lt_irrefl _ this
        rw [kept _ away', StoreSpec.Map.put, if_neg fun eq => ne (UScalar.eq_of_val_eq eq)]
      · rw [kept _ old, StoreSpec.Map.put, if_pos rfl]

/-- An injected packet has the path that the run chooses for it. -/
theorem _root_.DispatchProof.Completion.Drawn.chosen {SPRAY : Bool} {x y : Rust} {e : StoreSpec.Entry image.PacketDescriptor} {p : Nat}
    (drawn : Drawn SPRAY x y e.descriptor) (net : y.image = x.image) (now : packets y p = some e) : chosenPath SPRAY y p ≠ none := by
  unfold chosenPath
  rw [now, Option.bind_some]
  cases plain : SPRAY && sprays y.image e.descriptor with
  | false => simp [decoded_plain plain]
  | true =>
    obtain ⟨path, has⟩ := drawn.path (net ▸ plain)
    simp [has]

end DispatchProof.HostArm
