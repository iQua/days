import Proof.Dispatch.HostSource
import Proof.Dispatch.TcpSend

/-! # `host_packet_arrival` in rows

`Left` collects what the shipped code leaves for a packet that is not a TCP
segment. `left_injects` turns it into the rows and the plan of `Injects`. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Arrival
open SourceTick hiding Children Sent

/-- The descriptor of a stored packet without its CE bit. -/
abbrev unmarked (d : image.PacketDescriptor) : image.PacketDescriptor := { d with ecn_marked := false }

/-- A source ignores the CE bit of the packet that leaves. -/
theorem constant_unmarked (node : event.NodeId) (nodes stop : U64) (a : Raw) (d : image.PacketDescriptor)
    (g : image.FlowGeneratorState) (seq : U64) :
    scalar.source.constant node nodes stop a (unmarked d) g seq =
      scalar.source.constant node nodes stop a d g seq := rfl

/-- The packet table after the source's next packet entered. -/
def withNext (m : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) :
    Option (image.PacketDescriptor × U64) → StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)
  | none => m
  | some (d, time) => m.put d.id.val ⟨d, some time.val, ⟨0, false⟩⟩

/-- **What `host_packet_arrival` leaves**, for a packet that is not a TCP segment. -/
structure Left (x y : Rust) (t : scalar.HostTables) (slot : Nat) (a : Raw)
    (e : StoreSpec.Entry image.PacketDescriptor) (h h' : image.HostState)
    (state : image.HostState) (next : Option (image.PacketDescriptor × U64)) (look : Look)
    (port : scalar.HostPort) (before out : Children) : Prop where
  fields : ∃ packets states, Recorded { x with packets := packets, hosts := .Table { t with states := states } } y ∧
    states.val = t.states.val.set slot h'
  old : t.states.val[slot]? = some h
  erased : erase h' = state
  flows : h'.generators.val.map (·.flow) = h.generators.val.map (·.flow)
  sources : ∀ (net : image.SimulationImage) segments records, net = x.image →
    Sources ⟨erase h, t.indices.val[slot]?, segments, net, records⟩ a (unmarked e.descriptor) state next
  looks : ∀ p, p.val ≠ a.payload.val → (look p).map StoreProof.entryOf = packets x p.val
  departs : Departs look a e.descriptor true (arriving a.target next) (Arrival.portOf h x.packets)
    { port with packets := x.packets } before out
  queue : h'.queue = port.queue
  wake : h'.tx_ready_pending = port.tx_ready_pending
  cursor : h'.next_origin_seq = port.next_origin_seq
  busy : h'.in_service = h.in_service
  departed : h'.departed_packets = h.departed_packets
  pfc : h'.pfc = h.pfc
  inv : Inv y.packets
  fresh : ∀ d time, next = some (d, time) → packets x d.id.val = none ∧ d.id.val ≠ a.payload.val
  table : packets y = withNext (StoreSpec.Map.put (packets x) a.payload.val
    { e with sourceTime := some a.key.time_ns.val }) next

/-- The part of `Departs` that reads the packets reads only the queue's order. -/
theorem departs_ported {look : Look} {a : Raw} {d : image.PacketDescriptor} {sent : Bool}
    {next : Option scalar.ChildEmission} {port after : scalar.HostPort} {before out : Children}
    (went : Departs look a d sent next port after before out)
    (packets : packet_store.PacketStore scalar.ResidentPacket) :
    Departs look a d sent next { port with packets := packets } { after with packets := packets } before out :=
  ⟨went.queue, went.pending, went.busy, rfl, went.events⟩

theorem left {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {before out : Children}
    {t : scalar.HostTables} (inv : Inv x.packets) (room : TcpSend.size x < 2 ^ 30)
    (whole : x.local_node = none) (table : x.hosts = .Table t) (owner : node.id = a.target)
    (plain : ∀ e position header, packets x a.payload.val = some e →
      Finds t node.state_slot.val e.descriptor.flow position → e.descriptor.kind ≠ .TcpData header)
    (run : scalar.host.TransitionState.host_packet_arrival false x node a before = ok (.Ok (), y, out)) :
    ∃ e h h' state next look port, packets x a.payload.val = some e ∧
      Left x y t node.state_slot.val a e h h' state next look port before out := by
  obtain ⟨e, w, stored, ⟨ps, rfl⟩, inv', count', entries', case⟩ := arrived inv whole table run
  have roomW : StoreProof.storeRoom ps := by
    refine TcpSend.room_of (x := { x with packets := ps }) ?_
    exact lt_of_eq_of_lt count' room
  have looks : ∀ p : event.PayloadId, p.val ≠ a.payload.val →
      (StoreProof.storeView ps p.val).map StoreProof.entryOf = packets x p.val := by
    intro p ne
    have := congrFun entries' p.val
    rw [StoreSpec.Map.put, if_neg ne] at this
    exact this
  have reads := TcpSend.reads_of inv'
  cases case with
  | tcp position found header kind run => exact absurd kind (plain e position header stored found)
  | preloaded none' run =>
    obtain ⟨w1, leave, kept⟩ := preloaded_stored run
    obtain ⟨h, port, sourced, hostAt, count, went, states, rfl, set⟩ :=
      preloaded_departed (x := { x with packets := ps }) whole table owner reads leave
    obtain ⟨summary, observed, departures, mechanism, rfl⟩ := kept
    obtain ⟨i, indexAt, looked⟩ := none'
    refine ⟨e, h, _, _, none, _, port, stored,
      { fields := ⟨ps, states, ⟨summary, observed, departures, mechanism, rfl⟩, set⟩
        old := hostAt, erased := rfl, flows := rfl
        sources := fun net segments records eq =>
          .preloaded (k := ⟨erase h, _, segments, net, records⟩) ⟨i, indexAt, looked⟩ count
        looks := looks
        departs := departs_ported went x.packets
        queue := rfl, wake := rfl, cursor := rfl, busy := rfl, departed := rfl, pfc := rfl
        inv := inv', fresh := by simp, table := entries' }⟩
  | constant position found kind run =>
    obtain ⟨w1, next, leave, enter⟩ := constant_stored run
    obtain ⟨h, h', g, g', nodes, seq, sourced, port, hostAt, generatorAt, size, step, count, went, stored', states, rfl,
      set⟩ := constant_departed (x := { x with packets := ps }) whole table owner reads leave
    obtain ⟨⟨ps', summary, observed, departures, mechanism, rfl⟩, inv2, table'⟩ := enter inv' fun _ _ _ => roomW
    obtain ⟨⟨generators, eq⟩, set'⟩ := stored'
    obtain ⟨i, indexAt, looked⟩ := found
    obtain ⟨_, flow, _⟩ := minted step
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
    refine ⟨e, h, h', _, next, _, port, stored,
      { fields := ⟨ps', states, ⟨summary, observed, departures, mechanism, rfl⟩, set⟩
        old := hostAt, erased := rfl, flows := flows
        sources := fun net segments records eq' => ?_
        looks := looks
        departs := departs_ported (owner ▸ went) x.packets
        queue := by rw [eq], wake := by rw [eq], cursor := by rw [eq], busy := by rw [eq], departed := by rw [eq]
        pfc := by rw [eq]
        inv := inv2, fresh := ?_, table := ?_ }⟩
    · subst eq'
      rw [owner, ← constant_unmarked] at step
      have := Sources.constant (k := ⟨erase h, t.indices.val[node.state_slot.val]?, segments, x.image, records⟩) (a := a)
        (d := unmarked e.descriptor) (generators := h'.generators) ⟨i, indexAt, looked⟩ kind generatorAt size step count set'
      convert this using 1
      rw [eq]; rfl
    · rintro d time rfl
      have gone := table'.1
      have gone : entries { x with packets := ps } d.id.val = none := gone
      rw [entries', StoreSpec.Map.put] at gone
      split at gone
      · cases gone
      · rename_i ne; exact ⟨gone, ne⟩
    · cases next with
      | none => exact table'.trans entries'
      | some p =>
        obtain ⟨d, time⟩ := p
        refine table'.2.trans ?_
        exact congrArg (fun m => StoreSpec.Map.put m d.id.val _) entries'

/-! ## Rows -/

variable {sentBits : SentBits}

section

variable {x y : Rust} {t : scalar.HostTables} {slot : Nat} {a : Raw}
  {e : StoreSpec.Entry image.PacketDescriptor} {h h' state : image.HostState}
  {next : Option (image.PacketDescriptor × U64)} {look : Look} {port : scalar.HostPort}
  {before out : Children}

/-- The row of host `slot` before the call, if it has the state `h`. -/
abbrev rowOf (sentBits : SentBits) (x : Rust) (slot : Nat) (h : image.HostState) : Row Kept :=
  row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot h

/-- The plan of the call. -/
abbrev plansFor (sentBits : SentBits) (x : Rust) (slot : Nat) (h : image.HostState) (a : Raw)
    (d : image.PacketDescriptor) (carried : Option Hops) (state : image.HostState)
    (next : Option (image.PacketDescriptor × U64)) : Plan Kept :=
  inject (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) (rowOf sentBits x slot h)) a
    (unmarked d) carried state next

theorem Left.seated (E : Left x y t slot a e h h' state next look port before out)
    (inv : Inv x.packets) (stored : packets x a.payload.val = some e)
    (away : a.payload.val ∉ h.queue.contents.map (·.val)) (carried : Option Hops) :
    h'.queue.contents.map (·.val) =
      (plansFor sentBits x slot h a e.descriptor carried state next).join.queue := by
  have named : e.descriptor.id.val = a.payload.val := stored_id inv stored
  have place : SourceProof.place look e.descriptor a.key.time_ns h.queue.contents =
      seat (unmarked e.descriptor) a.key.time_ns.val (h.queue.contents.map fun p =>
        ((hostStorage sentBits).table x p.val).map Resident.seen) := by
    refine placed_seat fun p mem => ?_
    have ne : p.val ≠ a.payload.val := fun eq => away (eq ▸ List.mem_map_of_mem mem)
    have same := E.looks p ne
    change _ = ahead _ (((packets x p.val).map resident).map Resident.seen)
    rw [← same]
    unfold SourceProof.before
    cases look p with
    | none => rfl
    | some r =>
      obtain ⟨d, time, _, _⟩ := r
      cases time <;> rfl
  have contents := E.departs.queue
  simp only [ite_true] at contents
  replace contents : port.queue.contents = placed look e.descriptor a.key.time_ns h.queue.contents := contents
  rw [E.queue, contents, placed, List.map_insertIdx, place, named]
  simp only [plansFor, inject, decode, rowOf, row, List.map_map]
  rfl

theorem Left.woken (E : Left x y t slot a e h h' state next look port before out) (carried : Option Hops) :
    h'.tx_ready_pending = (plansFor sentBits x slot h a e.descriptor carried state next).wake := by
  have pending := E.departs.pending
  rw [E.wake]
  replace pending : port.tx_ready_pending = (h.tx_ready_pending || (true && (h.in_service.isNone && !h.tx_ready_pending))) :=
    pending
  rw [pending]
  simp only [plansFor, inject, decode, rowOf, row, Bool.true_and]
  cases h.in_service <;> rfl

/-- **The events of the call.** -/
theorem Left.sends (E : Left x y t slot a e h h' state next look port before out)
    (inv : Inv x.packets) (stored : packets x a.payload.val = some e) (carried : Option Hops) :
    ∃ rows last, Batch a h.next_origin_seq before rows last out ∧
      rows.map Recorded.wire = emits a h.next_origin_seq.val
        (plansFor sentBits x slot h a e.descriptor carried state next).ops ∧
      h'.next_origin_seq.val = h.next_origin_seq.val +
        (plansFor sentBits x slot h a e.descriptor carried state next).ops.length ∧
      rows.filterMap (plansFor sentBits x slot h a e.descriptor carried state next).join.brings =
        (plansFor sentBits x slot h a e.descriptor carried state next).join.later ∧
      ∀ r ∈ rows, r.event.target = a.target ∧ r.marked = false ∧ (r.event.kind = .TxReady ∨
        r.event.kind = .PacketArrival ∧ r.event.payload.val ∈
          (plansFor sentBits x slot h a e.descriptor carried state next).join.later) := by
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id inv stored)
  obtain ⟨mid, some', first, second⟩ := E.departs.events
  obtain ⟨rows, batch, wires, kinds, count, all⟩ := offered first
  obtain ⟨rows', batch', wires', kinds', count', all'⟩ := offered second
  have ops : (plansFor sentBits x slot h a e.descriptor carried state next).ops =
      (arriving a.target next).toList ++
        (if true && SourceTick.idle (Arrival.portOf h x.packets) then some (ready a.target a e.descriptor)
          else none).toList := by
    have idle' : (h.in_service.map (·.val)).toList.isEmpty = h.in_service.isNone := by
      cases h.in_service <;> rfl
    simp only [plansFor, inject, decode, rowOf, row, Bool.true_and, SourceTick.idle, Arrival.portOf, ready, named, idle']
    cases h.in_service.isNone && !h.tx_ready_pending <;> rfl
  have starts : (Arrival.portOf h x.packets).next_origin_seq = h.next_origin_seq := rfl
  rw [starts] at batch wires count
  refine ⟨rows ++ rows', _, batch_append batch batch', ?_, ?_, ?_, fun r mem => ?_⟩
  · rw [List.map_append, wires, wires', ops, emits_append, count]
  · rw [E.cursor, ops, List.length_append]
    replace count' : port.next_origin_seq.val = _ := count'
    rw [count', count, Nat.add_assoc]
  · generalize wake : (plansFor sentBits x slot h a e.descriptor carried state next).join = j at *
    have later : j.later = (next.map (·.1.id.val)).toList := by rw [← wake]; rfl
    let g : event.EventKind × event.PayloadId → Option Nat := fun r => match r.1 with
      | .PacketArrival => some r.2.val
      | .PacingTimer => if r.2.val ∈ j.later then some r.2.val else none
      | _ => none
    have through : ∀ rows : List Recorded, rows.filterMap j.brings =
        (rows.map fun r => (r.event.kind, r.event.payload)).filterMap g := by
      intro rows; rw [List.filterMap_map]; rfl
    rw [List.filterMap_append, through, through, kinds, kinds', later]
    have none' : ∀ b : Bool, List.filterMap g (((if b then some (ready a.target a e.descriptor) else none).toList).map
        fun o => (o.kind, o.payload)) = [] := by intro b; cases b <;> rfl
    rw [none', List.append_nil]
    cases next <;> rfl
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨o, is, target, kind, payload, plain⟩ := all r mem
      cases next with
      | none => cases is
      | some p =>
        obtain rfl := Option.some.inj is
        exact ⟨target, plain, .inr ⟨kind, by rw [payload]; exact List.mem_singleton.mpr rfl⟩⟩
    · obtain ⟨o, is, target, kind, payload, plain⟩ := all' r mem
      split at is
      · obtain rfl := Option.some.inj is
        exact ⟨target, plain, .inl kind⟩
      · cases is

end

end DispatchProof.HostArm
