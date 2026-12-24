import Proof.Local.TcpArrival
import Proof.Dispatch.Arrival

/-! # A packet starts at a host

The packet of an arrival event at its own source. A packet that no sender of the host made goes straight into the
queue. A constant-rate source also makes its next packet, and a TCP sender logs its first segment. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)
open StoreProof (specOf storeView)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {S : Bool} {parent : event.Event} {children : alloc.vec.Vec event.Event}

/-- Both engines give a waiting source packet its source time. -/
theorem dated_cell {owned st en w : Prop} {a₀ b₀ : Option Entry} {x y : Entry} {t} (H : Held w (some x) (some y)) (M : Moved owned st en a₀ b₀ (some x) (some y)) (mine : owned) :
    let z := { x with sourceTime := t }
    Held w (some z) (some { y with sourceTime := t }) ∧ Moved owned st en a₀ b₀ (some z) (some { y with sourceTime := t }) ∧
      Held True (some z) (some { y with sourceTime := t }) := by
  have idle := M.idle mine y rfl
  obtain ⟨_, e, C⟩ := H.copy y rfl
  cases e
  have all : Held True (some { x with sourceTime := t }) (some { y with sourceTime := t }) :=
    ⟨fun _ h => by cases h; exact ⟨_, rfl, C.near, C.fewer, C.exact⟩, fun _ => ⟨_, _, rfl, rfl, idle, rfl⟩⟩
  refine ⟨⟨all.copy, fun _ => all.waits trivial⟩, ⟨M.count, fun h => (h mine).elim, fun h x₀ e => (M.mine h x₀ e).imp id ?_, fun _ _ h => by cases h; exact idle, fun h => (h mine).elim, fun h => (h mine).elim, fun h => (h mine).elim, fun _ _ _ _ _ => nofun⟩, all⟩
  rintro ⟨_, h, near⟩; cases h; exact ⟨_, rfl, near⟩

/-- A packet with a new source time waits at the host, if nobody transmits it. -/
theorem dated_twin {ps ps' : Packets} {e f : Entry} {p : event.PayloadId} {t} (T : Twin n A o g l) (mine : A p.val)
    (hereG : packets g p.val = some e) (hereL : packets l p.val = some f)
    (inv : StoreProof.StoreInv StoreProof.payloadOf ps) (inv' : StoreProof.StoreInv StoreProof.payloadOf ps')
    (x : specOf storeView ps = (packets g).put p.val { e with sourceTime := t }) (y : specOf storeView ps' = (packets l).put p.val { f with sourceTime := t }) :
    Twin n A o { g with packets := ps } { l with packets := ps' } ∧ New ps ps' p := by
  have H := T.held p.val
  have M := T.moved p.val
  rw [hereG, hereL] at H M
  have cell := dated_cell (t := t) H M mine
  refine ⟨T.restore' inv inv' (fun q H M => ?_) (fun q z h => .inl ?_) (fun q _ idle => .inr ?_) (fun q h => ?_) (fun q h => ?_), ?_⟩
  rotate_left 2
  · rw [y]
    unfold StoreSpec.Map.put
    by_cases h : q = p.val
    · subst h; obtain ⟨_, eq, none'⟩ := idle; cases hereL.symm.trans eq; exact ⟨_, ite_eq_left rfl, none'⟩
    · simpa [h] using show ∃ y, packets l q = some y ∧ y.resident.transmitters = 0 from idle
  rotate_right 2
  · rw [x, y]
    unfold StoreSpec.Map.put
    by_cases h : q = p.val
    · subst h; simpa using ⟨cell.1, cell.2.1⟩
    · simpa [h] using ⟨H, M⟩
  · rw [y] at h
    unfold StoreSpec.Map.put at h
    by_cases e : q = p.val
    · subst e; simp only [ite_true, Option.some.injEq] at h; exact ⟨f, hereL, h ▸ rfl⟩
    · simp only [e, ite_false] at h; exact ⟨z, h, rfl⟩
  · rw [x] at h
    unfold StoreSpec.Map.put at h
    by_cases e : q = p.val
    · simp [e] at h
    · simpa [e] using h
  · rw [y] at h
    unfold StoreSpec.Map.put at h
    by_cases e : q = p.val
    · simp [e] at h
    · simpa [e] using h
  · unfold New
    rw [x, y]
    simpa [StoreSpec.Map.put] using cell.2.2

/-- Both engines read the same source packet, and give it its source time. -/
theorem source_packet_agree {p : event.PayloadId} {t} (T : Twin n A o g l) (mine : A p.val) :
    Agree (Step fun a b x y => a = b ∧ (a.id = p ∧ ∃ y, packets l p.val = some y ∧ y.descriptor = a) ∧ Twin n A o x y ∧ New x.packets y.packets a.id)
      (scalar.TransitionState.source_packet g p t) (scalar.TransitionState.source_packet l p t) := by
  rintro ⟨_, x⟩ ⟨_, y⟩ one two a b rfl rfl
  obtain ⟨e, hereG, rfl, ⟨_, rfl⟩, inv, _, x'⟩ := Arrival.stamped T.store one
  obtain ⟨f, hereL, rfl, ⟨_, rfl⟩, inv', _, y'⟩ := Arrival.stamped T.lstore two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy f hereL
  cases hereG.symm.trans h
  have key : e.descriptor.id = p := by
    obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp (show (storeView g.packets p.val).map StoreProof.entryOf = some e from hereG)
    exact UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ T.store _ r i)
  have ⟨T', new⟩ := dated_twin T mine hereG hereL inv inv' x' y'
  have eq := (C.exact ((T.moved p.val).idle mine _ hereL)).1
  exact ⟨eq, ⟨key, f, hereL, eq.symm⟩, T', key ▸ new⟩

theorem same_hosts {x : State} {h} (e : h = x.hosts) : { x with hosts := h } = x := by subst e; rfl

/-- Both engines find the same sender of a flow, which starts at the host. -/
@[agree] theorem source_position_agree {flow} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ x = g ∧ y = l ∧ ∀ p, a = some p → owns o.1.image n flow = true)
      (scalar.TransitionState.source_position g n flow) (scalar.TransitionState.source_position l n flow) := by
  unfold scalar.TransitionState.source_position
  walk
  · obtain rfl := index_same ‹_›; exact same_hosts ‹_›
  · obtain rfl := index_same ‹_›; exact same_hosts ‹_›
  · subst_vars; exact owned T ‹_› ‹_›

/-- A packet joins the queue of a host, and its service or its successor is scheduled. -/
@[agree] theorem depart_agree {q ps ps' serv pend seq next node packet} {R : Type} {like queue} {h h' : R → scalar.HostStore} (T : Twin n A o g l)
    (e : g.packets = ps) (e' : l.packets = ps') (B : Borrow n g.hosts l.hosts q like queue h h') :
    Agree (Step fun _ _ x y => y.1 = { x.1 with packets := ps' } ∧ Joined q packet.id x.1.queue ∧ x.2 = y.2)
      (scalar.host.depart ⟨q, ps, serv, pend, seq⟩ node parent packet true next children)
      (scalar.host.depart ⟨q, ps', serv, pend, seq⟩ node parent packet true next children) := by
  unfold scalar.host.depart
  walk

@[agree] theorem preloaded_departure_agree {packet : Packet} (T : Twin n A o g l) (new : New g.packets l.packets packet.id) :
    Agree (Step fun _ _ x y => Alongside n A o x y ∧ New x.1.packets y.1.packets packet.id)
      (scalar.host.TransitionState.preloaded_departure g n parent packet children) (scalar.host.TransitionState.preloaded_departure l n parent packet children) := by
  unfold scalar.host.TransitionState.preloaded_departure
  walk

@[agree] theorem preloaded_arrival_agree {packet : Packet} (T : Twin n A o g l) (new : New g.packets l.packets packet.id) (first : A.first packet.id.val)
    (own : S = false ∨ (image.PacketKind.is_data packet.kind = ok true → owns o.1.image n packet.flow = true)) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_preloaded_packet_arrival S g n parent packet children)
      (scalar.host.TransitionState.host_preloaded_packet_arrival S l n parent packet children) := by
  unfold scalar.host.TransitionState.host_preloaded_packet_arrival
  have fresh : Fresh A o packet.id.val := .inl first
  walk; exact own.resolve_left nofun ‹_›

abbrev Source := core.result.Result scalar.SourceView scalar.ExecutionError
abbrev likeSource : Source → Source → Prop
  | .Ok a, .Ok b => ∃ ps, b = { a with port := { a.port with packets := ps } }
  | _, _ => False
abbrev queueSource : Source → Library.Ids
  | .Ok a => a.port.queue
  | _ => ⟨[], 0⟩

inductive Sources (n : Node) (g l : State) : Source × (Source → State) → Source × (Source → State) → Prop
  | host {gen next sent pfc sel q serv pend seq h h'} : Borrow n g.hosts l.hosts q likeSource queueSource h h' →
      Sources n g l (.Ok ⟨gen, next, sent, pfc, sel, ⟨q, g.packets, serv, pend, seq⟩⟩, fun r => { g with hosts := h r })
        (.Ok ⟨gen, next, sent, pfc, sel, ⟨q, l.packets, serv, pend, seq⟩⟩, fun r => { l with hosts := h' r })
  | left {e k y} : Sources n g l (.Err e, k) y
  | right {e k x} : Sources n g l x (.Err e, k)

theorem Sources.of {gen next sent pfc sel q serv pend seq k k'} (K : Hosts g k) (K' : Hosts l k')
    (B : Borrow n g.hosts l.hosts q likeSource queueSource (fun r => (k r).hosts) (fun r => (k' r).hosts)) :
    Sources n g l (.Ok ⟨gen, next, sent, pfc, sel, ⟨q, g.packets, serv, pend, seq⟩⟩, k)
      (.Ok ⟨gen, next, sent, pfc, sel, ⟨q, l.packets, serv, pend, seq⟩⟩, k') := by
  rw [K.eq, K'.eq]; exact .host B

@[agree] theorem source_agree {position} (T : Twin n A o g l) : Agree (Sources n g l) (scalar.TransitionState.source_mut g n position) (scalar.TransitionState.source_mut l n position) := by
  unfold scalar.TransitionState.source_mut scalar.source_view
  walk
  · refine .of (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl) ⟨_, _, _, _, ‹_›, ‹_›, rfl, ?_⟩
    rintro (_ | _) (_ | _) h <;> first | exact h.elim | (obtain ⟨_, h⟩ := h; cases h; exact ⟨_, _, rfl, rfl, rfl, rfl⟩)

@[agree] theorem constant_departure_agree {packet : Packet} {position} (T : Twin n A o g l) (new : New g.packets l.packets packet.id) :
    Agree (Step fun a b x y => a = b ∧ Alongside n A o x y ∧ New x.1.packets y.1.packets packet.id)
      (scalar.host.TransitionState.constant_departure g n parent packet position children)
      (scalar.host.TransitionState.constant_departure l n parent packet position children) := by
  unfold scalar.host.TransitionState.constant_departure
  walk

@[agree] theorem constant_arrival_agree {packet : Packet} {position} (T : Twin n A o g l) (new : New g.packets l.packets packet.id) (host : n.kind = .Host) (first : A.first packet.id.val)
    (own : owns o.1.image n packet.flow = true) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_constant_arrival S g n parent packet position children)
      (scalar.host.TransitionState.host_constant_arrival S l n parent packet position children) := by
  unfold scalar.host.TransitionState.host_constant_arrival scalar.TransitionState.insert_packet
  have fresh : Fresh A o packet.id.val := .inl first
  walk

local notation "ledger" => alloc.collections.btree.map.BTreeMapFlowIdBTreeMapU64PacketDescriptorGlobalGlobal.Insts.Days_executorTcp_ledgerFlowsBTreeMapU64PacketDescriptorGlobal

/-- Both engines log the first segment of a TCP flow. -/
@[agree] theorem seed_agree {packet : Packet} (T : Twin n A o g l) (own : owns o.1.image n packet.flow = true) :
    Agree (Step fun _ _ a b => Logged o.1.image n g.tcp_sent_segments a b)
      (tcp_ledger.seed_segment ledger g.tcp_sent_segments packet) (tcp_ledger.seed_segment ledger l.tcp_sent_segments packet) := by
  rintro ⟨_, a⟩ ⟨_, b⟩ x y _ _ rfl rfl
  rw [T.segments, T.still.1, TcpLedger.seeded_slice own T.sorted x] at y
  cases same y
  exact .of own rfl (TcpLedger.seeded T.sorted x)

@[agree] theorem tcp_initial_agree {packet : Packet} {now header position} (T : Twin n A o g l) (new : New g.packets l.packets packet.id) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ New x.packets y.packets packet.id)
      (scalar.host.TransitionState.tcp_initial g n now packet header position) (scalar.host.TransitionState.tcp_initial l n now packet header position) := by
  unfold scalar.host.TransitionState.tcp_initial
  walk

@[agree] theorem queue_source_agree {packet : Packet} {time} (T : Twin n A o g l) (new : New g.packets l.packets packet.id) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ New x.packets y.packets packet.id)
      (scalar.host.TransitionState.enqueue_source_packet g n packet time) (scalar.host.TransitionState.enqueue_source_packet l n packet time) := by
  unfold scalar.host.TransitionState.enqueue_source_packet
  walk

@[agree] theorem tcp_first_agree {packet : Packet} {header position} (T : Twin n A o g l) (new : New g.packets l.packets packet.id) (host : n.kind = .Host) (first : A.first packet.id.val)
    (own : owns o.1.image n packet.flow = true) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_tcp_initial_send S g n parent packet header position children)
      (scalar.host.TransitionState.host_tcp_initial_send S l n parent packet header position children) := by
  unfold scalar.host.TransitionState.host_tcp_initial_send
  have fresh : Fresh A o packet.id.val := .inl first
  walk

/-- A packet that starts at host `n` and that no sender of the host made is data of a flow of `n`, or no data. -/
def Starts (n : Node) (net : image.SimulationImage) (d : Packet) : Prop := image.PacketKind.is_data d.kind = ok true → owns net n d.flow = true

/-- **A packet starts at a host.** -/
@[agree] theorem packet_arrival_agree (T : Twin n A o g l) (host : n.kind = .Host) (mine : A parent.payload.val) (first : A.first parent.payload.val)
    (starts : S = true → ∀ y, packets l parent.payload.val = some y → Starts n o.1.image y.descriptor) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_packet_arrival S g n parent children) (scalar.host.TransitionState.host_packet_arrival S l n parent children) := by
  have dated : ∀ {t}, Agree (Step fun a b x y => a = b ∧ (A.first a.id.val ∧ (S = false ∨ Starts n o.1.image a)) ∧ Twin n A o x y ∧ New x.packets y.packets a.id)
      (scalar.TransitionState.source_packet g parent.payload t) (scalar.TransitionState.source_packet l parent.payload t) := by
    intro t a b one two v w e f
    obtain ⟨rfl, ⟨key, y, here, rfl⟩, rest⟩ := source_packet_agree T mine a b one two v w e f
    refine ⟨rfl, ⟨key ▸ first, ?_⟩, rest⟩
    cases S with
    | false => exact .inl rfl
    | true => exact .inr (starts rfl y here)
  clear starts
  unfold scalar.host.TransitionState.host_packet_arrival
  walk <;> first | exact ‹∀ p : Usize, some _ = some p → owns _ _ _ = true› _ rfl | exact .inl rfl | exact .inr ‹Starts _ _ _›

/-- **A packet that starts at host `n` does the same on the state of its worker**: the same events, the same records,
    and the worker's state is still the part of the serial state. `fresh`: nobody transmits the packet before it starts. -/
theorem host_packet_arrival_same {c c' : alloc.vec.Vec event.Event} {g' l' : State} (P : Part n g l) (host : n.kind = .Host)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0)
    (starts : S = true → ∀ y, packets l parent.payload.val = some y → Starts n g.image y.descriptor)
    (serial : scalar.host.TransitionState.host_packet_arrival S g n parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_packet_arrival S l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n (starting (· = parent.payload.val)) (g, l) g' l' :=
  (packet_arrival_agree (P.twin (starting (· = parent.payload.val)) fun _ h => h ▸ fresh) host rfl rfl starts _ _ serial local' _ _ rfl rfl).symm

/-- **A packet that starts at another host keeps the part of `n`.** `absent`: only the worker of its host has the packet. -/
theorem host_packet_arrival_elsewhere {m : Node} {k k' : State} {c c' : alloc.vec.Vec event.Event} {g' : State} (P : Part n g l) (Q : Part m g k)
    (host : m.kind = .Host) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (absent : packets l parent.payload.val = none)
    (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0)
    (starts : S = true → ∀ y, packets k parent.payload.val = some y → Starts m g.image y.descriptor)
    (serial : scalar.host.TransitionState.host_packet_arrival S g m parent children = ok (.Ok (), g', c))
    (local' : scalar.host.TransitionState.host_packet_arrival S k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (host_packet_arrival_same Q host fresh starts serial local').2.keeps P apart share (fun _ h y at' => by cases h; cases absent.symm.trans at') fun _ h => h ▸ absent

end LocalProof
