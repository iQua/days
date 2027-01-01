import Proof.Dispatch.Scope
import Proof.Dispatch.AnswerCase
import Proof.Dispatch.HostInjected
import Proof.Dispatch.TimeoutRoute
import Proof.Dispatch.Edges
import Proof.Dispatch.Landing
import Proof.Dispatch.PairTick

/-! # A host timer event in rows

A timer can finish a stage, enqueue new packets and set further timers.
`Turn` records the effect on the host store. `turn_arm` shows that the
effect follows `tickPlan` in the `Queues` body. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick hiding Children
open TcpTimeout (sends)

variable {sentBits : SentBits}

/-- The packets that join the queue: the one of the timer, then the new ones. -/
def joining (own : Option image.PacketDescriptor) (b : Born) : List image.PacketDescriptor := own.toList ++ b.fresh

/-- The event wakes the transmitter. -/
def waking (o : scalar.ChildEmission) : Bool := match o.kind with
  | .TxReady => true
  | _ => false

/-- **The plan of a timer event.** `own` is the packet of the timer, if it joins the
    queue. The records of HPCC stay, because no packet that joins has one. The transmitter wakes if the tick sends
    `TxReady`. `mark` is the new stage index of the host, if the tick changed it. -/
def tickPlan (st : Source) (a : Raw) (own : Option image.PacketDescriptor) (b : Born)
    (mark : Option stage_index.HostStageSlot := none) (bitmap : Option image.SackReply := none) : Plan Kept :=
  let p := st.privateState
  let l := line a.key.time_ns (st.serviceQueue, p.waiting) (joining own b)
  { rest := { p.rest with
      state := b.state, segments := b.segments, index := reindex p.rest.index mark
      bitmaps := moved p.rest.bitmaps ((joining own b).map (·.id.val)) bitmap }
    wake := p.wake || b.ops.any waking
    waiting := l.2
    join := { stays := own.isSome, fresh := b.fresh.map (·.id.val), later := b.later, echo := [], queue := l.1 }
    ops := b.ops }

/-- What becomes of the timer's packet: nothing, it joins the queue with this instant as
    its source time, or it ends. Only the packet that a timer carries for later changes. If
    nothing becomes of such a packet, then a new event has it (`again`). -/
inductive Fate (x y : Rust) (a : Raw) (again : Prop) : Option image.PacketDescriptor → Prop
  | same (kept : packets y a.payload.val = packets x a.payload.val)
      (held : ∀ e, packets x a.payload.val = some e → Deferred (kindOf e.descriptor.kind) → again) : Fate x y a again none
  | queued {e} (stored : packets x a.payload.val = some e) (data : kindOf e.descriptor.kind = .data)
      (now : packets y a.payload.val = some { e with sourceTime := some a.key.time_ns.val }) :
      Fate x y a again (some e.descriptor)
  | ended {e} (stored : packets x a.payload.val = some e) (carried : Deferred (kindOf e.descriptor.kind))
      (now : ∀ e', packets y a.payload.val = some e' → e'.descriptor = e.descriptor ∧
        e'.resident.transmitters = e.resident.transmitters ∧ 0 < e'.resident.transmitters ∧ e'.resident.terminal = true) (free : ¬again) : Fate x y a again none

/-- A packet that a timer carries for later is whole. -/
theorem deferred_whole {k : PacketKind} (h : Deferred k) : k ≠ .roceTrimmed := by
  rintro rfl
  rcases h with k | k <;> cases k

/-- A packet that ended has no content. -/
theorem ended_content {y : Rust} {p : Nat} (gone : ∀ e, packets y p = some e → e.resident.terminal = true) : content y p = none := by
  unfold content
  cases now : packets y p with
  | none => rfl
  | some e => simp [gone e now]

/-- **What a tick may send** if `own` joins the queue: a wake, a retransmission timer, or a
    pacing timer. That timer carries a new packet, the event's packet once more, or the `token`
    of a sender. Or the event's packet leaves, as `goes` says. -/
def TickSends (x : Rust) (a : Raw) (own : Option image.PacketDescriptor) (later : List Nat) (token : Nat → Prop)
    (goes : List Recorded → Recorded → Prop) (rows : List Recorded) (r : Recorded) : Prop :=
  r.event.target = a.target ∧ r.marked = false ∧ (r.event.kind = .TxReady ∨
    r.event.kind = .RetransmissionTimeout ∨ r.event.kind = .PacingTimer ∧
      (r.event.payload.val ∈ later ∨ own = none ∧ r.event.payload.val = a.payload.val ∨
        token r.event.payload.val)) ∨
  r.event.kind = .RemoteArrival ∧ r.marked = false ∧ own = none ∧ r.event.payload.val = a.payload.val ∧
    (∃ e, packets x a.payload.val = some e ∧ Deferred (kindOf e.descriptor.kind)) ∧ goes rows r

/-- What a tick did to the state outside the host's row: only the segments of the host `h` changed, and the plan
    has them. -/
structure Wrote (x y : Rust) (h : image.HostState) (b : Born) : Prop where
  flag : y.has_selective_roce = x.has_selective_roce
  form : tabled y.hosts = tabled x.hosts
  notes : TcpBurst.Notes h.generators.val x.tcp_sent_segments y.tcp_sent_segments b.fresh
  segments : (y.tcp_sent_segments.entries.filter fun s => sends h s.1) = b.segments

/-- A tick that sends no TCP segment. -/
theorem Calm.wrote {x y : Rust} {h : image.HostState} {b : Born} (calm : Calm x y)
    (stay : (x.tcp_sent_segments.entries.filter fun s => sends h s.1) = b.segments) : Wrote x y h b :=
  ⟨calm.flag, calm.form, by rw [calm.ledger]; exact .refl _ _ _, by rw [calm.ledger]; exact stay⟩

/-- A receiver's ACK timer starts a reply at the target of the flow.
    Timers of the other kind can only queue data or defer a stage message. -/
def TickFrom (ack : Bool) (h : image.HostState) (b : Born) (p : Nat) (d : image.PacketDescriptor) : Prop :=
  if ack then
    kindOf d.kind = .feedback ∧ p ∉ b.later ∧ d.ecn_marked = false
  else
    TcpTimeout.sends h d.flow = true ∧ Deferred (kindOf d.kind) ∧ (p ∈ b.fresh.map (·.id.val) → kindOf d.kind = .data) ∧
      (p ∈ b.later → d.kind = .Data ∨ d.kind = .StageNotify) ∧ d.ecn_marked = false

theorem TickFrom.fields {ack h b p d} (f : TickFrom ack h b p d) :
    d.ecn_marked = false ∧ kindOf d.kind ≠ .roceTrimmed ∧
    (p ∈ b.fresh.map (·.id.val) → kindOf d.kind = .data ∨ kindOf d.kind = .feedback) ∧
    (p ∈ b.later → Deferred (kindOf d.kind) ∧ (d.kind = .Data ∨ d.kind = .StageNotify)) ∧
    (ack = false → Deferred (kindOf d.kind) ∧ TcpTimeout.sends h d.flow = true) := by
  unfold TickFrom at f
  split at f
  · obtain ⟨rfl, kind, never, plain⟩ := And.intro (by assumption : ack = true) f
    exact ⟨plain, by rw [kind]; decide, fun _ => .inr kind, fun mem => absurd mem never, nofun⟩
  · exact ⟨f.2.2.2.2, deferred_whole f.2.1, fun mem => .inl (f.2.2.1 mem),
      fun mem => ⟨f.2.1, f.2.2.2.1 mem⟩, fun _ => ⟨f.2.1, f.1⟩⟩

/-- Only a newly queued reply can gain a bitmap. -/
def TickBits (old new : ReplyTable) (ids : List Nat) : Option image.SackReply → Prop
  | none => new = old
  | some bits => (∀ p ∈ ids, replyIn new p = some bits) ∧ ∀ p ∉ ids, replyIn new p = replyIn old p

theorem TickBits.away {old new ids bits} (change : TickBits old new ids bits) {p} (away : p ∉ ids) :
    replyIn new p = replyIn old p := by
  cases bits with
  | none => rw [show new = old from change]
  | some _ => exact change.2 p away

/-- **What the shipped code leaves**: the host `h` at `slot` becomes `h'`, and its sender
    makes `b`. -/
structure Turn (SPRAY : Bool) (x y : Rust) (slot : Nat) (a : Raw) (h h' : image.HostState)
    (own : Option image.PacketDescriptor) (b : Born) (before out : Children) (mark : Option stage_index.HostStageSlot := none)
    (token : Nat → Prop := fun _ => False) (goes : List Recorded → Recorded → Prop := fun _ _ => False)
    (ack : Bool := false) (bitmap : Option image.SackReply := none) : Prop where
  old : (states x.hosts)[slot]? = some h
  states : states y.hosts = (states x.hosts).set slot h'
  index : layout y.hosts = relaid x.hosts slot mark
  other : y.local_node = x.local_node ∧ y.image = x.image ∧ y.switch_states = x.switch_states ∧
    y.superseded_timers = x.superseded_timers
  tables : y.switch_queue_bytes = x.switch_queue_bytes ∧ y.switch_pfc_orders = x.switch_pfc_orders
  calm : Wrote x y h b
  erased : erase h' = b.state
  flows : h'.generators.val.map (·.flow) = h.generators.val.map (·.flow)
  line : (h'.queue.contents.map (·.val), (h'.queue.contents.map (·.val)).map (seesIn (packets y))) =
    line a.key.time_ns (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x)))
      (joining own b)
  wake : h'.tx_ready_pending = (h.tx_ready_pending || b.ops.any waking)
  busy : h'.in_service = h.in_service
  departed : h'.departed_packets = h.departed_packets
  records : recordsOf h'.pfc = recordsOf h.pfc
  options : optionsOf h'.tcp_receivers = optionsOf h.tcp_receivers
  bitmaps : TickBits (bitmapsOf h.swift_receivers) (bitmapsOf h'.swift_receivers) ((joining own b).map (·.id.val)) bitmap
  sends : ∃ rows last, Batch a h.next_origin_seq before rows last out ∧
    rows.map Recorded.wire = emits a h.next_origin_seq.val b.ops ∧
    h'.next_origin_seq.val = h.next_origin_seq.val + b.ops.length ∧
    (∀ j : Join, j.later = b.later → rows.filterMap j.brings = b.later) ∧
    (∀ r ∈ rows, TickSends x a own b.later token goes rows r) ∧
    (∀ r ∈ rows, ∀ r' ∈ rows, r.event.kind = .PacingTimer → r'.event.kind = .PacingTimer →
      r.event.payload.val = a.payload.val → r'.event.payload.val = a.payload.val → r = r') ∧
    Fate x y a (∃ r ∈ rows, (r.event.kind = .RemoteArrival ∨ r.event.kind = .PacingTimer) ∧
      r.event.payload.val = a.payload.val) own
  /-- A wake is due now. -/
  due : ∀ o ∈ b.ops, o.kind = .TxReady → o.time_ns = a.key.time_ns
  /-- A wake is for a packet of the queue. -/
  names : ∀ o ∈ b.ops, o.kind = .TxReady → o.payload.val ∈ h'.queue.contents.map (·.val)
  /-- The call saves no length. -/
  lengths : ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p
  /-- The packet of the timer belongs to a sender of this host. -/
  mine : ∀ d, own = some d → TcpTimeout.sends h d.flow = true
  inv : Inv y.packets
  distinct : b.ids.Nodup
  absent : ∀ p ∈ b.ids, packets x p = none ∧ p ≠ a.payload.val
  enters : ∀ p ∈ b.ids, ∃ (d : image.PacketDescriptor) (time : Option Nat), packets y p = some ⟨d, time, ⟨0, false⟩⟩ ∧
    TickFrom ack h b p d
  kept : ∀ p, p ∉ b.ids → p ≠ a.payload.val → packets y p = packets x p
  grows : h.next_payload_seq.val ≤ b.state.next_payload_seq.val
  numbered : ∀ p ∈ b.ids, p % x.image.nodes.val.length = a.target.val ∧
    h.next_payload_seq.val ≤ p / x.image.nodes.val.length ∧
    p / x.image.nodes.val.length < b.state.next_payload_seq.val
  paths : PreservesPaths x y
  /-- Only a packet that joins the queue gets a recorded path. -/
  noted : ∀ p, Noted y p → Noted x p ∨ p ∈ (joining own b).map (·.id.val)
  chosen : ∀ p ∈ (joining own b).map (·.id.val), chosenPath SPRAY y p ≠ none
  /-- The call records each packet that joins the queue, and nothing else. -/
  booked : Completion.Wrote ((joining own b).map .sourced) x y
  /-- The call injects each packet that joins the queue, in this order, and nothing else. -/
  drives : SwitchArm.Drives SPRAY x y a.payload (joining own b)
  fresh : ∀ d ∈ b.fresh, ∃ time, packets y d.id.val = some ⟨d, time, ⟨0, false⟩⟩

variable {SPRAY : Bool} {x y : Rust} {slot : Nat} {a : Raw} {h h' : image.HostState}
  {own : Option image.PacketDescriptor} {b : Born} {before out : Children} {mark : Option stage_index.HostStageSlot}
  {token : Nat → Prop} {goes : List Recorded → Recorded → Prop} {ack : Bool} {bitmap : Option image.SackReply}

/-- A tick whose packet does not leave, and that starts no other sender. -/
theorem Turn.stays (E : Turn SPRAY x y slot a h h' own b before out mark) : Turn SPRAY x y slot a h h' own b before out mark token goes where
  __ := E
  sends := by
    obtain ⟨rows, last, batch, wires, count, brought, sent, rest⟩ := E.sends
    refine ⟨rows, last, batch, wires, count, brought, fun r mem => ?_, rest⟩
    rcases sent r mem with ⟨here, plain, kind | kind | ⟨kind, how⟩⟩ | ⟨_, _, _, _, _, no⟩
    · exact .inl ⟨here, plain, .inl kind⟩
    · exact .inl ⟨here, plain, .inr (.inl kind)⟩
    · exact .inl ⟨here, plain, .inr (.inr ⟨kind, how.imp_right (Or.imp_right fun no => no.elim)⟩)⟩
    · exact no.elim

/-- The row of the host after the call, with its new stage index. -/
abbrev tickRow (sentBits : SentBits) (x y : Rust) (slot : Nat) (h : image.HostState)
    (mark : Option stage_index.HostStageSlot) : Row Kept :=
  row sentBits (reindexed x.hosts slot mark) y.tcp_sent_segments x.image slot h

theorem Turn.queue (E : Turn SPRAY x y slot a h h' own b before out mark token goes ack bitmap) :
    h'.queue.contents.map (·.val) = (tickPlan (hostOf sentBits x slot h) a own b mark bitmap).join.queue := by
  have := congrArg Prod.fst E.line
  simp only [tickPlan, waiting_sees]
  exact this

/-- The row of the host after the call. -/
theorem Turn.rows (E : Turn SPRAY x y slot a h h' own b before out mark token goes ack bitmap)
    (lone : ∀ i k, i ≠ slot → (HostArm.states x.hosts)[i]? = some k → ∀ g ∈ k.generators.val, ∀ g' ∈ h.generators.val, g.flow ≠ g'.flow) :
    hosts sentBits y = (hosts sentBits x).set slot (tickRow sentBits x y slot h' mark) ∧
    (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch := by
  obtain ⟨_, net, switches, _⟩ := E.other
  refine ⟨?_, ?_⟩
  · exact hosts_own E.states E.index net (fun keep off => E.calm.notes.aside keep fun g mem _ _ => off g mem) lone
  · change y.switch_states.val.mapIdx _ = x.switch_states.val.mapIdx _
    rw [switches, E.tables.1, E.tables.2, net]

/-- The private rest of the new row is what the plan says. -/
theorem Turn.rest (E : Turn SPRAY x y slot a h h' own b before out mark token goes ack bitmap)
    (clear : ∀ p ∈ (joining own b).map (·.id.val), recordIn (recordsOf h.pfc) p = none ∧ replyIn (optionsOf h.tcp_receivers) p = none ∧
      replyIn (bitmapsOf h.swift_receivers) p = none) :
    (tickRow sentBits x y slot h' mark).rest = (tickPlan (hostOf sentBits x slot h) a own b mark bitmap).rest := by
  have flows : (fun f => h'.generators.val.any fun g => decide (g.flow = f)) =
      fun f => h.generators.val.any fun g => decide (g.flow = f) := by
    funext f
    have := congrArg (fun l : List event.FlowId => l.any fun g => g = f) E.flows
    simp only [List.any_map] at this
    exact this
  have order := congrArg Prod.fst E.line
  have perm := (List.Perm.of_eq order).trans (line_perm (time := a.key.time_ns) (ps := joining own b) (by simp))
  have records : shown (h'.queue.contents.map (·.val)) (recordsOf h'.pfc) =
      shown (h.queue.contents.map (·.val)) (recordsOf h.pfc) := by
    funext q
    unfold shown
    rw [E.records]
    by_cases new : q ∈ (joining own b).map (·.id.val)
    · rw [(clear q new).1]; simp
    · exact if_congr (by rw [perm.mem_iff, List.mem_append]; simp [new]) rfl rfl
  have options : visible (h'.queue.contents.map (·.val)) (optionsOf h'.tcp_receivers) =
      visible (h.queue.contents.map (·.val)) (optionsOf h.tcp_receivers) := by
    funext q
    unfold visible
    rw [E.options]
    by_cases new : q ∈ (joining own b).map (·.id.val)
    · rw [(clear q new).2.1]; simp
    · exact if_congr (by rw [perm.mem_iff, List.mem_append]; simp [new]) rfl rfl
  have bitmaps : visible (h'.queue.contents.map (·.val)) (bitmapsOf h'.swift_receivers) =
      moved (visible (h.queue.contents.map (·.val)) (bitmapsOf h.swift_receivers)) ((joining own b).map (·.id.val)) bitmap := by
    funext q
    unfold visible
    by_cases new : q ∈ (joining own b).map (·.id.val)
    · have mem := perm.mem_iff.mpr (List.mem_append_right _ new)
      have change := E.bitmaps
      cases bitmap with
      | none =>
        rw [show bitmapsOf h'.swift_receivers = bitmapsOf h.swift_receivers from change, (clear q new).2.2]
        simp [moved, (clear q new).2.2]
      | some v => simp [moved, new, mem, change.1 q new]
    · rw [E.bitmaps.away new]
      cases bitmap <;> simp [moved, new, perm.mem_iff]
  have all : (tickRow sentBits x y slot h' mark).rest = ⟨erase h', (reindexed x.hosts slot mark)[slot]?,
      y.tcp_sent_segments.entries.filter fun s => (fun f => h'.generators.val.any fun g => decide (g.flow = f)) s.1, x.image,
      shown (h'.queue.contents.map (·.val)) (recordsOf h'.pfc), visible (h'.queue.contents.map (·.val)) (optionsOf h'.tcp_receivers),
      visible (h'.queue.contents.map (·.val)) (bitmapsOf h'.swift_receivers)⟩ := rfl
  rw [all, E.erased, flows, records, options, bitmaps, reindexed_at]
  have segments := E.calm.segments
  unfold TcpTimeout.sends at segments
  rw [segments]
  rfl

/-- **The call in rows.** -/
theorem Turn.seats (E : Turn SPRAY x y slot a h h' own b before out mark token goes ack bitmap) (real : Real (hostStorage sentBits) x) (ce : Bool)
    (lone : ∀ i k, i ≠ slot → (HostArm.states x.hosts)[i]? = some k → ∀ g ∈ k.generators.val, ∀ g' ∈ h.generators.val, g.flow ≠ g'.flow) :
    Seats sentBits x y slot (rowOf sentBits x slot h) (tickRow sentBits x y slot h' mark)
      (tickPlan (hostOf sentBits x slot h) a own b mark bitmap).join ce h.next_origin_seq
      (tickPlan (hostOf sentBits x slot h) a own b mark bitmap).ops.length := by
  obtain ⟨rowsY, switchRows⟩ := E.rows (sentBits := sentBits) lone
  obtain ⟨whole, net, switches, _⟩ := E.other
  obtain ⟨_, _, _, _, count, _, _, _, fate⟩ := E.sends
  refine
    { old := ?_, own := rowsY, switches := switchRows, same := ?_, start := rfl, whole := whole
      single := by rw [switches, net]; exact real.single, store := E.inv, net := net
      absent := fun p mem => (E.absent p mem).1, enter := fun p mem => ?_, kept := fun p old e' now => ?_
      intact := fun p mem ⟨e, at', cut⟩ => ?_, lengths := E.lengths }
  · change (hosts sentBits x)[slot]? = _
    rw [hosts, List.getElem?_mapIdx, E.old]; rfl
  · have busy : (tickRow sentBits x y slot h' mark).busy = (rowOf sentBits x slot h).busy := by simp only [rowOf, row, E.busy]; rfl
    have sent : (tickRow sentBits x y slot h' mark).sent = (rowOf sentBits x slot h).sent := by simp only [rowOf, row, E.busy]; rfl
    have departed : (tickRow sentBits x y slot h' mark).departed = (rowOf sentBits x slot h).departed := by
      simp only [rowOf, row, E.departed]
    have queue : (tickRow sentBits x y slot h' mark).queue = _ := E.queue (sentBits := sentBits)
    have cursor : (tickRow sentBits x y slot h' mark).cursor = _ := count
    change _ = Row.one (tickPlan (hostOf sentBits x slot h) a own b mark bitmap).join.queue
      (rowOf sentBits x slot h).busy (rowOf sentBits x slot h).sent (tickRow sentBits x y slot h' mark).wake
      (rowOf sentBits x slot h).departed (h.next_origin_seq.val + b.ops.length) (tickRow sentBits x y slot h' mark).rest
    rw [← queue, ← cursor, ← busy, ← sent, ← departed]
    rfl
  · obtain ⟨d, time, at', from'⟩ := E.enters p mem
    have plain := from'.fields.1
    exact ⟨_, at', by rw [plain]; simp [tickPlan], rfl, rfl⟩
  · by_cases eq : p = a.payload.val
    · subst eq
      cases fate with
      | same same => exact ⟨e', same ▸ now, .refl _, rfl, rfl⟩
      | queued stored _ after =>
        obtain rfl := Option.some.inj (after.symm.trans now)
        exact ⟨_, stored, .refl _, rfl, rfl⟩
      | ended stored _ after =>
        obtain ⟨descriptor, count⟩ := after _ now
        exact ⟨_, stored, descriptor ▸ .refl _, by rw [descriptor], count.1⟩
    · exact ⟨e', (E.kept p old eq).symm.trans now, .refl _, rfl, rfl⟩
  · obtain ⟨d, time, now, from'⟩ := E.enters p mem
    obtain rfl := Option.some.inj (now.symm.trans at')
    exact from'.fields.2.1 cut

/-- **Where the packet of a timer leaves to.** It is a stage message, and it goes to another LP of its course, over a channel of its
    own, and no other child has it. -/
def TickLeaves (image : SimulationImage (family (Role Kept))) (course : Course) (a : Raw) (rows : List Recorded) (r : Recorded) : Prop :=
  (image.packetIdentity a.payload.val).kind = .stageNotify ∧ r.event.target.val ≠ a.target.val ∧ (∃ m ∈ image.nodes, r.event.target.val = m.id) ∧
    (∃ c ∈ image.channels, ChannelCarries image a.target.val r.wire c ∧ ChannelAdvance image (wire a false) r.wire c) ∧
    r.event.target.val ∈ course a.payload.val ∧
    ∀ o ∈ rows, o.event.kind = .RemoteArrival ∨ o.event.kind = .PacingTimer → o.event.payload.val = a.payload.val → o = r

/-- **The arm of the pacing timers**, in runs without spraying where every tick is a
    `Turn`. `turns` is what each sender owes: the shipped call is a `Turn`, its step is the
    plan's, and it keeps what the run says of the senders. `starts` says that the packets of
    a flow start at the host with the flow's sender. -/
theorem turn_handles {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {plans : Plans (Role Kept)}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    {scope : MachineState (family (Role Kept)) → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (solo : OneSender net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (HostArm.states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (turns : ∀ {x y s n a old out h}, scope s → reached x s →
      Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x y s n .HostPacingTimer a old out →
      a.kind = .PacingTimer → Real (hostStorage sentBits) x → n.id = a.target →
      (HostArm.states x.hosts)[n.state_slot.val]? = some h →
      (s.localState ⟨a.target.val, .host, n.state_slot.val⟩).privateState.rest.state = erase h → Older x a h →
      (Books image (wire a false) → a.payload ∉ h.queue.contents ∧ (a.payload.val % x.image.nodes.val.length = a.target.val →
        a.payload.val / x.image.nodes.val.length < h.next_payload_seq.val)) →
      (∀ {p e}, p % x.image.nodes.val.length = a.target.val → h.next_payload_seq.val ≤ p / x.image.nodes.val.length →
        packets y p = some e → Edges.Fits net (factsOf e.descriptor) → fix.identity p = some (factsOf e.descriptor)) →
      (∀ {p}, p % x.image.nodes.val.length = a.target.val → h.next_payload_seq.val ≤ p / x.image.nodes.val.length → ¬Noted x p) →
      ∃ blank h' own b mark ack bitmap, blank.val = [] ∧ (∀ p ∈ b.ids, ∀ e, packets y p = some e → Edges.Fits net (factsOf e.descriptor)) ∧ Turn SPRAY x y n.state_slot.val a h h' own b blank out mark
        (fun p => (image.packetIdentity p).kind = .rocePacingTimer) (TickLeaves image course a) ack bitmap ∧
        (ack = true → ∀ p ∈ b.ids, a.target.val ∈ course p) ∧
        plans .host (hostOf sentBits x n.state_slot.val h) a (tickPlan (hostOf sentBits x n.state_slot.val h) a own b mark bitmap) ∧
        Renewed (rowOf sentBits x n.state_slot.val h).rest (tickPlan (hostOf sentBits x n.state_slot.val h) a own b mark bitmap).rest)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostPacingTimer (Queues image plans) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesFrom buf image (Queues image plans) fix.marks .HostPacingTimer scope := by
  intro x shown before n h' a old children slot prior this _ sync wf live mem owner role call read ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real : Real (hostStorage sentBits) x := sync.valid.2.2.1
  have called : Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x shown before n
      .HostPacingTimer a old children := ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there called
  have told := run.marked there called
  have cuts := run.cuts there called
  have own' : n.id = a.target := UScalar.eq_of_val_eq owner
  have shape : handler .HostPacingTimer = (.host, .pacingTimer) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .PacingTimer := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  have silent : fix.marks a = false := run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])
  have toA : Books image (wire a false) → Books image (project fix.marks a) := fun books => by
    change Books image (wire a (fix.marks a)); rw [silent]; exact books
  have booked := run.booked there
  generalize eqM : descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  rw [slotted] at read
  obtain ⟨h, stateAt⟩ : ∃ h, (states x.hosts)[n.state_slot.val]? = some h := by
    have fits := sync.valid.2.1 _ mem
    have size : ((hostStorage sentBits).rows x .host).length = (states x.hosts).length := List.length_mapIdx
    exact ⟨_, List.getElem?_eq_getElem (size ▸ fits)⟩
  have rowAt : ((hostStorage sentBits).rows x .host)[n.state_slot.val]? = some (rowOf sentBits x n.state_slot.val h) := by
    change (hosts sentBits x)[n.state_slot.val]? = _
    rw [hosts, List.getElem?_mapIdx, stateAt]; rfl
  have here : before.localState ⟨id, .host, n.state_slot.val⟩ = hostOf sentBits x n.state_slot.val h := input read rowAt
  have still := run.still there
  have lengths : x.image.nodes.val.length = image.nodes.length := by rw [still.image]; exact nodes
  have issued := sync.valid.2.2.2.2.2.2.2.1
  have older : Older x a h := by
    intro p waits mine
    rw [lengths] at mine ⊢
    have := issued.held _ mem p.val (by rw [here]; exact List.mem_append_left _ (List.mem_map_of_mem waits)) _ mem
      (owner.trans mine.symm)
    rw [here] at this
    exact this
  -- A packet that the timer carries for later is nowhere.
  have nowhere : Books image (wire a false) → ∀ m ∈ image.nodes, a.payload.val ∉ (before.localState m).wireCopies :=
    fun books => (booked.unused _ live.1 (toA books)).1
  have news : ∀ {p e}, p % x.image.nodes.val.length = a.target.val → h.next_payload_seq.val ≤ p / x.image.nodes.val.length →
      packets shown p = some e → Edges.Fits net (factsOf e.descriptor) → fix.identity p = some (factsOf e.descriptor) := by
    intro p e home above at' meets
    have issued : ¬Below image (reads (H := Kept) SPRAY net fits payloads).counter before p := fun below => by
      rw [lengths] at home above
      have := below _ mem (owner.trans home.symm)
      rw [here] at this
      exact absurd this (Nat.not_lt.mpr above)
    exact run.made there called p _ (identity_whole at' fun cut => by unfold Edges.Fits Edges.FitsBy at meets; rw [show (factsOf e.descriptor).kind = _ from cut] at meets; exact meets.2.2) issued (sized _ meets)
  obtain ⟨blank, hN, own, b, mark, ack, bitmap, empty, meets, E, reverse, does, renewed⟩ := turns prior there called kindA real own' stateAt (by rw [← owner, here]; rfl) older (fun books => by
    refine ⟨fun waits => ?_, fun mine => ?_⟩
    · have := nowhere books _ mem
      rw [here] at this
      exact this (List.mem_append_left _ (List.mem_map_of_mem waits))
    · rw [lengths] at mine ⊢
      have := booked.issued _ live.1 (toA books) _ mem (owner.trans mine.symm)
      rw [here] at this
      exact this) news fun {p} home above => by
    refine run.unnoted there p (.inl fun below => ?_)
    rw [lengths] at home above
    have := below _ mem (owner.trans home.symm)
    rw [here] at this
    exact absurd this (Nat.not_lt.mpr above)
  obtain ⟨rows, last, batch, wires, count, brought, sent, one, fate⟩ := E.sends
  obtain ⟨_, netY, switches, timers⟩ := E.other
  have seats := E.seats (sentBits := sentBits) real (fix.marks a) fun i k other at' g inside g' inside' flow => by
    obtain ⟨p, atP⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨q, atQ⟩ := List.mem_iff_getElem?.mp inside'
    exact other (solo.still still at' stateAt atP atQ flow).1
  have identity : ∀ p f, packets x p = some f → kindOf f.descriptor.kind ≠ .roceTrimmed → fix.identity p = some (factsOf f.descriptor) :=
    fun p f at' whole => run.known there p _ (identity_whole at' whole)
  have books_of : ∀ {e}, packets x a.payload.val = some e → Deferred (kindOf e.descriptor.kind) →
      Books image (wire a false) := fun {e} stored carried =>
    ⟨by simp [EventProof.wire, kindA, kind], by
      change Deferred (image.packetIdentity a.payload.val).kind
      rw [listed.packet (identity _ e stored (deferred_whole carried))]; exact carried⟩
  have books_own : own.isSome = true → Books image (wire a false) := by
    intro on
    cases fate with
    | same => cases on
    | queued stored data => exact books_of stored (.inl data)
    | ended => cases on
  have timer : ∀ {r : Recorded}, Books image r.wire → r.event.kind = .PacingTimer := by
    intro r books
    have := books.1
    cases k : r.event.kind <;> simp [Recorded.wire, EventProof.wire, k, kind] at this ⊢
  have unissued : ∀ p ∈ b.ids, ¬Below image (reads (H := Kept) SPRAY net fits payloads).counter before p := by
    intro p inside below
    obtain ⟨l, r, _⟩ := E.numbered p inside
    rw [lengths] at l r
    have := below _ mem (owner.trans l.symm)
    rw [here] at this
    have this : p / image.nodes.length < h.next_payload_seq.val := this
    omega
  have named : ∀ d, own = some d → d.id.val = a.payload.val ∧ ∃ e, packets x a.payload.val = some e ∧ e.descriptor = d ∧
      kindOf d.kind = .data ∧ packets shown a.payload.val = some { e with sourceTime := some a.key.time_ns.val } := by
    rintro d rfl
    cases fate with
    | queued stored data now => exact ⟨stored_id real.store stored, _, stored, rfl, data, now⟩
  have joins : ∀ p ∈ (joining own b).map (·.id.val), (∃ d, own = some d ∧ p = a.payload.val) ∨ p ∈ b.fresh.map (·.id.val) := by
    intro p inside
    obtain ⟨d, mem', rfl⟩ := List.mem_map.mp inside
    rcases List.mem_append.mp mem' with is | is
    · exact .inl ⟨d, by simpa using is, (named d (by simpa using is)).1⟩
    · exact .inr (List.mem_map_of_mem is)
  have clear : ∀ p ∈ (joining own b).map (·.id.val), recordIn (recordsOf h.pfc) p = none ∧ replyIn (optionsOf h.tcp_receivers) p = none ∧
      replyIn (bitmapsOf h.swift_receivers) p = none := by
    intro p inside
    have none' : HostArm.held x ⟨id, .host, n.state_slot.val⟩ p = SideRecords.empty := by
      rcases joins p inside with ⟨d, is, rfl⟩ | new
      · exact run.bare there _ live.1 (toA (books_own (by rw [is]; rfl))) _ mem
      · exact run.blank there p (unissued p (List.mem_append_left _ new)) _ mem
    unfold HostArm.held at none'
    dsimp only at none'
    rw [stateAt] at none'
    simpa only [SideRecords.empty, SideRecords.mk.injEq, Option.bind_some] using none'
  have rest := E.rest (sentBits := sentBits) clear
  have fixed : ∀ p ∈ b.ids, ∀ f, packets shown p = some f → fix.identity p = some (factsOf f.descriptor) :=
    fun p inside f at' => run.made there called p _ (identity_whole at' (by
      obtain ⟨d, time, now, from'⟩ := E.enters p inside
      obtain rfl := Option.some.inj (now.symm.trans at')
      exact from'.fields.2.1)) (unissued p inside)
      (sized _ (meets p inside f at'))
  have old' : a.payload.val ∉ b.ids := fun inside => (E.absent _ inside).2 rfl
  have perm : (tickPlan (hostOf sentBits x n.state_slot.val h) a own b mark bitmap).join.queue.Perm
      (h.queue.contents.map (·.val) ++ (joining own b).map (·.id.val)) := by
    rw [← E.queue (sentBits := sentBits)]
    exact (List.Perm.of_eq (congrArg Prod.fst E.line)).trans (line_perm (by simp))
  have ids' : (joining own b).map (·.id.val) = (tickPlan (hostOf sentBits x n.state_slot.val h) a own b mark bitmap).join.own a ++ b.fresh.map (·.id.val) := by
    unfold joining
    rw [List.map_append]
    congr 1
    cases d : own with
    | none => simp [tickPlan, Join.own]
    | some d' => simp [tickPlan, Join.own, (named d' d).1]
  refine Seats.shown (plan := tickPlan (hostOf sentBits x n.state_slot.val h) a own b mark bitmap) seats ?apart (filled there) owned ids
    distinct run.quiet told buf held rest' sync wf live mem owner (by rw [shape, kindA]; rfl) ?event (by simp [kindA])
    (by simp [kindA]) (by simp [kindA]) (fun on => .inr (books_own on)) ?arrives ?order ?grows E.distinct ?counted rfl
    (brought _ rfl) ?own ?again ?starts ?heads ?home ?onward booked (run.carried there) empty batch wires (by rw [here]; exact does) ?wake rest ?waiting
    timers still E.paths (fun p now => (E.noted p now).imp_right fun joins => perm.mem_iff.mpr (List.mem_append_right _ joins)) (rest ▸ renewed) E.calm.flag (congrArg Prod.snd E.index) (E.calm.notes.segments still solo.single stateAt) ?shows ?fit ?laters ?joined ?records E.due ?holds (seats.logs unissued E.calm.notes.adds ?stored) stays cuts
    (fun o inside is => .inl (by rw [← E.queue (sentBits := sentBits)]; exact E.names o inside is)) run.mode
    ⟨joining own b, E.booked, ?books, E.drives⟩
  case apart =>
    refine ⟨fun p old => ?_, fun p f old at' gone => ?_, fun p old gone => ?_⟩
    · by_cases eq : p = a.payload.val
      · subst eq
        cases fate with
        | same same => exact .inl (congrArg (Option.map resident) same)
        | queued stored data => exact .inr (nowhere (books_of stored (.inl data)))
        | ended stored carried => exact .inr (nowhere (books_of stored carried))
      · exact .inl (congrArg (Option.map resident) (E.kept p old eq))
    · by_cases eq : p = a.payload.val
      · subst eq
        cases fate with
        | same same => exact .inl ⟨f, same ▸ at', gone⟩
        | queued stored data now =>
          obtain rfl := Option.some.inj (now.symm.trans at')
          exact .inl ⟨_, stored, gone⟩
        | ended stored carried now =>
          have away := nowhere (books_of stored carried)
          refine .inr ⟨fun waits => ?_, fun m declared waits => away m declared (List.mem_append_left _ waits), (now f at').2.2.1⟩
          rcases List.mem_append.mp (perm.mem_iff.mp waits) with waits | new
          · have := away _ mem
            rw [here] at this
            exact this (List.mem_append_left _ waits)
          · rcases joins _ new with ⟨_, is, _⟩ | new
            · cases is
            · exact old' (List.mem_append_left _ new)
      · exact .inl ⟨f, (E.kept p old eq).symm.trans at', gone⟩
    · by_cases eq : p = a.payload.val
      · subst eq
        cases fate with
        | same same => unfold content; rw [same]; exact gone
        | queued stored _ now => simpa [content, stored, now] using gone
        | ended _ _ now => exact ended_content fun e' at' => (now e' at').2.2.2
      · unfold content; rw [E.kept p old eq]; exact gone
  case holds =>
    intro off comes alive
    have books : Books image (wire a false) := by
      rcases comes with comes | books
      · exact absurd comes (by simp [Arrives, EventProof.wire, kindA, kind])
      · rwa [silent] at books
    cases fate with
    | same same held =>
      obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp alive
      obtain ⟨e, stored, _⟩ := Option.bind_eq_some_iff.mp now
      rw [same] at stored
      have deferred := books.2
      change Deferred (image.packetIdentity a.payload.val).kind at deferred
      obtain ⟨u', before', plain⟩ := run.carried there _ live.1 (toA books)
      change content x a.payload.val = some u' at before'
      obtain ⟨e', stored', is⟩ := Option.bind_eq_some_iff.mp before'
      obtain rfl := Option.some.inj (stored.symm.trans stored')
      split at is <;> cases is
      have carried : Deferred (kindOf e.descriptor.kind) := by
        rcases plain.2 with k | k
        · exact .inl (by rw [show e.descriptor.kind = _ from k]; rfl)
        · exact .inr (by rw [show e.descriptor.kind = _ from k]; rfl)
      obtain ⟨r, inside, how, carries⟩ := held e stored carried
      refine ⟨r, inside, how.imp_right fun ticks => ⟨by simp [Recorded.wire, EventProof.wire, ticks, kind], ?_⟩, carries⟩
      change Deferred (image.packetIdentity r.event.payload.val).kind
      rw [carries]; exact deferred
    | queued => simp [tickPlan] at off
    | ended _ _ now => exact absurd (ended_content fun e' at' => (now e' at').2.2.2) alive
  case stored =>
    intro p inside
    obtain ⟨_, now⟩ := E.fresh p inside
    exact ⟨⟨_, now, rfl⟩, perm.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ inside)))⟩
  case event => rw [silent]; intro on; cases on
  case arrives =>
    intro on
    obtain ⟨u, before', plain⟩ := run.carried there _ live.1 (toA (books_own on))
    change content x a.payload.val = some u at before'
    obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp before'
    split at is <;> cases is
    rename_i alive
    cases d : own with
    | none => rw [d] at on; cases on
    | some d' =>
      obtain ⟨_, e', stored', _, _, now⟩ := named d' d
      obtain rfl := Option.some.inj (stored.symm.trans stored')
      refine ⟨⟨_, now, by simpa using alive⟩, ?_⟩
      change ((packets x a.payload.val).map resident).any Resident.marked = _
      rw [stored, silent]
      exact plain.1
  case order =>
    refine perm.trans (List.Perm.of_eq ?_)
    change _ = h.queue.contents.map (·.val) ++ Join.own _ a ++ b.fresh.map (·.id.val)
    rw [List.append_assoc, ids']
  case grows => rw [rest]; exact E.grows
  case counted =>
    intro p inside
    obtain ⟨l, r, u⟩ := E.numbered p inside
    rw [lengths] at l r u
    exact ⟨l.trans owner.symm, r, by rw [rest]; exact u⟩
  case own =>
    intro r inside
    rcases sent r inside with ⟨target, plain, kind' | kind' | ⟨kind', how⟩⟩ | ⟨kind', plain, none', same, ⟨e, stored, carried⟩, notice, away, peer, channel, _⟩
    · exact .inl ⟨target, plain, .inl kind'⟩
    · exact .inl ⟨target, plain, .inr (.inr (.inl kind'))⟩
    · refine .inl ⟨target, plain, .inr (.inl ⟨kind', ?_⟩)⟩
      rcases how with later | ⟨none', same⟩ | token
      · have isNew := List.mem_append_right (b.fresh.map (·.id.val)) later
        obtain ⟨d, time, at', from'⟩ := E.enters _ isNew
        have deferred := (from'.fields.2.2.2.1 later).1
        refine .inr ⟨?_, .inl later⟩
        rw [listed.packet (fixed _ isNew _ at')]; exact deferred
      · have ticks : (project fix.marks a).kind = .pacingTimer := congrArg kind kindA
        have which := (run.begins there _ live.1).timer ticks
        change (image.packetIdentity a.payload.val).kind = _ ∨ Deferred (image.packetIdentity a.payload.val).kind at which
        rw [← same] at which
        exact which.imp_right fun deferred =>
          ⟨deferred, .inr ⟨by simp [tickPlan, none'], ⟨by simp [EventProof.wire, kindA, kind], by
            change Deferred (image.packetIdentity a.payload.val).kind
            rw [← same]; exact deferred⟩, same⟩⟩
      · exact .inl token
    · exact .inr
        { kind := kind', plain := plain, gone := by simp [tickPlan, none'], carries := same, away := away, peer := peer
          channel := channel, books := books_of stored carried, notice := notice }
  case again =>
    intro r inside r' inside' books books' here' here''
    exact one r inside r' inside' (timer books) (timer books') here' here''
  case onward =>
    intro r inside is
    rcases sent r inside with ⟨_, _, k | k | ⟨k, _⟩⟩ | ⟨_, _, _, _, _, _, _, _, _, aim, sole⟩
    · rw [is] at k; cases k
    · rw [is] at k; cases k
    · rw [is] at k; cases k
    · exact ⟨aim, fun o there how => sole o there (how.imp_right timer)⟩
  case starts =>
    intro p inside
    by_cases back : ack = true
    · rw [owner]; exact reverse back p inside
    obtain ⟨d, time, at', from'⟩ := E.enters p inside
    obtain ⟨kind', flow⟩ := from'.fields.2.2.2.2 (Bool.eq_false_iff.mpr back)
    exact starts there mem rfl stateAt (fixed p inside _ at') kind' flow
  case heads =>
    intro r inside is
    rcases sent r inside with ⟨_, _, k | k | ⟨k, _⟩⟩ | ⟨k, _⟩ <;> rw [is] at k <;> cases k
  case home =>
    intro on _
    cases d : own with
    | none => rw [tickPlan, d] at on; cases on
    | some d' =>
      obtain ⟨_, e, stored, eq, data, _⟩ := named d' d
      exact starts there mem rfl stateAt (identity _ e stored (by rw [eq]; exact deferred_whole (.inl data))) (.inl (by change kindOf e.descriptor.kind = _; rw [eq]; exact data))
        (by change TcpTimeout.sends h e.descriptor.flow = _; rw [eq]; exact E.mine d' d)
  case wake =>
    exact E.wake
  case waiting =>
    change (line _ (_, (hostOf sentBits x n.state_slot.val h).privateState.waiting) _).2 =
      (line _ (_, (hostOf sentBits x n.state_slot.val h).privateState.waiting) _).1.map _
    rw [waiting_sees]
    have queue := congrArg Prod.fst E.line
    have waiting := congrArg Prod.snd E.line
    refine (waiting.symm.trans ?_)
    refine Eq.trans ?_ (congrArg (List.map _) queue)
    exact List.map_congr_left fun p _ => (seesIn_table sentBits shown p).symm
  case shows =>
    intro p old
    by_cases eq : p = a.payload.val
    · subst eq
      cases fate with
      | same same => exact .inl (by unfold content; rw [same])
      | queued => exact .inr (.inr (.inr (.inr ⟨.inl rfl, rfl⟩)))
      | ended stored carried _ free =>
        refine .inr (.inr (.inr (.inr ⟨.inr ⟨books_of stored carried, fun r inside how same => free ⟨r, inside, how.imp_right timer, same⟩⟩, rfl⟩)))
    · exact .inl (by unfold content; rw [E.kept p old eq])
  case fit =>
    intro p inside f at'
    exact sized _ (meets p inside f at')
  case laters =>
    intro r _ _ later
    have isNew := List.mem_append_right (b.fresh.map (·.id.val)) later
    obtain ⟨d, _, now, from'⟩ := E.enters _ isNew
    obtain ⟨deferred, which⟩ := from'.fields.2.2.2.1 later
    refine ⟨by rw [listed.packet (fixed _ isNew _ now)]; exact deferred, fun e at' => ?_⟩
    obtain rfl := Option.some.inj (now.symm.trans at')
    exact which
  case joined =>
    intro p inside
    have joined : p ∈ (joining own b).map (·.id.val) := by
      rcases List.mem_append.mp inside with mine | new
      · obtain ⟨on, rfl⟩ := Join.of_own mine
        cases d : own with
        | none => rw [tickPlan, d] at on; cases on
        | some d' => simp [joining, (named d' d).1]
      · unfold joining; rw [List.map_append]; exact List.mem_append_right _ new
    refine ⟨?_, E.chosen p joined⟩
    obtain ⟨f, at', data⟩ : ∃ f, packets shown p = some f ∧ (kindOf f.descriptor.kind = .data ∨ kindOf f.descriptor.kind = .feedback) := by
      rcases joins p joined with ⟨d, is, rfl⟩ | new
      · obtain ⟨_, e, _, eq, data, now⟩ := named d is
        exact ⟨_, now, .inl (by change kindOf e.descriptor.kind = _; rw [eq]; exact data)⟩
      · obtain ⟨d, _, at', from'⟩ := E.enters p (List.mem_append_left _ new)
        exact ⟨_, at', from'.fields.2.2.1 new⟩
    rcases data with data | data <;> exact ⟨f, at', by simp [SwitchArm.Facts.travels, factsOf, data, PacketKind.deliveryLane]⟩
  case books =>
    -- A packet that joins was nowhere, so it has no CE bit in the model.
    rw [silent]
    refine sourced_same listed ids' fun d inside => ?_
    suffices fix.identity d.id.val = some (factsOf d) ∧ d.ecn_marked = false ∧
        d.id.val ∉ (before.localState ⟨id, .host, n.state_slot.val⟩).wireCopies from
      ⟨this.1, this.2.1, fun marked => this.2.2 ((sync.valid.2.2.2.2.1.marks _ mem).2 _ marked).1⟩
    rcases List.mem_append.mp inside with is | is
    · have is : own = some d := by simpa using is
      obtain ⟨eq, e, stored, rfl, data, _⟩ := named d is
      have books := books_own (by rw [is]; rfl)
      obtain ⟨u, before', plain⟩ := run.carried there _ live.1 (toA books)
      change content x a.payload.val = some u at before'
      obtain ⟨e', stored', found⟩ := Option.bind_eq_some_iff.mp before'
      obtain rfl := Option.some.inj (stored.symm.trans stored')
      split at found <;> cases found
      exact ⟨eq ▸ identity _ e stored (deferred_whole (.inl data)), plain.1, eq ▸ nowhere books _ mem⟩
    · have isNew : d.id.val ∈ b.ids := List.mem_append_left _ (List.mem_map_of_mem is)
      obtain ⟨time, now⟩ := E.fresh d is
      obtain ⟨d', _, at', from'⟩ := E.enters _ isNew
      have plain := from'.fields.1
      obtain rfl : d = d' := congrArg (·.descriptor) (Option.some.inj (now.symm.trans at'))
      refine ⟨fixed _ isNew _ now, plain, fun held => ?_⟩
      obtain ⟨l, r, _⟩ := E.numbered _ isNew
      rw [lengths] at l r
      have := issued.held _ mem _ held _ mem (owner.trans l.symm)
      rw [here] at this
      exact absurd this (Nat.not_lt.mpr r)
  case records =>
    intro m declared p
    refine or_iff_not_imp_right.mpr fun no => ?_
    refine held_host (slot := n.state_slot.val) (t := h) (t' := hN) stateAt E.states switches (fun _ _ => ?_) (fun _ _ => ?_) (fun host slot => ?_)
    · rw [E.records]
    · rw [E.options]
    · refine E.bitmaps.away fun inside => no ⟨HostArm.sole owned declared mem ⟨host, slot⟩, .inl ?_⟩
      exact List.mem_append_left _ (perm.mem_iff.mpr (List.mem_append_right _ inside))

/-- The timer handlers that need no earlier frame. -/
theorem turn_arm {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {plans : Plans (Role Kept)}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (solo : OneSender net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (HostArm.states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (turns : ∀ {x y s n a old out h}, reached x s →
      Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x y s n .HostPacingTimer a old out →
      a.kind = .PacingTimer → Real (hostStorage sentBits) x → n.id = a.target →
      (HostArm.states x.hosts)[n.state_slot.val]? = some h → Older x a h →
      (Books image (wire a false) → a.payload ∉ h.queue.contents ∧ (a.payload.val % x.image.nodes.val.length = a.target.val →
        a.payload.val / x.image.nodes.val.length < h.next_payload_seq.val)) →
      (∀ {p e}, p % x.image.nodes.val.length = a.target.val → h.next_payload_seq.val ≤ p / x.image.nodes.val.length →
        packets y p = some e → Edges.Fits net (factsOf e.descriptor) → fix.identity p = some (factsOf e.descriptor)) →
      (∀ {p}, p % x.image.nodes.val.length = a.target.val → h.next_payload_seq.val ≤ p / x.image.nodes.val.length → ¬Noted x p) →
      ∃ blank h' own b mark ack bitmap, blank.val = [] ∧ (∀ p ∈ b.ids, ∀ e, packets y p = some e → Edges.Fits net (factsOf e.descriptor)) ∧ Turn SPRAY x y n.state_slot.val a h h' own b blank out mark
        (fun p => (image.packetIdentity p).kind = .rocePacingTimer) (TickLeaves image course a) ack bitmap ∧
        (ack = true → ∀ p ∈ b.ids, a.target.val ∈ course p) ∧
        plans .host (hostOf sentBits x n.state_slot.val h) a (tickPlan (hostOf sentBits x n.state_slot.val h) a own b mark bitmap) ∧
        Renewed (rowOf sentBits x n.state_slot.val h).rest (tickPlan (hostOf sentBits x n.state_slot.val h) a own b mark bitmap).rest)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostPacingTimer (Queues image plans) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Queues image plans) fix.marks .HostPacingTimer := by
  refine ⟨Queues.protocol ids oracle, HandlesFrom.everywhere (turn_handles (scope := fun _ => True) (SPRAY := SPRAY) owned ids oracle distinct
    listed nodes solo starts ?_ filled sized run buf held rest')⟩
  intro x y s n a old out h _ there call kind real own here _
  exact turns there call kind real own here

end DispatchProof.HostArm
