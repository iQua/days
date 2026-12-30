import Proof.Dispatch.Serve
import Proof.Dispatch.Once
import Proof.Dispatch.BeforeCut

/-! # Packets join a host's queue

Four host arms put packets into their own transmit queue: `host_packet_arrival`
(the packet of the event, and TCP's first window), `host_pacing_timer`,
`host_retransmission_timeout` and `host_remote_arrival` (feedback, and what an
acknowledgment releases). Their protocol steps differ. What the machine sees of
them is the same, and `Joins` states it once. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {R : NodeKind → Type}

/-- **What an arm chooses.** -/
structure Join where
  /-- The event leaves its own packet in the queue, as on arrival at its source. -/
  stays : Bool
  /-- The new packets that wait here, in the order in which they are made. -/
  fresh : List Nat
  /-- The new packets that an event of this call brings here later: an arrival at the
      source, or the timer of the next tick. -/
  later : List Nat
  /-- The new packets that carry the CE bit of the event (DCTCP's echo). -/
  echo : List Nat
  /-- The queue after the call. -/
  queue : List Nat

/-- The packet of the event, if it waits here. -/
def Join.own (j : Join) (a : Raw) : List Nat := if j.stays then [a.payload.val] else []

/-- The CE bit of a packet that waits after the call. -/
def Join.bit (j : Join) (a : Raw) (mark : Bool) (marks : List Nat) (p : Nat) : Bool :=
  marks.contains p || mark && (j.own a ++ j.echo).contains p

/-- The CE marks after the call, in the order of the wire. -/
def Join.marks (j : Join) (a : Raw) (mark : Bool) (busy : Option Nat) (marks : List Nat) : List Nat :=
  j.queue.filter (j.bit a mark marks) ++ busy.toList.filter marks.contains

theorem recordOf_identity {image : SimulationImage (family R)} (oracle : DescriptorOracleWellFormed image)
    (p : Nat) (bit : Bool) : (recordOf image p bit).identity = image.packetIdentity p := by
  have := (oracle p).1
  cases k : image.packetIdentity p
  rw [k] at this; subst this
  simp [recordOf, k, PacketDescriptor.identity, PacketIdentity.toDescriptor]

/-- A switch and the receiving host both record the incoming copy, with the
event's id. A possible cut already changes the size of the queued frame. -/
def arrivalRecord (image : SimulationImage (family R)) (a : Raw) (mark : Bool) : PacketDescriptor :=
  { (image.wirePacket (wire a mark)).toDescriptor mark with id := a.payload.val }

theorem arrivalRecord_observed {image : SimulationImage (family R)} {a : Raw}
    (oracle : DescriptorOracleWellFormed image) (remote : a.kind = .RemoteArrival) (mark bit : Bool) :
    ObservationAt image (wire a mark) (arrivalRecord image a bit) := by
  have named : (image.packetIdentity (wire a mark).payload).id = (wire a mark).payload := (oracle _).1
  unfold arrivalRecord
  rw [show a.payload.val = (image.wirePacket (wire a mark)).id from (wire_id named).symm]
  exact observed_wire named (.inl (congrArg kind remote)) bit

/-- **What the call records**: each packet that joins the queue is injected here, with its CE bit. -/
def Join.sourced (j : Join) (image : SimulationImage (family R)) (a : Raw) (mark : Bool) (marks : List Nat) :
    List PacketDescriptor :=
  (j.own a ++ j.fresh).map fun p => recordOf image p (j.bit a mark marks p)

/-- The counters of these packets. -/
def injected (ps : List PacketDescriptor) : RunSummary :=
  ps.foldr (fun p s => (Trace.sourced p.sizeBytes).add s) RunSummary.zero

/-- The later packet that a child brings. -/
def Join.brings (j : Join) (r : Recorded) : Option Nat :=
  match r.event.kind with
  | .PacketArrival => some r.event.payload.val
  | .PacingTimer => if r.event.payload.val ∈ j.later then some r.event.payload.val else none
  | _ => none

/-- A child that stays at this LP: a wake, a timer, or a later packet of `j`. A pacing timer
    carries the token of a queue pair, a later packet, or the packet of the event once more. -/
def Join.Here (j : Join) (image : SimulationImage (family R)) (a : Raw) (r : Recorded) : Prop :=
  r.event.target = a.target ∧ r.marked = false ∧
    (r.event.kind = .TxReady ∨
      r.event.kind = .PacingTimer ∧ ((image.packetIdentity r.event.payload.val).kind = .rocePacingTimer ∨
        Deferred (image.packetIdentity r.event.payload.val).kind ∧ (r.event.payload.val ∈ j.later ∨
          j.stays = false ∧ Books image (wire a false) ∧ r.event.payload.val = a.payload.val)) ∨
      r.event.kind = .RetransmissionTimeout ∨
      r.event.kind = .PacketArrival ∧ r.event.payload.val ∈ j.later)

/-- **The packet that a timer carried leaves this LP at once.** A stage message does this at
    the end of its lead. It joins no queue, and it has a channel of its own. -/
structure Join.Leaves (j : Join) (image : SimulationImage (family R)) (a : Raw) (r : Recorded) : Prop where
  kind : r.event.kind = .RemoteArrival
  plain : r.marked = false
  gone : j.stays = false
  books : Books image (wire a false)
  notice : (image.packetIdentity a.payload.val).kind = .stageNotify
  carries : r.event.payload.val = a.payload.val
  away : r.event.target.val ≠ a.target.val
  peer : ∃ m ∈ image.nodes, r.event.target.val = m.id
  channel : ∃ c ∈ image.channels, ChannelCarries image a.target.val r.wire c ∧ ChannelAdvance image (wire a false) r.wire c

/-- What a call that joins `j` may send. -/
def Join.Own (j : Join) (image : SimulationImage (family R)) (a : Raw) (r : Recorded) : Prop :=
  j.Here image a r ∨ j.Leaves image a r

/-- Only a timer's packet leaves. -/
theorem Join.Own.here {j : Join} {image : SimulationImage (family R)} {a : Raw} {r : Recorded} (own : j.Own image a r)
    (other : a.kind ≠ .PacingTimer) : j.Here image a r :=
  own.resolve_right fun leaves => other (by
    have := leaves.books.1
    cases k : a.kind <;> simp [EventProof.wire, k, EventProof.kind] at this ⊢)

/-- **Where the packet that leaves goes.** `row` sends it to an LP of its course, and no other
    child has this packet. -/
def Onward (image : SimulationImage (family R)) (course : Course) (a : Raw) (rows : List Recorded) : Prop :=
  ∀ row ∈ rows, row.event.kind = .RemoteArrival → row.event.target.val ∈ course a.payload.val ∧
    ∀ r ∈ rows, r.event.kind = .RemoteArrival ∨ Books image r.wire → r.event.payload.val = a.payload.val → r = row

/-- A call whose children all stay here sends no packet on. -/
theorem Onward.none {image : SimulationImage (family R)} {course : Course} {a : Raw} {rows : List Recorded} {j : Join}
    (own : ∀ r ∈ rows, j.Here image a r) : Onward image course a rows := by
  intro row mem is
  obtain ⟨_, _, k | ⟨k, _⟩ | k | ⟨k, _⟩⟩ := own row mem <;> rw [is] at k <;> cases k

/-- **Packets join the queue of host `n`.** `from'` and `to'` are the LP's
    counter of packet ids before and after the call. -/
structure Joins (image : SimulationImage (family R)) (n : NodeDescriptor) (a : Raw) (mark : Bool)
    (from' to' : Nat) (q : List Nat) (busy : Option Nat) (marks : List Nat) (j : Join)
    (rows : List Recorded) : Prop where
  /-- A packet left in the queue arrived or was held by a timer. -/
  stays : j.stays = true → a.kind = .PacketArrival ∨ Books image (wire a false)
  /-- A packet that comes to wait, that carries a mark or that a timer carried was not here. -/
  absent : j.stays = true ∨ mark = true ∨ Books image (wire a false) → a.payload.val ∉ q ++ busy.toList
  /-- The packets that waited still wait, and `j`'s packets join at any place. -/
  order : j.queue.Perm (q ++ j.own a ++ j.fresh)
  /-- Every new packet has its own id, and the LP's counter makes it. -/
  grows : from' ≤ to'
  distinct : (j.fresh ++ j.later).Nodup
  counted : ∀ p ∈ j.fresh ++ j.later, p % image.nodes.length = n.id ∧
    from' ≤ p / image.nodes.length ∧ p / image.nodes.length < to'
  /-- No packet of the LP has a new packet's id, and neither has the packet of the event if
      it waits here, carries a mark or came with a timer. -/
  unused : ∀ p ∈ j.fresh ++ j.later, p ∉ q ++ busy.toList ∧
    (j.stays = true ∨ mark = true ∨ Books image (wire a false) → p ≠ a.payload.val)
  /-- An echo is new feedback of the flow whose marked data packet arrives. -/
  echo : ∀ p ∈ j.echo, p ∈ j.fresh ∧ a.kind = .RemoteArrival ∧
    (image.packetIdentity a.payload.val).kind = .data ∧ (image.packetIdentity p).kind = .feedback ∧
    (image.packetIdentity p).flow = (image.packetIdentity a.payload.val).flow
  /-- Each later packet comes with one event. -/
  brought : rows.filterMap j.brings = j.later
  children : ∀ r ∈ rows, j.Own image a r
  /-- One timer at most carries the packet of the event once more. -/
  again : ∀ r ∈ rows, ∀ r' ∈ rows, Books image r.wire → Books image r'.wire →
    r.event.payload.val = a.payload.val → r'.event.payload.val = a.payload.val → r = r'

/-! ## What the machine sees -/

section Effects

variable {image : SimulationImage (family R)} {n : NodeDescriptor} {a : Raw} {mark : Bool}
  {from' to' : Nat} {q marks : List Nat} {busy : Option Nat} {j : Join} {rows : List Recorded}

theorem Joins.mem (joins : Joins image n a mark from' to' q busy marks j rows) {p : Nat} :
    p ∈ j.queue ↔ p ∈ q ∨ p ∈ j.own a ∨ p ∈ j.fresh := by
  rw [joins.order.mem_iff]; simp only [List.mem_append, or_assoc]

theorem Join.of_own {j : Join} {p : Nat} (mem : p ∈ j.own a) : j.stays = true ∧ p = a.payload.val := by
  unfold Join.own at mem
  split at mem
  · rename_i stays; exact ⟨stays, List.mem_singleton.mp mem⟩
  · cases mem

/-- No packet is at the LP twice after the call. -/
theorem Joins.unique (joins : Joins image n a mark from' to' q busy marks j rows)
    (once : (q ++ busy.toList).Nodup) : (j.queue ++ busy.toList).Nodup := by
  obtain ⟨waits, serves, apart⟩ := List.nodup_append.mp once
  have own : ∀ p ∈ j.own a, p ∉ q ++ busy.toList := fun p mem => by
    obtain ⟨stays, rfl⟩ := Join.of_own mem; exact joins.absent (.inl stays)
  have new : ∀ p ∈ j.fresh, p ∉ q ++ busy.toList ∧
      (j.stays = true ∨ mark = true ∨ Books image (wire a false) → p ≠ a.payload.val) := fun p mem =>
    joins.unused p (List.mem_append_left _ mem)
  have queue : j.queue.Nodup := by
    rw [joins.order.nodup_iff]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨waits, ?_, ?_⟩,
      (List.nodup_append.mp joins.distinct).1, ?_⟩
    · unfold Join.own; split <;> simp
    · rintro p left r right rfl
      exact own p right (List.mem_append_left _ left)
    · rintro p left r right rfl
      rcases List.mem_append.mp left with left | left
      · exact (new p right).1 (List.mem_append_left _ left)
      · exact (new p right).2 (.inl (Join.of_own left).1) (Join.of_own left).2
  refine List.nodup_append.mpr ⟨queue, serves, ?_⟩
  rintro p left r right rfl
  rcases joins.mem.mp left with left | left | left
  · exact apart p left p right rfl
  · exact own p left (List.mem_append_right _ right)
  · exact (new p left).1 (List.mem_append_right _ right)

theorem Join.mem_marks {j : Join} {p : Nat} : p ∈ j.marks a mark busy marks ↔
    (p ∈ j.queue ∧ j.bit a mark marks p = true) ∨ (p ∈ busy.toList ∧ p ∈ marks) := by
  simp [Join.marks]

theorem Join.bit_iff {j : Join} {p : Nat} : j.bit a mark marks p = true ↔
    p ∈ marks ∨ mark = true ∧ (p ∈ j.own a ∨ p ∈ j.echo) := by
  simp [Join.bit]

/-- **The records show the CE bit of the wire.** -/
theorem Joins.sourced (joins : Joins image n a mark from' to' q busy marks j rows)
    {old new : Private (R n.kind)}
    (valid : LocalMarksValid image (⟨old, q, busy.toList, marks⟩ : RoleState (family R) n.kind)) :
    ∀ packet ∈ j.sourced image a mark marks, packet.ecnMarked =
      observedMark (wire a mark) (⟨old, q, busy.toList, marks⟩ : RoleState (family R) n.kind)
        (⟨new, j.queue, busy.toList, j.marks a mark busy marks⟩ : RoleState (family R) n.kind) packet.id := by
  intro packet mem
  obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
  have held : p ∈ j.queue := joins.mem.mpr (.inr (List.mem_append.mp inside))
  change j.bit a mark marks p = observedMark _ _ _ p
  simp only [observedMark]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, List.contains_iff_mem, Join.mem_marks, incomingMark, wire, beq_iff_eq, Bool.and_eq_true]
  constructor
  · exact fun bit => .inr (.inl ⟨held, bit⟩)
  · rintro ((old' | ⟨rfl, on⟩) | (⟨_, bit⟩ | ⟨_, old'⟩))
    · exact Join.bit_iff.mpr (.inl old')
    · rcases List.mem_append.mp inside with own | new
      · exact Join.bit_iff.mpr (.inr ⟨on, .inl own⟩)
      · exact absurd rfl ((joins.unused _ (List.mem_append_left _ new)).2 (.inr (.inl on)))
    · exact bit
    · exact Join.bit_iff.mpr (.inl old')

private theorem queue_owner {p r : Nat} :
    ownedQueueReference image n.id p = ownedQueueReference image n.id r → p = r := fun eq => by
  cases congrArg OwnedPacketReference.owner eq; rfl

private theorem wire_owner {p r : Nat} :
    ownedInServiceReference image n.id p = ownedInServiceReference image n.id r → p = r := fun eq => by
  cases congrArg OwnedPacketReference.owner eq; rfl

/-- No child completes a transmission. -/
theorem Joins.incomplete (joins : Joins image n a mark from' to' q busy marks j rows) :
    ∀ r ∈ rows, r.wire.kind ≠ .txComplete := by
  intro r mem
  change kind r.event.kind ≠ _
  rcases joins.children r mem with ⟨_, _, k | ⟨k, _⟩ | k | ⟨k, _⟩⟩ | leaves
  all_goals first | (rw [k]; simp [kind]; done) | (rw [leaves.kind]; simp [kind])

/-- Positions in the run of the packets that a host queues or emits. A remote
arrival is consumed. Any reply joins the queue under its own packet id. -/
structure JoinOrder (image : SimulationImage (family R)) (n : NodeDescriptor) (a : Raw)
    (mark : Bool) (j : Join) (rows : List Recorded) : Prop where
  parent : (wire a mark).kind ≠ .retransmissionTimeout → EventCopyValid image (wire a mark)
  queue : ∀ p ∈ j.own a ++ j.fresh,
    BeforeCut image (wire a mark) (rows.map Recorded.wire) p ∧ image.headerAt n.id p = false
  consumed : (wire a mark).kind = .remoteArrival → a.payload.val ∉ j.queue
  sent : ∀ row ∈ rows, row.wire.kind ≠ .retransmissionTimeout →
    row.wire.key.originNode = n.id ∧ BeforeCut image (wire a mark) (rows.map Recorded.wire) row.wire.payload

/-- Children of a host join start before a cut of the packet they name.
In particular a later packet's arrival at its own source uses its original form. -/
theorem JoinOrder.children (order : JoinOrder image n a mark j rows)
    {before : RoleState (family R) n.kind} {r : TransitionResult (family R) n.kind}
    (sent : r.children = rows.map Recorded.wire) :
    ∀ c ∈ r.children, c.kind ≠ .retransmissionTimeout →
      ChildCopyValid image n (wire a mark) before r c := by
  rw [sent]
  intro c mem real
  obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨origin, first⟩ := order.sent row inside real
  obtain ⟨valid, plain⟩ := first.sent _ mem rfl real
  refine ⟨valid, fun _ => ?_, fun _ h => by rw [plain] at h; cases h⟩
  rw [origin] at plain
  unfold SentCopyValid
  cases cut : image.cut row.wire.payload with
  | none => trivial
  | some how =>
    refine ⟨origin, ?_⟩
    rw [plain, ite_eq_right (by decide)]
    cases how with
    | imported => exact absurd cut first.original
    | arrival i k ds => exact first.earlier i k ds cut

theorem JoinOrder.slots (order : JoinOrder image n a mark j rows)
    (joins : Joins image n a mark from' to' q busy marks j rows)
    (notDone : (wire a mark).kind ≠ .txComplete)
    {old new : Private (R n.kind)} {r : TransitionResult (family R) n.kind}
    (state : r.nextState = ⟨new, j.queue, busy.toList, j.marks a mark busy marks⟩) :
    CopySlotsValid image n (wire a mark) ⟨old, q, busy.toList, marks⟩ r := by
  refine ⟨fun eq => absurd eq notDone, ?_, ?_⟩
  · rw [state]
    intro p mem fresh
    have here : p ∈ j.queue := mem
    have added := (joins.mem.mp here).resolve_left fresh
    obtain ⟨first, plain⟩ := order.queue p (List.mem_append.mpr added)
    apply first.enqueued plain
    intro eq remote
    change a.payload.val = p at eq
    exact absurd (eq.symm ▸ here) (order.consumed remote)
  · rw [state]
    exact fun _ mem fresh => absurd mem fresh

/-- A source observation uses the original descriptor before any cut. A
remote arrival that causes the injection cannot itself be the new packet. -/
theorem JoinOrder.observation (order : JoinOrder image n a mark j rows)
    (joins : Joins image n a mark from' to' q busy marks j rows)
    (oracle : DescriptorOracleWellFormed image) (notDone : a.kind ≠ .TxComplete)
    {d : PacketDescriptor} (mem : d ∈ j.sourced image a mark marks) : ObservationAt image (wire a mark) d := by
  obtain ⟨p, added, rfl⟩ := List.mem_map.mp mem
  obtain ⟨first, _⟩ := order.queue p added
  have own : p ∈ j.queue := joins.mem.mpr (.inr (List.mem_append.mp added))
  have done : (wire a mark).kind ≠ .txComplete := by
    change kind a.kind ≠ _
    revert notDone
    cases a.kind <;> simp [kind]
  have other : ¬ (p = (wire a mark).payload ∧ ((wire a mark).kind = .remoteArrival ∨
      (wire a mark).kind = .txComplete)) := by
    rintro ⟨rfl, remote | complete⟩
    · exact order.consumed remote own
    · exact done complete
  unfold ObservationAt
  simp only [recordOf_identity oracle, show ∀ bit, (recordOf image p bit).id = p from fun _ => rfl]
  cases eq : image.cut p with
  | none => trivial
  | some cut =>
    simp only [ite_eq_right other, true_and]
    cases cut with
    | imported => exact first.original eq
    | arrival i k ds => exact first.earlier i k ds eq

/-- No mark can be echoed from a header. -/
private theorem marks_incoming {old new : Private (R n.kind)} {r : TransitionResult (family R) n.kind}
    (state : r.nextState = ⟨new, j.queue, busy.toList, j.marks a mark busy marks⟩)
    (silent : j.echo = []) :
    ∀ p ∈ r.nextState.marked, incomingMark (wire a mark)
      (⟨old, q, busy.toList, marks⟩ : RoleState (family R) n.kind) p = true := by
  rw [state]
  intro p mem
  suffices p ∈ marks ∨ a.payload.val = p ∧ mark = true by
    simpa [incomingMark, wire] using this
  rcases Join.mem_marks.mp mem with ⟨_, bit⟩ | ⟨_, was⟩
  · rcases Join.bit_iff.mp bit with was | ⟨on, own | echo⟩
    · exact .inl was
    · exact .inr ⟨(Join.of_own own).2.symm, on⟩
    · rw [silent] at echo; cases echo
  · exact .inl was

/-- **The machine effects of a call that puts packets into its queue.** `r` may
    carry any observations of the arm. `timers` is trivial except for the
    arrival of feedback, which may release a sender's timer. -/
theorem Joins.effects (joins : Joins image n a mark from' to' q busy marks j rows)
    (owner : n.id = a.target.val) (host : n.kind = .host) (kind' : a.kind ≠ .TxComplete)
    {old new : Private (R n.kind)} {r : TransitionResult (family R) n.kind}
    (once : (q ++ busy.toList).Nodup)
    (event : EventMarkValid image (wire a mark))
    (valid : LocalMarksValid image (⟨old, q, busy.toList, marks⟩ : RoleState (family R) n.kind))
    (state : r.nextState = ⟨new, j.queue, busy.toList, j.marks a mark busy marks⟩)
    (sent : r.children = rows.map Recorded.wire)
    (acquired : r.packetReferenceIncrements = (j.own a ++ j.fresh).map (ownedQueueReference image n.id))
    (released : r.packetReferenceConsumptions = eventPacketReferences image (wire a mark))
    (machine : MachineState (family R))
    (timers : TimerUpdateValid image n (wire a mark) ⟨old, q, busy.toList, marks⟩ r machine.pending)
    (copies : JoinOrder image n a mark j rows)
    (arrivals : TrimArrivalValid image n (wire a mark) ⟨old, q, busy.toList, marks⟩ r)
    (silent : (wire a mark).kind = .remoteArrival → (image.wirePacket (wire a mark)).kind = .roceTrimmed →
      j.echo = [])
    (observed : ∀ packet ∈ r.observedPackets, packet.ecnMarked =
      observedMark (wire a mark) (⟨old, q, busy.toList, marks⟩ : RoleState (family R) n.kind) r.nextState packet.id) :
    Effects image machine ⟨n, wire a mark, ⟨old, q, busy.toList, marks⟩, r⟩ := by
  have unique := joins.unique once
  have order := joins.order.map (ownedQueueReference image n.id)
  have after : ownedRoleStateReferences image n r.nextState =
      j.queue.map (ownedQueueReference image n.id) ++
        busy.toList.map (ownedInServiceReference image n.id) := by rw [state]; rfl
  have before : ownedRoleStateReferences image n
      (⟨old, q, busy.toList, marks⟩ : RoleState (family R) n.kind) =
      q.map (ownedQueueReference image n.id) ++
        busy.toList.map (ownedInServiceReference image n.id) := rfl
  refine ⟨?_, ?_, ?_, timers, ?_, ?_⟩
  · dsimp only
    rw [released]
    refine .of_eq ?_
    have none : stateReferenceConsumptions image n ⟨old, q, busy.toList, marks⟩ r.nextState = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x mem
      have count := List.count_pos_iff.mpr mem
      rw [stateReferenceConsumptions, after, before, count_listBagDifference, List.count_append,
        List.count_append, order.count_eq] at count
      simp only [List.map_append, List.count_append] at count
      omega
    rw [none, List.append_nil]
  · unfold ReferenceIncrementsValid
    dsimp only
    rw [acquired, List.perm_iff_count]
    intro x
    rw [stateReferenceIncrements, after, before, count_listBagDifference, List.count_append,
      List.count_append, order.count_eq]
    simp only [List.map_append, List.count_append]
    omega
  · dsimp only
    rw [after]
    obtain ⟨waits, serves, _⟩ := List.nodup_append.mp unique
    refine List.nodup_append.mpr ⟨waits.map fun _ _ => queue_owner, serves.map fun _ _ => wire_owner, ?_⟩
    intro x left y right eq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp left
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp right
    cases congrArg OwnedPacketReference.owner eq
  · have done : (wire a mark).kind ≠ .txComplete := by
      change kind a.kind ≠ _
      revert kind'
      cases a.kind <;> simp [kind]
    refine ⟨?_, arrivals, ?_, copies.slots joins done state, copies.parent, copies.children sent⟩
    case refine_2 =>
      intro remote header
      rcases header with header | ⟨sw, _⟩
      · exact marks_incoming state (silent remote (header_copy header))
      · rw [host] at sw; cases sw
    have unchanged : serviceSnapshot image n (wire a mark)
        (⟨old, q, busy.toList, marks⟩ : RoleState (family R) n.kind) r =
          ⟨old, q, busy.toList, marks⟩ := by
      unfold serviceSnapshot
      split
      · split
        · split
          · rename_i h; have sw := h.1.1; rw [host] at sw; cases sw
          · rfl
        · rfl
      · rfl
    rw [unchanged]
    have carries : ∀ p ∈ j.marks a mark busy marks, (image.packetIdentity p).kind.carriesMark := by
      intro p mem
      rcases Join.mem_marks.mp mem with ⟨_, bit⟩ | ⟨_, old'⟩
      · rcases Join.bit_iff.mp bit with old' | ⟨on, own | echo⟩
        · exact (valid.2 p old').2
        · obtain ⟨_, rfl⟩ := Join.of_own own; exact (event on).1
        · rw [(joins.echo p echo).2.2.2.1]; trivial
      · exact (valid.2 p old').2
    refine ⟨event, fun eq => absurd eq done, valid, ?_, ?_, ?_, ?_, observed⟩
    · rw [state]
      refine ⟨?_, fun p mem => ⟨?_, carries p mem⟩⟩
      · refine List.nodup_append.mpr
          ⟨(List.nodup_append.mp unique).1.filter _, (List.nodup_append.mp unique).2.1.filter _, ?_⟩
        intro p left v right eq
        exact (List.nodup_append.mp unique).2.2 p (List.mem_filter.mp left).1 v
          (List.mem_filter.mp right).1 eq
      · rcases Join.mem_marks.mp mem with ⟨held, _⟩ | ⟨held, _⟩
        · exact List.mem_append_left _ held
        · exact List.mem_append_right _ held
    · rw [state]
      intro p held bit
      have bit : p ∈ marks ∨ a.payload.val = p ∧ mark = true := by
        simpa [incomingMark, wire] using bit
      refine Join.mem_marks.mpr ?_
      rcases List.mem_append.mp held with held | held
      · refine .inl ⟨held, Join.bit_iff.mpr ?_⟩
        rcases bit with old' | ⟨rfl, on⟩
        · exact .inl old'
        · rcases joins.mem.mp held with waits | own | new
          · exact absurd (List.mem_append_left _ waits) (joins.absent (.inr (.inl on)))
          · exact .inr ⟨on, .inl own⟩
          · exact absurd rfl ((joins.unused _ (List.mem_append_left _ new)).2 (.inr (.inl on)))
      · rcases bit with old' | ⟨rfl, on⟩
        · exact .inr ⟨held, old'⟩
        · exact absurd (List.mem_append_right _ held) (joins.absent (.inr (.inl on)))
    · rw [state]
      intro p mem
      have incoming : p ∈ marks ∨ a.payload.val = p ∧ mark = true →
          incomingMark (wire a mark) (⟨old, q, busy.toList, marks⟩ : RoleState (family R) n.kind) p = true :=
        fun h => by simpa [incomingMark, wire] using h
      rcases Join.mem_marks.mp mem with ⟨held, bit⟩ | ⟨_, old'⟩
      · rcases Join.bit_iff.mp bit with old' | ⟨on, own | echo⟩
        · exact .inl (incoming (.inl old'))
        · exact .inl (incoming (.inr ⟨(Join.of_own own).2.symm, on⟩))
        · obtain ⟨new, came, data, feedback, flow⟩ := joins.echo p echo
          refine .inr (.inr ⟨host, congrArg kind came, on, data, feedback, flow, ?_, ?_⟩)
          · exact (joins.unused p (List.mem_append_left _ new)).1
          · change p ∈ r.nextState.serviceQueue; rw [state]; exact held
      · exact .inl (incoming (.inl old'))
    · intro c mem
      rw [sent] at mem
      obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
      change row.marked = ((kind row.event.kind == .remoteArrival || kind row.event.kind == .txComplete) &&
        marks.contains row.event.payload.val)
      rcases joins.children row inside with ⟨_, unmarked, how⟩ | leaves
      · have : (kind row.event.kind == .remoteArrival || kind row.event.kind == .txComplete) = false := by
          rcases how with k | ⟨k, _⟩ | k | ⟨k, _⟩ <;> rw [k] <;> rfl
        rw [this, unmarked, Bool.false_and]
      · have silent : marks.contains row.event.payload.val = false := by
          rw [Bool.eq_false_iff]
          intro old'
          have held := (valid.2 _ (List.contains_iff_mem.mp old')).1
          rw [leaves.carries] at held
          exact joins.absent (.inr (.inr leaves.books)) held
        rw [leaves.plain, silent, Bool.and_false]
  · intro c mem away
    dsimp only at mem
    rw [sent] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    rcases joins.children row inside with here | leaves
    · refine absurd ?_ away
      change row.event.target.val = n.id
      rw [here.1, owner]
    · obtain ⟨c, declared, carries, advance⟩ := leaves.channel
      exact ⟨c, declared, owner ▸ carries, advance⟩

end Effects

/-! ## What the arm owes the shared invariants -/

section Machine

variable {image : SimulationImage (family R)} {n : NodeDescriptor} {a : Raw} {mark : Bool}
  {from' to' : Nat} {q marks : List Nat} {busy : Option Nat} {j : Join} {rows : List Recorded}
  {s : MachineState (family R)} {old new : Private (R n.kind)} {r : TransitionResult (family R) n.kind}

/-- The states around one call that joins `j`. -/
structure Join.Around (j : Join) (n : NodeDescriptor) (a : Raw) (mark : Bool) (q marks : List Nat)
    (busy : Option Nat) (rows : List Recorded) (s : MachineState (family R))
    (old new : Private (R n.kind)) (r : TransitionResult (family R) n.kind) : Prop where
  before : s.localState n = ⟨old, q, busy.toList, marks⟩
  after : r.nextState = ⟨new, j.queue, busy.toList, j.marks a mark busy marks⟩
  sent : r.children = rows.map Recorded.wire

/-- A child that brings a packet brings a later packet of `j` to this LP, or it is the packet
    of the timer, which leaves. -/
theorem Joins.arrives (joins : Joins image n a mark from' to' q busy marks j rows)
    {row : Recorded} (mem : row ∈ rows) (came : Arrives row.wire) :
    row.event.target = a.target ∧ row.event.kind = .PacketArrival ∧ row.event.payload.val ∈ j.later ∨
      j.Leaves image a row := by
  rcases joins.children row mem with ⟨aim, _, k | ⟨k, _⟩ | k | arrival⟩ | leaves
  all_goals first
    | exact .inr leaves
    | exact .inl ⟨aim, arrival⟩
    | (rcases came with c | c <;> simp [Recorded.wire, EventProof.wire, k, kind] at c)

/-- A child for another LP carries a stage message, which has a lane of its own. -/
theorem Joins.lane (joins : Joins image n a mark from' to' q busy marks j rows) (row : Recorded) (mem : row ∈ rows)
    (is : row.wire.kind = .remoteArrival) : (image.packetIdentity row.wire.payload).kind.deliveryLane ≠ some .service := by
  rcases joins.arrives mem (.inl is) with ⟨_, arrival, _⟩ | leaves
  · change EventProof.kind row.event.kind = _ at is; rw [arrival] at is; cases is
  · change (image.packetIdentity row.event.payload.val).kind.deliveryLane ≠ _
    rw [leaves.carries, leaves.notice]; simp [PacketKind.deliveryLane]

/-- The later packets are not here after the call. -/
theorem Joins.away (joins : Joins image n a mark from' to' q busy marks j rows) {p : Nat}
    (mem : p ∈ j.later) : p ∉ j.queue ++ busy.toList := by
  have new := joins.unused p (List.mem_append_right _ mem)
  intro held
  rcases List.mem_append.mp held with held | held
  · rcases joins.mem.mp held with left | left | left
    · exact new.1 (List.mem_append_left _ left)
    · exact new.2 (.inl (Join.of_own left).1) (Join.of_own left).2
    · exact (List.nodup_append.mp joins.distinct).2.2 p left p mem rfl
  · exact new.1 (List.mem_append_right _ held)

/-- One call brings a later packet once. -/
theorem Joins.once (joins : Joins image n a mark from' to' q busy marks j rows)
    {one two : Recorded} (here : one ∈ rows) (there : two ∈ rows) {p : Nat}
    (first : j.brings one = some p) (second : j.brings two = some p) : one = two := by
  have distinct := (List.nodup_append.mp joins.distinct).2.1
  rw [← joins.brought, List.Nodup, List.pairwise_filterMap] at distinct
  by_contra differ
  exact @List.Pairwise.forall _ _ _ ⟨fun x y h b mb c mc eq => h c mc b mb eq.symm⟩ distinct
    _ here _ there differ p first p second rfl

/-- A later packet is not the one that the timer carried. -/
theorem Joins.other (joins : Joins image n a mark from' to' q busy marks j rows) (books : Books image (wire a false))
    {p : Nat} (mem : p ∈ j.later) : p ≠ a.payload.val :=
  (joins.unused p (List.mem_append_right _ mem)).2 (.inr (.inr books))

theorem Joins.single {course : Course} (joins : Joins image n a mark from' to' q busy marks j rows)
    (onward : Onward image course a rows)
    {one two : Recorded} (here : one ∈ rows) (there : two ∈ rows) (first : Arrives one.wire)
    (second : Arrives two.wire) (same : one.event.payload.val = two.event.payload.val) : one = two := by
  rcases joins.arrives here first with ⟨_, k, new⟩ | leaves <;> rcases joins.arrives there second with ⟨_, k', new'⟩ | leaves'
  · exact joins.once here there (p := one.event.payload.val) (by simp [Join.brings, k]) (by simp [Join.brings, k', same])
  · exact absurd (same.trans leaves'.carries) (joins.other leaves'.books new)
  · exact absurd (same.symm.trans leaves.carries) (joins.other leaves.books new')
  · exact (onward two there leaves'.kind).2 one here (.inl leaves.kind) leaves.carries

/-- The new ids are unused, because the LP's counter makes them. -/
theorem Joins.unissued {next : Counter (family R)} (issued : Issued image next s)
    (member : n ∈ image.nodes) (start : from' = next (s.localState n))
    (joins : Joins image n a mark from' to' q busy marks j rows) :
    ∀ p ∈ j.fresh ++ j.later, ¬Below image next s p ∧ Unused image s p := by
  intro p mem
  obtain ⟨home, low, _⟩ := joins.counted p mem
  have fresh : ¬Below image next s p := fun below => by
    have less : p / image.nodes.length < next (s.localState n) := below n member home.symm
    exact Nat.not_lt.mpr (start ▸ low) less
  exact ⟨fresh, fun m declared held => fresh (issued.held m declared _ held),
    fun b pending came eq => fresh (eq ▸ issued.flying b pending came)⟩

/-- The event's packet came over a link, or a timer carried it and it was nowhere. -/
theorem Joins.arrived (joins : Joins image n a mark from' to' q busy marks j rows) {p : Nat}
    (own : p ∈ j.own a) : p = (wire a mark).payload ∧
      (Arrives (wire a mark) ∨ Books image (wire a mark)) := by
  obtain ⟨stays, rfl⟩ := Join.of_own own
  exact ⟨rfl, (joins.stays stays).imp
      (fun k => .inr (show kind a.kind = _ by rw [k]; rfl)) fun is => is⟩

/-- **`Joins` for a call of the run.** The run's invariants give `absent` and
    `unused`: an arriving packet is not at its target, and ids at or above the
    LP's counter are new. -/
theorem Joins.of {course : Course} {next : Counter (family R)} (issued : Issued image next s)
    (booked : Booked image next s)
    (on : OnCourse image course s) (member : n ∈ image.nodes) (live : wire a mark ∈ s.pending)
    (owner : n.id = a.target.val) (held : (s.localState n).wireCopies = q ++ busy.toList)
    (start : from' = next (s.localState n))
    (event : EventMarkValid image (wire a mark)) (kind' : a.kind ≠ .TxComplete)
    (stays : j.stays = true → a.kind = .PacketArrival ∨ Books image (wire a false))
    (order : j.queue.Perm (q ++ j.own a ++ j.fresh)) (grows : from' ≤ to')
    (distinct : (j.fresh ++ j.later).Nodup)
    (counted : ∀ p ∈ j.fresh ++ j.later, p % image.nodes.length = n.id ∧
      from' ≤ p / image.nodes.length ∧ p / image.nodes.length < to')
    (echo : ∀ p ∈ j.echo, p ∈ j.fresh ∧ a.kind = .RemoteArrival ∧
      (image.packetIdentity a.payload.val).kind = .data ∧ (image.packetIdentity p).kind = .feedback ∧
      (image.packetIdentity p).flow = (image.packetIdentity a.payload.val).flow)
    (brought : rows.filterMap j.brings = j.later)
    (children : ∀ r ∈ rows, j.Own image a r)
    (again : ∀ r ∈ rows, ∀ r' ∈ rows, Books image r.wire → Books image r'.wire →
      r.event.payload.val = a.payload.val → r'.event.payload.val = a.payload.val → r = r') :
    Joins image n a mark from' to' q busy marks j rows := by
  have arrives : j.stays = true ∨ mark = true ∨ Books image (wire a false) →
      Arrives (wire a mark) ∨ Books image (wire a mark) := by
    rintro (own | marked | is)
    · exact (stays own).imp (fun k => .inr (show kind a.kind = _ by rw [k]; rfl)) fun is => is
    · rcases (event marked).2 with ⟨came, _⟩ | came | done
      · exact .inl (.inr came)
      · exact .inl (.inl came)
      · change kind a.kind = _ at done
        cases k : a.kind <;> simp_all [kind]
    · exact .inr is
  have fresh : ∀ p ∈ j.fresh ++ j.later, ¬Below image next s p := fun p mem below => by
    obtain ⟨home, low, _⟩ := counted p mem
    have less : p / image.nodes.length < next (s.localState n) := below n member home.symm
    exact Nat.not_lt.mpr (start ▸ low) less
  refine ⟨stays, fun own here => ?_, order, grows, distinct, counted, fun p mem => ⟨fun here => ?_,
    fun own eq => ?_⟩, echo, brought, children, again⟩
  · rcases arrives own with came | is
    · exact ((on.flying _ live came).2 n member (by rw [held]; exact here)).ne owner
    · exact (booked.unused _ live is).1 n member (by rw [held]; exact here)
  · exact fresh p mem (issued.held n member p (by rw [held]; exact here))
  · exact fresh p mem (eq ▸ (arrives own).elim (issued.flying _ live) (booked.issued _ live))

/-- **Where the packets go.** The course of each new packet has this host on it. -/
theorem Joins.travels {course : Course} (joins : Joins image n a mark from' to' q busy marks j rows)
    (around : j.Around n a mark q marks busy rows s old new r) (owner : n.id = a.target.val)
    (unused : ∀ p ∈ j.fresh ++ j.later, Unused image s p)
    (starts : ∀ p ∈ j.fresh ++ j.later, n.id ∈ course p)
    (timer : Books image (wire a mark) → Unused image s a.payload.val)
    (home : j.stays = true → Books image (wire a mark) → n.id ∈ course a.payload.val)
    (onward : Onward image course a rows) :
    Travels image course s n (wire a mark) r := by
  obtain ⟨before, after, sent⟩ := around
  refine ⟨fun p mem => ?_, fun p mem => ?_, fun c mem came => ?_, fun c mem d mem' came came' same => ?_⟩
  · rw [after] at mem
    rw [before]
    rcases joins.mem.mp mem with waits | own | fresh
    · exact .inl waits
    · obtain ⟨rfl, came | is⟩ := joins.arrived own
      · exact .inr (.inl ⟨came, rfl⟩)
      · exact .inr (.inr ⟨timer is, home (Join.of_own own).1 is⟩)
    · have mem := List.mem_append_left j.later fresh
      exact .inr (.inr ⟨unused p mem, starts p mem⟩)
  · rw [after] at mem
    rw [before]; exact .inl (List.mem_append_right _ mem)
  · rw [sent] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    rw [after]
    rcases joins.arrives inside came with ⟨aim, _, later⟩ | leaves
    · have gone := joins.away later
      have mem := List.mem_append_right j.fresh later
      have aim : row.wire.target = n.id := by
        change row.event.target.val = _; rw [aim, owner]
      exact ⟨fun held => gone (List.mem_append_left _ held),
        .inr ⟨unused _ mem, aim ▸ starts _ mem, fun held => absurd held gone⟩⟩
    · have gone : row.event.payload.val ∉ j.queue ++ busy.toList := by
        rw [leaves.carries]
        have absent := joins.absent (.inr (.inr leaves.books))
        intro held
        rcases List.mem_append.mp held with held | held
        · rcases joins.mem.mp held with left | left | left
          · exact absent (List.mem_append_left _ left)
          · have on := (Join.of_own left).1; rw [leaves.gone] at on; cases on
          · exact (joins.unused _ (List.mem_append_left _ left)).2 (.inr (.inr leaves.books)) rfl
        · exact absent (List.mem_append_right _ held)
      have aim := (onward row inside leaves.kind).1
      rw [← leaves.carries] at aim
      exact ⟨fun held => gone (List.mem_append_left _ held),
        .inr ⟨show Unused image s row.event.payload.val from leaves.carries ▸ timer leaves.books, aim, fun held => absurd held gone⟩⟩
  · rw [sent] at mem mem'
    obtain ⟨one, here, rfl⟩ := List.mem_map.mp mem
    obtain ⟨two, there, rfl⟩ := List.mem_map.mp mem'
    rw [joins.single onward here there came came' same]

/-- **The arm keeps `Sound`.** -/
theorem Joins.keeps {course : Course} (joins : Joins image n a mark from' to' q busy marks j rows)
    (around : j.Around n a mark q marks busy rows s old new r)
    (on : OnCourse image course s) (distinct : ∀ p, (course p).Nodup) (member : n ∈ image.nodes)
    (once : (q ++ busy.toList).Nodup) (unused : ∀ p ∈ j.fresh ++ j.later, Unused image s p)
    (timer : Books image (wire a mark) → Unused image s a.payload.val)
    (phases : ∀ row ∈ rows, row.event.key.phase.val = eventPhase (kind row.event.kind))
    (travels : Travels image course s n (wire a mark) r) : Keeps image s n (wire a mark) r := by
  have sends := travels.sends on distinct member
  have single := travels.once
  obtain ⟨before, after, sent⟩ := around
  have plain : ∀ c ∈ r.children, c.kind ≠ .txComplete := by
    intro c mem
    rw [sent] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    exact joins.incomplete row inside
  refine ⟨?_, fun p mem _ => ?_, fun p mem => ?_, fun c mem => ?_, fun c mem done => absurd done (plain c mem),
    sends, fun c mem d mem' peers _ same => ?_⟩
  · rw [after]; exact joins.unique once
  · rw [before] at mem; rw [after]; exact mem
  · rw [after] at mem
    rw [before]
    rcases List.mem_append.mp mem with held | held
    · rcases joins.mem.mp held with waits | own | fresh
      · exact .inl (List.mem_append_left _ waits)
      · obtain ⟨rfl, came | is⟩ := joins.arrived own
        · exact .inr (.inl ⟨came, rfl⟩)
        · exact .inr (.inr fun b pending came _ => (timer is).2 b pending came)
      · exact .inr (.inr fun b pending came _ =>
          (unused p (List.mem_append_left _ fresh)).2 b pending came)
    · exact .inl (List.mem_append_right _ held)
  · rw [sent] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    exact phases row inside
  · rcases peers with ⟨done, _⟩ | ⟨came, came'⟩
    · exact absurd done (plain c mem)
    · exact single c mem d mem' came came' same

/-- **The ids that the arm issues.** -/
theorem Joins.issues {next : Counter (family R)} (issued : Issued image next s) (booked : Booked image next s)
    (member : n ∈ image.nodes) (live : wire a mark ∈ s.pending)
    (joins : Joins image n a mark from' to' q busy marks j rows)
    (around : j.Around n a mark q marks busy rows s old new r)
    (start : from' = next (s.localState n)) (stop : to' = next r.nextState) :
    Issues image next s n r := by
  obtain ⟨before, after, sent⟩ := around
  have made : ∀ p ∈ j.fresh ++ j.later, p % image.nodes.length = n.id ∧
      p / image.nodes.length < next r.nextState := fun p mem => by
    obtain ⟨home, _, high⟩ := joins.counted p mem; exact ⟨home, stop ▸ high⟩
  have held : ∀ p ∈ q ++ busy.toList, Below image next s p := fun p mem =>
    issued.held n member p (by rw [before]; exact mem)
  refine ⟨start ▸ stop ▸ joins.grows, fun p used => ?_⟩
  rcases used with mem | ⟨c, mem, came, rfl⟩
  · rw [after] at mem
    rcases List.mem_append.mp mem with waits | serves
    · rcases joins.mem.mp waits with old' | own | fresh
      · exact .inl (held p (List.mem_append_left _ old'))
      · obtain ⟨rfl, came | is⟩ := joins.arrived own
        · exact .inl (issued.flying _ live came)
        · exact .inl (booked.issued _ live is)
      · exact .inr (made p (List.mem_append_left _ fresh))
    · exact .inl (held p (List.mem_append_right _ serves))
  · rw [sent] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    rcases joins.arrives inside came with ⟨_, _, later⟩ | leaves
    · exact .inr (made _ (List.mem_append_right _ later))
    · exact .inl (show Below image next s row.event.payload.val from leaves.carries ▸ booked.issued _ live leaves.books)

/-- **What `InRun.next` asks for.** -/
theorem Joins.moves {course : Course} {next : Counter (family R)} (issued : Issued image next s)
    (booked : Booked image next s)
    (on : OnCourse image course s) (distinct : ∀ p, (course p).Nodup)
    (canonical : CanonicalPending s.pending) (ids : UniqueNodeIds image)
    (member : n ∈ image.nodes) (live : wire a mark ∈ s.pending) (owner : n.id = a.target.val)
    (joins : Joins image n a mark from' to' q busy marks j rows)
    (around : j.Around n a mark q marks busy rows s old new r)
    (once : (q ++ busy.toList).Nodup)
    (start : from' = next (s.localState n)) (stop : to' = next r.nextState)
    (starts : ∀ p ∈ j.fresh ++ j.later, n.id ∈ course p)
    (home : j.stays = true → Books image (wire a mark) → n.id ∈ course a.payload.val)
    (onward : Onward image course a rows)
    (heads : ∀ row ∈ rows, row.event.kind = .PacketArrival →
      (image.packetIdentity row.event.payload.val).kind = .data ∧ (course row.event.payload.val).head? = some n.id)
    (phases : ∀ row ∈ rows, row.event.key.phase.val = eventPhase (kind row.event.kind)) :
    Moves image next course s n (wire a mark) r := by
  have unissued := joins.unissued issued member start
  have timer := booked.unused _ live
  have travels := joins.travels around owner (fun p mem => (unissued p mem).2) starts timer home onward
  have keeps := joins.keeps around on distinct member once (fun p mem => (unissued p mem).2) timer phases travels
  have issues := joins.issues issued booked member live around start stop
  have begins : ∀ c ∈ r.children, Begins image course c := by
    intro c mem
    rw [around.sent] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    refine ⟨fun came => ?_, fun came => ?_⟩
    rotate_left
    · change kind row.event.kind = _ at came
      rcases joins.children row inside with ⟨_, _, k | ⟨_, how⟩ | k | ⟨k, _⟩⟩ | leaves
      · rw [k] at came; cases came
      · exact how.imp_right (·.1)
      · rw [k] at came; cases came
      · rw [k] at came; cases came
      · rw [leaves.kind] at came; cases came
    have begin' : row.event.kind = .PacketArrival := by
      change kind row.event.kind = _ at came
      cases k : row.event.kind <;> simp [k, kind] at came ⊢
    obtain ⟨data, head⟩ := heads row inside begin'
    refine ⟨data, head.trans (congrArg some ?_)⟩
    change n.id = row.event.target.val
    rcases joins.children row inside with here | leaves
    · rw [here.1, owner]
    · rw [leaves.kind] at begin'; cases begin'
  obtain ⟨before, after, sent⟩ := around
  have later : ∀ c ∈ r.children, Arrives c → c.payload ∈ j.later ∨ Books image (wire a mark) ∧ c.payload = a.payload.val := by
    intro c mem came
    rw [sent] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    exact (joins.arrives inside came).imp (·.2.2) fun leaves => ⟨leaves.books, leaves.carries⟩
  refine ⟨travels, fun p mem unused => ?_, fun c mem came _ =>
      (later c mem came).imp (fun new => (unissued _ (List.mem_append_right _ new)).1) id, fun c mem is => ?_,
    keeps.starts, begins, issues.grows, keeps.copies, on, issued,
    on.step distinct canonical ids member live owner travels, issued.step canonical ids member issues⟩
  · rw [after] at mem
    rcases joins.mem.mp mem with waits | own | fresh
    · exact absurd (by rw [before]; exact List.mem_append_left _ waits) (unused.1 n member)
    · obtain ⟨rfl, came | is⟩ := joins.arrived own
      · exact absurd rfl (unused.2 _ live came)
      · exact .inr ⟨is, rfl⟩
    · exact .inl (unissued p (List.mem_append_left _ fresh)).1
  · rw [sent] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    have tick : row.event.kind = .PacingTimer := by
      have k := is.1
      change kind row.event.kind = _ at k
      cases k' : row.event.kind <;> simp [k', kind] at k ⊢
    rcases joins.children row inside with ⟨_, _, k | ⟨_, how⟩ | k | ⟨k, _⟩⟩ | leaves
    · rw [tick] at k; cases k
    · rcases (how.resolve_left fun token => not_deferred token is.2).2 with new | ⟨off, books, same⟩
      · have fresh := (unissued _ (List.mem_append_right j.fresh new)).1
        have here : j.brings row = some row.event.payload.val := by simp [Join.brings, tick, new]
        refine ⟨.inl ⟨fresh, ?_⟩, by rw [after]; exact joins.away new, fun b there came same => ?_,
          fun b there books same => ?_⟩
        · obtain ⟨home', _, high⟩ := joins.counted _ (List.mem_append_right j.fresh new)
          intro m declared at'
          have eq : m = n := List.inj_on_of_nodup_map ids declared member (at'.trans home')
          subst eq
          have : (materializeScalarResult image m (wire a mark) r s).localState m = r.nextState := by
            simp [materializeScalarResult]
          rw [this]; exact Nat.lt_of_lt_of_eq high stop
        · rw [sent] at there
          obtain ⟨two, inside', rfl⟩ := List.mem_map.mp there
          rcases joins.arrives inside' came with ⟨_, arrival, _⟩ | leaves
          · have eq := joins.once inside' inside
              (by simp only [Join.brings, arrival]; exact congrArg some same) here
            rw [← eq, arrival] at tick; cases tick
          · exact joins.other leaves.books new (same.symm.trans leaves.carries)
        · rw [sent] at there
          obtain ⟨two, inside', rfl⟩ := List.mem_map.mp there
          have tick' : two.event.kind = .PacingTimer := by
            have k := books.1
            change kind two.event.kind = _ at k
            cases k' : two.event.kind <;> simp [k', kind] at k ⊢
          replace same : two.event.payload.val = row.event.payload.val := same
          rw [joins.once inside' inside (by simp [Join.brings, tick', same, new]) here]
      · have unused := timer books
        have below := booked.issued _ live books
        have old : ∀ p ∈ j.fresh ++ j.later, p ≠ a.payload.val := fun p mem eq =>
          (unissued p mem).1 (eq ▸ below)
        replace same : row.wire.payload = a.payload.val := same
        rw [same]
        refine ⟨.inr ⟨books, rfl⟩, fun held => ?_, fun b there came eq => ?_, fun b there books' eq => ?_⟩
        · rw [after] at held
          rcases List.mem_append.mp held with waits | serves
          · rcases joins.mem.mp waits with waits | own | new
            · exact unused.1 n member (by rw [before]; exact List.mem_append_left _ waits)
            · rw [(Join.of_own own).1] at off; cases off
            · exact old _ (List.mem_append_left _ new) rfl
          · exact unused.1 n member (by rw [before]; exact List.mem_append_right _ serves)
        · rw [sent] at there
          obtain ⟨two, inside', rfl⟩ := List.mem_map.mp there
          rcases joins.arrives inside' came with ⟨_, _, new⟩ | leaves
          · exact joins.other books new eq
          · have := (onward two inside' leaves.kind).2 row inside (.inr is) same
            rw [this, leaves.kind] at tick; cases tick
        · rw [sent] at there
          obtain ⟨two, inside', rfl⟩ := List.mem_map.mp there
          rw [joins.again two inside' row inside books' is eq same]
    · rw [tick] at k; cases k
    · rw [tick] at k; cases k
    · have k := leaves.kind; rw [tick] at k; cases k

end Machine

end DispatchProof.Model
