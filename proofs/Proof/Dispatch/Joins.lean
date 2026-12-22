import Proof.Dispatch.Serve
import Proof.Dispatch.Once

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
  /-- The packet of the event waits here (a packet's arrival at its source). -/
  stays : Bool
  /-- The new packets that wait here, in the order in which they are made. -/
  fresh : List Nat
  /-- The new packets that an event of this call brings here later. -/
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

/-- A child that stays at this LP: a wake, a timer, or a later packet of `j`. -/
def Join.Own (j : Join) (a : Raw) (r : Recorded) : Prop :=
  r.event.target = a.target ∧ r.marked = false ∧
    (r.event.kind = .TxReady ∨ r.event.kind = .PacingTimer ∨ r.event.kind = .RetransmissionTimeout ∨
      r.event.kind = .PacketArrival ∧ r.event.payload.val ∈ j.later)

/-- **Packets join the queue of host `n`.** `from'` and `to'` are the LP's
    counter of packet ids before and after the call. -/
structure Joins (image : SimulationImage (family R)) (n : NodeDescriptor) (a : Raw) (mark : Bool)
    (from' to' : Nat) (q : List Nat) (busy : Option Nat) (marks : List Nat) (j : Join)
    (rows : List Recorded) : Prop where
  /-- Only an arrival at the source leaves its packet here. -/
  stays : j.stays = true → a.kind = .PacketArrival
  /-- A packet that comes to wait, or that carries a mark, was not here. -/
  absent : j.stays = true ∨ mark = true → a.payload.val ∉ q ++ busy.toList
  /-- The packets that waited still wait, and `j`'s packets join at any place. -/
  order : j.queue.Perm (q ++ j.own a ++ j.fresh)
  /-- Every new packet has its own id, and the LP's counter makes it. -/
  grows : from' ≤ to'
  distinct : (j.fresh ++ j.later).Nodup
  counted : ∀ p ∈ j.fresh ++ j.later, p % image.nodes.length = n.id ∧
    from' ≤ p / image.nodes.length ∧ p / image.nodes.length < to'
  /-- No packet of the LP or of the event has a new packet's id. -/
  unused : ∀ p ∈ j.fresh ++ j.later, p ∉ q ++ busy.toList ∧ p ≠ a.payload.val
  /-- An echo is new feedback of the flow whose marked data packet arrives. -/
  echo : ∀ p ∈ j.echo, p ∈ j.fresh ∧ a.kind = .RemoteArrival ∧
    (image.packetIdentity a.payload.val).kind = .data ∧ (image.packetIdentity p).kind = .feedback ∧
    (image.packetIdentity p).flow = (image.packetIdentity a.payload.val).flow
  /-- Each later packet comes with one event. -/
  brought : rows.filterMap (fun r => match r.event.kind with
    | .PacketArrival => some r.event.payload.val
    | _ => none) = j.later
  children : ∀ r ∈ rows, j.Own a r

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
  have new : ∀ p ∈ j.fresh, p ∉ q ++ busy.toList ∧ p ≠ a.payload.val := fun p mem =>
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
      · exact (new p right).2 (Join.of_own left).2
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

private theorem queue_owner {p r : Nat} :
    ownedQueueReference image n.id p = ownedQueueReference image n.id r → p = r := fun eq => by
  cases congrArg OwnedPacketReference.owner eq; rfl

private theorem wire_owner {p r : Nat} :
    ownedInServiceReference image n.id p = ownedInServiceReference image n.id r → p = r := fun eq => by
  cases congrArg OwnedPacketReference.owner eq; rfl

/-- No child names a packet on the wire. -/
theorem Joins.plain (joins : Joins image n a mark from' to' q busy marks j rows) :
    ∀ r ∈ rows, r.event.kind ≠ .RemoteArrival ∧ r.event.kind ≠ .TxComplete := by
  intro r mem
  obtain ⟨_, _, kind | kind | kind | ⟨kind, _⟩⟩ := joins.children r mem <;> simp [kind]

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
  · have carries : ∀ p ∈ j.marks a mark busy marks, (image.packetIdentity p).kind.carriesMark := by
      intro p mem
      rcases Join.mem_marks.mp mem with ⟨_, bit⟩ | ⟨_, old'⟩
      · rcases Join.bit_iff.mp bit with old' | ⟨on, own | echo⟩
        · exact (valid.2 p old').2
        · obtain ⟨_, rfl⟩ := Join.of_own own; exact (event on).1
        · rw [(joins.echo p echo).2.2.2.1]; trivial
      · exact (valid.2 p old').2
    refine ⟨event, fun done => absurd done ?_, valid, ?_, ?_, ?_, ?_, observed⟩
    · change kind a.kind ≠ _
      cases k : a.kind <;> simp_all [kind]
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
          · exact absurd (List.mem_append_left _ waits) (joins.absent (.inr on))
          · exact .inr ⟨on, .inl own⟩
          · exact absurd rfl (joins.unused _ (List.mem_append_left _ new)).2
      · rcases bit with old' | ⟨rfl, on⟩
        · exact .inr ⟨held, old'⟩
        · exact absurd (List.mem_append_right _ held) (joins.absent (.inr on))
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
      obtain ⟨_, unmarked, _⟩ := joins.children row inside
      obtain ⟨remote, done⟩ := joins.plain row inside
      have : (kind row.event.kind == .remoteArrival || kind row.event.kind == .txComplete) = false := by
        cases k : row.event.kind <;> simp_all [kind]
      change row.marked = ((kind row.event.kind == .remoteArrival || kind row.event.kind == .txComplete) && _)
      rw [this, unmarked, Bool.false_and]
  · intro c mem away
    dsimp only at mem
    rw [sent] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    refine absurd ?_ away
    change row.event.target.val = n.id
    rw [(joins.children row inside).1, owner]

end Effects

end DispatchProof.Model
