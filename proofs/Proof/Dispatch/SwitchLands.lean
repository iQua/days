import Proof.Dispatch.Joins
import Proof.Dispatch.Lawful
import Proof.Dispatch.ArrivalCopy

/-! # A packet from a link reaches a switch

`Lands` is the common body of every remote arrival at a switch: a data or a feedback
packet that joins the queue or ends there, and a pause frame or a credit return, which
always ends. What a protocol adds is a `Landing`: a function of the state, the event and
the first free sequence number. The protocol half of the arm, and what the arm owes
the machine, are proved here once. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {R : NodeKind → Type}

/-- **What one arrival does at a switch.** -/
structure Landing (T : Type) where
  rest : T
  /-- A `TxReady` of this LP is pending after the call. -/
  wake : Bool
  /-- The place in the queue where the packet joins. Without a place it ends here. -/
  place : Option Nat
  /-- The packet as the policies of the queue see it. -/
  seen : Seen
  /-- The switch sets the CE bit. -/
  mark : Bool
  /-- The events to send, in order. -/
  rows : List Recorded
  /-- A newly shortened packet charges the admitted header length. -/
  shortened : Option U64 := none
  /-- The indexed queue receiving the packet. The insertion position is in the node's queue. -/
  port : Nat := 0

/-- The landing of the event `a` at an LP in the state `input`, from the sequence number `seq` on. -/
abbrev Landings (R : NodeKind → Type) :=
  ∀ k, RoleState (family R) k → (a : Raw) → (seq : U64) → Option (Landing (R k))

section Defs

variable {T : Type}

/-- The queue after the call. -/
def Landing.queue (l : Landing T) (a : Raw) (q : List Nat) : List Nat :=
  match l.place with
  | some i => q.insertIdx i a.payload.val
  | none => q

/-- The queue as its policies see it after the call. -/
def Landing.waiting (l : Landing T) (w : List Seen) : List Seen :=
  match l.place with
  | some i => w.insertIdx i l.seen
  | none => w

/-- The CE bit of a packet that waits after the call. -/
def Landing.bit (l : Landing T) (a : Raw) (mark : Bool) (marks : List Nat) (p : Nat) : Bool :=
  marks.contains p || (p == a.payload.val && (mark || l.mark))

/-- The CE marks after the call, in the order of the wire. -/
def Landing.marks (l : Landing T) (a : Raw) (mark : Bool) (q : List Nat) (busy : List Nat) (marks : List Nat) :
    List Nat :=
  (l.queue a q).filter (l.bit a mark marks) ++ busy.filter marks.contains

theorem Landing.marks_one (l : Landing T) (a : Raw) (mark : Bool) (q : List Nat) (busy : Option Nat) (marks : List Nat) :
    l.marks a mark q busy.toList marks =
      (l.queue a q).filter (l.bit a mark marks) ++ busy.toList.filter marks.contains := rfl

/-- The selected queue alone changes. A position in the global queue is
    relative to the waiting packets strictly before this port. -/
def Landing.install (l : Landing T) (a : Raw) (ports : List PortRow) : List PortRow :=
  ports.modify l.port fun p =>
    { p with wake := l.wake, queue := match l.place with
      | none => p.queue
      | some i => p.queue.insertIdx (i - (PortRow.waiting (ports.take l.port)).length) a.payload.val }

def Landing.firstWake (l : Landing T) (p : Private T) : Bool :=
  if p.layout.isNone || l.port == 0 then l.wake else p.wake

theorem Landing.firstWake_one (l : Landing T) {p : Private T} (one : p.layout = none) :
    l.firstWake p = l.wake := by simp [firstWake, one]

theorem Landing.bit_iff {l : Landing T} {a : Raw} {mark : Bool} {marks : List Nat} {u : Nat} :
    l.bit a mark marks u = true ↔ u ∈ marks ∨ u = a.payload.val ∧ (mark = true ∨ l.mark = true) := by
  simp [Landing.bit]

/-- The packet joins the queue. -/
def Landing.own (l : Landing T) (a : Raw) : List Nat := if l.place.isSome then [a.payload.val] else []

end Defs

/-- What is recorded of the arriving packet: it joins the queue or it is dropped. -/
def Landing.ends {T : Type} (l : Landing T) : scalar.ArrivalDisposition := if l.place.isSome then .Admitted else .Dropped

/-- The result of the call. A pause frame and a credit return leave no record. -/
def landed (image : SimulationImage (family R)) {n : NodeDescriptor} (a : Raw) (mark : Bool) (seq : Nat)
    (p : Private (R n.kind)) (q : List Nat) (busy : List Nat) (marks : List Nat) (l : Landing (R n.kind)) :
    TransitionResult (family R) n.kind where
  nextState := ⟨{ p with
      rest := l.rest, wake := l.firstWake p, waiting := l.waiting p.waiting, cursor := seq + l.rows.length
      layout := p.layout.map (l.install a) },
    l.queue a q, busy, l.marks a mark q busy marks⟩
  children := l.rows.map Recorded.wire
  packetReferenceIncrements := (l.own a).map (ownedQueueReference image n.id)
  packetReferenceConsumptions := eventPacketReferences image (wire a mark)
  summaryDelta := if isPfcPayload image a.payload.val then RunSummary.zero else
    (Trace.received l.ends ((l.shortened.map (·.val)).getD
      (image.wirePacket (wire a mark)).sizeBytes)).add RunSummary.zero
  observedPackets := if isPfcPayload image a.payload.val then [] else [arrivalRecord image a (mark || l.mark)]
  arrivals := if isPfcPayload image a.payload.val then [] else
    [⟨(wire a mark).key, a.payload.val, a.key.time_ns.val,
      if l.shortened.isSome then .trimmed else Trace.disposition l.ends⟩]
  departures := []
  decisions := []

theorem landed_one (image : SimulationImage (family R)) {n : NodeDescriptor} (a : Raw) (mark : Bool) (seq : Nat)
    (p : Private (R n.kind)) (q : List Nat) (busy : Option Nat) (marks : List Nat) (l : Landing (R n.kind))
    (one : p.layout = none) :
    landed image (n := n) a mark seq p q busy.toList marks l =
    { nextState := ⟨{ p with rest := l.rest, wake := l.wake, waiting := l.waiting p.waiting, cursor := seq + l.rows.length },
        l.queue a q, busy.toList, l.marks a mark q busy.toList marks⟩
      children := l.rows.map Recorded.wire
      packetReferenceIncrements := (l.own a).map (ownedQueueReference image n.id)
      packetReferenceConsumptions := eventPacketReferences image (wire a mark)
      summaryDelta := if isPfcPayload image a.payload.val then RunSummary.zero else
        (Trace.received l.ends ((l.shortened.map (·.val)).getD
          (image.wirePacket (wire a mark)).sizeBytes)).add RunSummary.zero
      observedPackets := if isPfcPayload image a.payload.val then [] else [arrivalRecord image a (mark || l.mark)]
      arrivals := if isPfcPayload image a.payload.val then [] else
        [⟨(wire a mark).key, a.payload.val, a.key.time_ns.val,
          if l.shortened.isSome then .trimmed else Trace.disposition l.ends⟩]
      departures := []
      decisions := [] } := by
  simp only [landed, l.firstWake_one one, one, Option.map_none]

/-- A ready event of this LP. -/
structure Woken (a : Raw) (c : Recorded) : Prop where
  kind : c.event.kind = .TxReady
  target : c.event.target = a.target
  plain : c.marked = false
  now : c.event.key.time_ns = a.key.time_ns

/-- **The body of a remote arrival at a switch.** `landing` is the protocol. -/
structure Lands.Call (image : SimulationImage (family R)) (landing : Landings R) (h : model.TransitionHandler)
    (n : NodeDescriptor) (a : Raw) (mark : Bool) (input : RoleState (family R) n.kind) (seq : U64)
    (rows : List Recorded) (req : Option scalar.SupersededTimer) (r : TransitionResult (family R) n.kind)
    (p : Private (R n.kind)) (q : List Nat) (busy : List Nat) (marks : List Nat) (l : Landing (R n.kind)) :
    Prop where
  member : n ∈ image.nodes
  owner : n.id = a.target.val
  switch : n.kind = .switch
  branch : handler h = (n.kind, kind a.kind)
  remote : a.kind = .RemoteArrival
  timer : req = none
  event : EventMarkValid image (wire a mark)
  read : input = ⟨p, q, busy, marks⟩
  once : (q ++ busy).Nodup
  valid : LocalMarksValid image input
  /-- The arriving packet was not here. -/
  absent : a.payload.val ∉ q ++ busy
  does : landing n.kind input a seq = some l
  within : ∀ i, l.place = some i → i ≤ q.length
  /-- Only a data packet that joins the queue gets a new mark. -/
  marking : l.mark = true → l.place.isSome ∧ (image.packetIdentity a.payload.val).kind = .data
  copy : ArrivalCopy image n (wire a mark) input r l.shortened.isSome
  gate : l.mark = true → l.shortened = none ∧ (image.wirePacket (wire a mark)).kind = .data ∧
    image.markAtDeparture n.id = false
  wakes : ∀ c ∈ l.rows, Woken a c →
    c.wire.key.originNode = n.id ∧ WakeOrder image r.nextState.serviceQueue c.wire
  /-- The call wakes this LP, and it may send one control frame. -/
  sends : ∀ c ∈ l.rows, Woken a c ∨ SentFirst image n a marks c
  single : ∀ c ∈ l.rows, ∀ d ∈ l.rows, Arrives c.wire → Arrives d.wire → c.wire.payload = d.wire.payload → c = d
  sent : ∃ last out, Batch a seq noChildren rows last out
  records : rows = l.rows
  result : r = landed image a mark seq.val p q busy marks l

def Lands (image : SimulationImage (family R)) (landing : Landings R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    ∃ p q busy marks l, Lands.Call image landing h n a mark input seq rows req r p q busy marks l

variable {image : SimulationImage (family R)} {landing : Landings R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
  {input : RoleState (family R) n.kind} {p : Private (R n.kind)} {q : List Nat} {busy : List Nat}
  {marks : List Nat} {l : Landing (R n.kind)}

/-- A single-port service list has the former optional representation. -/
theorem Lands.one (single : input.committedService.length ≤ 1) :
    Lands image landing h n a mark input seq rows req r ↔
      ∃ p q, ∃ b : Option Nat, ∃ marks l, Lands.Call image landing h n a mark input seq rows req r p q b.toList marks l := by
  constructor
  · rintro ⟨p, q, busy, marks, l, call⟩
    rw [call.read] at single
    change busy.length ≤ 1 at single
    cases busy with
    | nil => exact ⟨p, q, none, marks, l, call⟩
    | cons u rest =>
      have : rest = [] := by simpa using single
      subst rest
      exact ⟨p, q, some u, marks, l, call⟩
  · rintro ⟨p, q, b, marks, l, call⟩
    exact ⟨p, q, b.toList, marks, l, call⟩

namespace Lands.Call

theorem order (call : Call image landing h n a mark input seq rows req r p q busy marks l) :
    (l.queue a q).Perm (l.own a ++ q) := by
  unfold Landing.queue Landing.own
  cases where' : l.place with
  | none => exact .refl _
  | some i => exact List.perm_insertIdx _ _ (call.within i where')

theorem mem (call : Call image landing h n a mark input seq rows req r p q busy marks l) {u : Nat} :
    u ∈ l.queue a q ↔ (l.place.isSome = true ∧ u = a.payload.val) ∨ u ∈ q := by
  rw [call.order.mem_iff, List.mem_append]
  unfold Landing.own
  split <;> rename_i h <;> simp [h]

/-- No packet is at the LP twice after the call. -/
theorem unique (call : Call image landing h n a mark input seq rows req r p q busy marks l) :
    (l.queue a q ++ busy).Nodup := by
  rw [(call.order.append_right _).nodup_iff, List.append_assoc]
  unfold Landing.own
  split
  · exact List.nodup_cons.mpr ⟨call.absent, call.once⟩
  · exact call.once

theorem mem_marks {u : Nat} : u ∈ l.marks a mark q busy marks ↔
    (u ∈ l.queue a q ∧ l.bit a mark marks u = true) ∨ (u ∈ busy ∧ u ∈ marks) := by
  simp [Landing.marks]

/-- A child is a wake of this LP, or it goes over a link. -/
theorem children (call : Call image landing h n a mark input seq rows req r p q busy marks l) {c : Event}
    (mem : c ∈ r.children) : ∃ x ∈ l.rows, c = x.wire ∧ (Woken a x ∨ SentFirst image n a marks x) := by
  rw [call.result] at mem
  obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
  exact ⟨x, inside, rfl, call.sends x inside⟩

theorem _root_.DispatchProof.Model.Woken.wire {c : Recorded} (w : Woken a c) :
    c.wire.kind = .txReady ∧ c.wire.target = a.target.val ∧ c.wire.ecnMarked = false :=
  ⟨by change EventProof.kind c.event.kind = _; rw [w.kind]; rfl, by change c.event.target.val = _; rw [w.target], w.plain⟩

theorem trim (call : Call image landing h n a mark input seq rows req r p q busy marks l) :
    TrimArrivalValid image n (wire a mark) input r := by
  have row : ∀ entry ∈ r.arrivals, entry =
      ⟨(wire a mark).key, a.payload.val, a.key.time_ns.val,
        if l.shortened.isSome then .trimmed else Trace.disposition l.ends⟩ := by
    rw [call.result]; simp only [landed]; split <;> simp
  have ordinary : Trace.disposition l.ends = .admitted ∨ Trace.disposition l.ends = .dropped := by
    unfold Landing.ends
    split <;> simp [Trace.disposition]
  refine ⟨fun entry mem is => ?_, fun _ header => ?_, fun here entry mem => ?_⟩
  · obtain rfl := row entry mem
    refine ⟨rfl, rfl, rfl, .inl (call.copy.here.mp ?_)⟩
    by_contra h
    rcases ordinary with k | k <;> simp [k, h] at is
  · refine ⟨fun _ => ⟨call.switch, call.copy.atPort.mpr (.inl header)⟩, fun entry mem => ?_⟩
    have no : l.shortened.isSome ≠ true := by
      intro shortened
      have data := (call.copy.here.mp shortened).2.2.2.2.2.2.1
      rw [header] at data; cases data
    obtain rfl := row entry mem
    simpa only [call.switch, reduceCtorEq, ite_false, no] using ordinary
  · obtain rfl := row entry mem
    simp [call.copy.here.mpr here]

theorem effects (call : Call image landing h n a mark input seq rows req r p q busy marks l)
    (machine : MachineState (family R)) : Effects image machine ⟨n, wire a mark, input, r⟩ := by
  have unique := call.unique
  have kinds := @children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call
  have mem := @Call.mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call
  have order := call.order.map (ownedQueueReference image n.id)
  have old := call.read
  have result := call.result
  subst old result
  have after : ownedRoleStateReferences image n (landed image a mark seq.val p q busy marks l).nextState =
      (l.queue a q).map (ownedQueueReference image n.id) ++
        busy.map (ownedInServiceReference image n.id) := rfl
  have before : ownedRoleStateReferences image n (⟨p, q, busy, marks⟩ : RoleState (family R) n.kind) =
      q.map (ownedQueueReference image n.id) ++ busy.map (ownedInServiceReference image n.id) := rfl
  have kindA : (wire a mark).kind = .remoteArrival := by change kind a.kind = _; rw [call.remote]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    refine .of_eq ?_
    have none : stateReferenceConsumptions image n (⟨p, q, busy, marks⟩ : RoleState (family R) n.kind)
        (landed image a mark seq.val p q busy marks l).nextState = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x mem
      have count := List.count_pos_iff.mpr mem
      rw [stateReferenceConsumptions, after, before, count_listBagDifference, List.count_append,
        List.count_append, order.count_eq] at count
      simp only [List.map_append, List.count_append] at count
      omega
    rw [none, List.append_nil]; rfl
  · unfold ReferenceIncrementsValid
    dsimp only
    change List.Perm ((l.own a).map (ownedQueueReference image n.id)) _
    rw [List.perm_iff_count]
    intro x
    rw [stateReferenceIncrements, after, before, count_listBagDifference, List.count_append,
      List.count_append, order.count_eq]
    simp only [List.map_append, List.count_append]
    omega
  · dsimp only
    rw [after]
    obtain ⟨waits, serves, _⟩ := List.nodup_append.mp unique
    refine List.nodup_append.mpr ⟨waits.map fun u v eq => ?_, serves.map fun u v eq => ?_, ?_⟩
    · cases congrArg OwnedPacketReference.owner eq; rfl
    · cases congrArg OwnedPacketReference.owner eq; rfl
    · intro x left y right eq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp left
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp right
      cases congrArg OwnedPacketReference.owner eq
  · have host : ¬n.kind = .host := by rw [call.switch]; simp
    simp [TimerUpdateValid, FeedbackTimerEffect, landed, cancelledTimer, host]
  · refine ⟨?_, call.trim, ?_, ?_, fun _ => call.copy.parent, ?_⟩
    · rw [snapshot_quiet (by simp [kindA])]
      refine ⟨call.event, fun done => ?_, call.valid, ?_, ?_, ?_, ?_, ?_⟩
      · rw [kindA] at done; cases done
      · refine ⟨?_, fun u inside => ?_⟩
        · obtain ⟨waits, serves, two⟩ := List.nodup_append.mp unique
          exact List.nodup_append.mpr ⟨waits.filter _, serves.filter _, fun u left v right =>
            two u (List.mem_filter.mp left).1 v (List.mem_filter.mp right).1⟩
        · rcases mem_marks.mp inside with ⟨held, bit⟩ | ⟨held, was⟩
          · refine ⟨List.mem_append_left _ held, ?_⟩
            rcases Landing.bit_iff.mp bit with was | ⟨rfl, brought | new⟩
            · exact (call.valid.2 u was).2
            · exact (call.event brought).1
            · rw [(call.marking new).2]; trivial
          · exact ⟨List.mem_append_right _ held, (call.valid.2 u was).2⟩
      · intro u held bit
        have bit : u ∈ marks ∨ a.payload.val = u ∧ mark = true := by simpa [incomingMark, wire] using bit
        refine mem_marks.mpr ?_
        rcases List.mem_append.mp held with held | held
        · exact .inl ⟨held, Landing.bit_iff.mpr (bit.imp_right fun x => ⟨x.1.symm, .inl x.2⟩)⟩
        · rcases bit with was | ⟨rfl, _⟩
          · exact .inr ⟨held, was⟩
          · exact absurd (List.mem_append_right _ held) call.absent
      · intro u inside
        have incoming : u ∈ marks ∨ a.payload.val = u ∧ mark = true →
            incomingMark (wire a mark) (⟨p, q, busy, marks⟩ : RoleState (family R) n.kind) u = true :=
          fun h => by simpa [incomingMark, wire] using h
        rcases mem_marks.mp inside with ⟨held, bit⟩ | ⟨_, was⟩
        · rcases Landing.bit_iff.mp bit with was | ⟨rfl, brought | new⟩
          · exact .inl (incoming (.inl was))
          · exact .inl (incoming (.inr ⟨rfl, brought⟩))
          · exact .inr (.inl ⟨call.switch, kindA, rfl, (call.marking new).2, held, fun row inside => by
              simp only [landed] at inside
              split at inside
              · cases inside
              · obtain rfl := List.mem_singleton.mp inside
                simp [Landing.ends, (call.marking new).1, (call.gate new).1, Trace.disposition]⟩)
        · exact .inl (incoming (.inl was))
      · intro c inside
        obtain ⟨x, _, rfl, woken | first⟩ := kinds inside
        · obtain ⟨k, _, plain⟩ := woken.wire
          simp [emittedMark, k, plain]
        · simp [emittedMark, first.plain, first.fresh]
      · intro packet inside
        simp only [landed] at inside
        split at inside
        · cases inside
        obtain rfl := List.mem_singleton.mp inside
        have old : a.payload.val ∉ marks := fun there => call.absent (call.valid.2 _ there).1
        change (mark || l.mark) = observedMark _ _ _ a.payload.val
        rw [Bool.eq_iff_iff]
        simp only [observedMark, incomingMark, wire, landed, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq,
          Bool.and_eq_true]
        constructor
        · rintro (on | new)
          · exact .inl (.inr ⟨trivial, on⟩)
          · exact .inr (mem_marks.mpr (.inl ⟨mem.mpr (.inl ⟨(call.marking new).1, rfl⟩),
              Landing.bit_iff.mpr (.inr ⟨rfl, .inr new⟩)⟩))
        · rintro ((there | ⟨_, on⟩) | there)
          · exact absurd there old
          · exact .inl on
          · rcases mem_marks.mp there with ⟨_, bit⟩ | ⟨_, was⟩
            · rcases Landing.bit_iff.mp bit with was | ⟨_, on⟩
              · exact absurd was old
              · exact on
            · exact absurd was old
    · intro _ guarded u inside
      have off : l.mark ≠ true := by
        intro marked
        have ⟨whole, data, onArrival⟩ := call.gate marked
        rcases guarded with header | ⟨_, late | short⟩
        · have wrong : (image.wirePacket (wire a mark)).kind = .roceTrimmed := header_copy header
          rw [data] at wrong; cases wrong
        · rw [onArrival] at late; cases late
        · have impossible := call.copy.atPort.mp short
          simp [data, whole] at impossible
      rcases mem_marks.mp inside with ⟨_, bit⟩ | ⟨_, was⟩
      · rcases Landing.bit_iff.mp bit with was | ⟨rfl, brought | new⟩
        · simp [incomingMark, was]
        · simp [incomingMark, wire, brought]
        · exact absurd new off
      · simp [incomingMark, wire, was]
    · refine ⟨by simp [kindA], fun u held fresh => ?_, fun _ held fresh => absurd held fresh⟩
      obtain ⟨_, rfl⟩ := (mem.mp held).resolve_right fresh
      exact call.copy.slot held
    · intro c inside _
      obtain ⟨x, sent, rfl, woken | first⟩ := kinds inside
      · obtain ⟨source, order⟩ := call.wakes x sent woken
        exact order.child woken.wire.1 source (woken.wire.2.1.trans call.owner.symm)
      · simp [ChildCopyValid, EventCopyValid, SentCopyValid, first.uncut, first.kind]
  · intro c inside away
    obtain ⟨x, _, rfl, woken | first⟩ := kinds inside
    · exact absurd (woken.wire.2.1.trans call.owner.symm) away
    · exact first.channel

end Lands.Call

theorem Lands.returned (call : Lands image landing h n a mark input seq rows req r) :
    ∃ blank last out, Returned (Lands image landing) n a mark input r ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  obtain ⟨p, q, busy, marks, l, call⟩ := call
  obtain ⟨last, out, batch⟩ := call.sent
  have resolved : model.resolve_transition (rustRole n.kind) a.kind = Result.ok (some h) := by
    refine (handler_iff ..).mpr ?_
    rw [role_round_trip, call.branch]
  refine ⟨noChildren, last, out, call.owner, resolved, keep, rfl, batch, ?_, ?_⟩
  · rw [call.result, call.records]; rfl
  · rw [call.timer, call.result]; trivial

/-- The result is a function of the inputs of the arm. -/
theorem Lands.determinate : Determinate (Lands image landing) := by
  rintro h n a mark input seq rows rows' req req' r r' ⟨p, q, busy, marks, l, one⟩ ⟨p', q', busy', marks', l', two⟩
  have same := one.read.symm.trans two.read
  simp only [RoleState.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  obtain rfl := Option.some.inj (one.does.symm.trans two.does)
  rw [one.result, two.result]

theorem Lands.laws (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Laws image (Lands image landing) := by
  refine ⟨ids, oracle, ?_, ?_⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩ c mem
    obtain ⟨p, q, busy, marks, l, call⟩ := returned.called
    obtain ⟨x, _, rfl, woken | first⟩ := call.children mem
    · obtain ⟨k, aim, _⟩ := woken.wire
      exact ⟨n, call.member, aim.trans call.owner.symm, by rw [k]; cases n.kind <;> trivial⟩
    · obtain ⟨peer, declared, target⟩ := first.peer
      exact ⟨peer, declared, target, by rw [first.kind]; cases peer.kind <;> trivial⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨p, q, busy, marks, l, call⟩ := returned.called
    rw [call.result]
    simp only [landed, List.mem_map]
    refine ⟨?_, fun reference inside => ?_, fun packet inside => ?_⟩
    · rintro _ ⟨p, _, rfl⟩; exact congrArg image.packetIdentity (oracle p).1.symm
    · rw [eq_ownedEventReference_of_mem inside]; exact congrArg image.packetIdentity (oracle _).1.symm
    · split at inside
      · cases inside
      · obtain rfl := List.mem_singleton.mp inside; exact arrivalRecord_observed oracle call.remote mark _

/-- **The protocol half of `Arm`.** -/
theorem Lands.protocol (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Lands image landing) where
  laws := Lands.laws ids oracle
  emit := Lands.returned
  timers {n e input r} tr := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    obtain ⟨p, q, busy, marks, l, call⟩ := ret.called
    have host : ¬n.kind = .host := by rw [call.switch]; simp
    rw [call.result]
    exact .feedback (by simp [FeedbackTimerEffect, landed, host])
  effects tr s _ _ _ _ := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    obtain ⟨p, q, busy, marks, l, call⟩ := ret.called
    exact call.effects s

/-- **What the scheduling results need of an arrival.** It starts no service. -/
theorem Lands.lawful {choice : Choice (family R)} (machine : MachineState (family R)) :
    Lawful image choice (Lands image landing) where
  determinate := Lands.determinate
  keys := by
    rintro h n a mark input seq rows req r ⟨p, q, busy, marks, l, call⟩
    rw [call.result]; simp only [ObservationRecordsUseEventKey, landed]; split <;> simp
  channels := by
    rintro h n a mark input seq rows req r ⟨p, q, busy, marks, l, call⟩
    exact (call.effects machine).channels
  starts := by
    rintro h n a mark input seq rows req r ⟨p, q, busy, marks, l, call⟩
    refine ⟨fun ready => absurd (call.remote.symm.trans ready) (by simp),
      fun done => absurd (call.remote.symm.trans done) (by simp), fun _ _ => by rw [call.result, call.read]; rfl,
      fun _ => carried_none fun c mem is => ?_⟩
    obtain ⟨x, _, rfl, woken | first⟩ := call.children mem
    · exact absurd is (by change kind x.event.kind ≠ _; rw [woken.kind]; simp [kind])
    · exact first.lane

/-! ## What the arm owes the machine -/

section Machine

variable {s : MachineState (family R)} {course : Course} {next : Counter (family R)}

/-- **What the run says of a control frame that the call sends**: its packet is new, and
    its target is on its course. -/
def Novel (image : SimulationImage (family R)) (next : Counter (family R)) (course : Course)
    (s : MachineState (family R)) (n : NodeDescriptor) (r : TransitionResult (family R) n.kind) (l : Landing (R n.kind)) :
    Prop :=
  ∀ c ∈ l.rows, Arrives c.wire → c.wire.payload % image.nodes.length = n.id ∧
    next (s.localState n) ≤ c.wire.payload / image.nodes.length ∧
    c.wire.payload / image.nodes.length < next r.nextState ∧ c.wire.target ∈ course c.wire.payload

namespace Lands.Call

variable (call : Call image landing h n a mark (s.localState n) seq rows req r p q busy marks l)

include call

theorem came : Arrives (wire a mark) := .inl (by change kind a.kind = _; rw [call.remote]; rfl)

theorem held : (s.localState n).wireCopies = q ++ busy := by rw [call.read]; rfl

theorem unissued (member : n ∈ image.nodes) (novel : Novel image next course s n r l) {c : Recorded}
    (inside : c ∈ l.rows) (goes : Arrives c.wire) : ¬Below image next s c.wire.payload := by
  obtain ⟨home, low, _⟩ := novel c inside goes
  exact fun below => Nat.not_lt.mpr low (below n member home.symm)

/-- Every packet of the LP after the call was issued before. -/
theorem below (issued : Issued image next s) (member : n ∈ image.nodes) (live : wire a mark ∈ s.pending)
    {u : Nat} (held' : u ∈ r.nextState.wireCopies) : Below image next s u := by
  rw [call.result] at held'
  rcases List.mem_append.mp (show u ∈ l.queue a q ++ busy from held') with waits | serves
  · rcases call.mem.mp waits with ⟨_, rfl⟩ | waits
    · exact issued.flying _ live call.came
    · exact issued.held n member u (by rw [call.held]; exact List.mem_append_left _ waits)
  · exact issued.held n member u (by rw [call.held]; exact List.mem_append_right _ serves)

theorem travels (issued : Issued image next s) (member : n ∈ image.nodes) (live : wire a mark ∈ s.pending)
    (novel : Novel image next course s n r l) : Travels image course s n (wire a mark) r := by
  refine ⟨fun u waits => ?_, fun u serves => ?_, fun c inside goes => ?_, fun c inside d inside' goes goes' same => ?_⟩
  · rw [call.result] at waits
    rcases call.mem.mp waits with ⟨_, rfl⟩ | waits
    · exact .inr (.inl ⟨call.came, rfl⟩)
    · exact .inl (by rw [call.read]; exact waits)
  · rw [call.result] at serves
    rw [call.held]; exact .inl (List.mem_append_right _ serves)
  · obtain ⟨x, there, rfl, _⟩ := call.children inside
    have fresh := call.unissued member novel there goes
    have gone : x.wire.payload ∉ r.nextState.wireCopies := fun held' => fresh (call.below issued member live held')
    exact ⟨fun waits => gone (List.mem_append_left _ waits), .inr ⟨issued.fresh fresh, (novel x there goes).2.2.2, fun held => absurd held gone⟩⟩
  · obtain ⟨x, there, rfl, _⟩ := call.children inside
    obtain ⟨y, there', rfl, _⟩ := call.children inside'
    rw [call.single x there y there' goes goes' same]

theorem untimed {c : Event} (inside : c ∈ r.children) : c.kind = .txReady ∨ c.kind = .remoteArrival := by
  obtain ⟨x, _, rfl, woken | first⟩ := call.children inside
  · exact .inl woken.wire.1
  · exact .inr first.kind

theorem phases {c : Event} (inside : c ∈ r.children) : c.key.phase = eventPhase c.kind := by
  obtain ⟨last, out, batch⟩ := call.sent
  have keys : ∀ (rows : List Recorded) (k : Nat), Keys a k rows → ∀ x ∈ rows, x.event.key.phase.val = eventPhase (kind x.event.kind) := by
    intro rows
    induction rows with
    | nil => intro _ _ x mem; cases mem
    | cons y ys ih =>
      intro k keys x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact keys.1.2.2.1
      · exact ih _ keys.2 x mem
  obtain ⟨x, there, rfl, _⟩ := call.children inside
  exact keys _ _ (batch_result batch).1 x (call.records ▸ there)

theorem later {c : Event} (inside : c ∈ r.children) : a.key.time_ns.val ≤ c.key.timeNs := by
  obtain ⟨last, out, batch⟩ := call.sent
  have keys : ∀ (rows : List Recorded) (k : Nat), Keys a k rows → ∀ x ∈ rows, EventProof.key a.key < EventProof.key x.event.key := by
    intro rows
    induction rows with
    | nil => intro _ _ x mem; cases mem
    | cons y ys ih =>
      intro k keys x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact keys.1.2.2.2
      · exact ih _ keys.2 x mem
  obtain ⟨x, there, rfl, _⟩ := call.children inside
  exact key_time (keys _ _ (batch_result batch).1 x (call.records ▸ there))

/-- **The arm keeps `Sound`.** -/
theorem keeps (on : OnCourse image course s) (distinct : ∀ p, (course p).Nodup) (member : n ∈ image.nodes)
    (travels : Travels image course s n (wire a mark) r) : Keeps image s n (wire a mark) r := by
  have plain : ∀ c ∈ r.children, c.kind ≠ .txComplete := fun c inside done => by
    rcases call.untimed inside with k | k <;> rw [k] at done <;> cases done
  refine ⟨?_, fun u serves _ => ?_, fun u held' => ?_, fun c inside => call.phases inside,
    fun c inside done => absurd done (plain c inside), travels.sends on distinct member, fun c inside d inside' peers _ same => ?_⟩
  · rw [call.result]; exact call.unique
  · rw [call.read] at serves; rw [call.result]; exact serves
  · rw [call.held]
    rw [call.result] at held'
    rcases List.mem_append.mp (show u ∈ l.queue a q ++ busy from held') with waits | serves
    · rcases call.mem.mp waits with ⟨_, rfl⟩ | waits
      · exact .inr (.inl ⟨call.came, rfl⟩)
      · exact .inl (List.mem_append_left _ waits)
    · exact .inl (List.mem_append_right _ serves)
  · rcases peers with ⟨done, _⟩ | ⟨goes, goes'⟩
    · exact absurd done (plain c inside)
    · exact travels.once c inside d inside' goes goes' same

/-- **What `InRun.next` asks for.** -/
theorem moves (issued : Issued image next s) (on : OnCourse image course s) (distinct : ∀ p, (course p).Nodup)
    (canonical : CanonicalPending s.pending) (ids : UniqueNodeIds image) (member : n ∈ image.nodes)
    (live : wire a mark ∈ s.pending) (grows : next (s.localState n) ≤ next r.nextState)
    (novel : Novel image next course s n r l) : Moves image next course s n (wire a mark) r := by
  have travels := call.travels issued member live novel
  have keeps := call.keeps on distinct member travels
  have issues : Issues image next s n r := ⟨grows, fun u used => by
    rcases used with held' | ⟨c, inside, goes, rfl⟩
    · exact .inl (call.below issued member live held')
    · obtain ⟨x, there, rfl, _⟩ := call.children inside
      obtain ⟨home, _, high, _⟩ := novel x there goes
      exact .inr ⟨home, high⟩⟩
  refine ⟨travels, fun u waits unused => ?_, fun c inside goes _ => ?_, fun c inside is => ?_, keeps.starts, fun c inside => ?_, grows,
    keeps.copies, on, issued, on.step distinct canonical ids member live call.owner travels, issued.step canonical ids member issues⟩
  · rcases travels.joins u waits with old | ⟨_, rfl⟩ | ⟨_, _⟩
    · exact absurd (List.mem_append_left _ old) (unused.1 n member)
    · exact absurd rfl (unused.2 _ live call.came)
    · rw [call.result] at waits
      rcases call.mem.mp waits with ⟨_, rfl⟩ | waits
      · exact absurd rfl (unused.2 _ live call.came)
      · exact absurd (by rw [call.held]; exact List.mem_append_left _ waits) (unused.1 n member)
  · obtain ⟨x, there, rfl, _⟩ := call.children inside
    exact .inl (call.unissued member novel there goes)
  · have := is.1
    rcases call.untimed inside with k | k <;> rw [k] at this <;> cases this
  · constructor <;> intro is <;> rcases call.untimed inside with k | k <;> rw [k] at is <;> cases is

end Lands.Call

end Machine

end DispatchProof.Model
