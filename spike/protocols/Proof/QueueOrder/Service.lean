import Proof.QueueOrder.Pfc
import Proof.QueueOrder.Mutation
import Proof.Time.Result
import LeanGuard.Days.FifoEventLog

namespace QueueOrderProof

open Aeneas Aeneas.Std Result RustQueueOrder.scalar RustQueueOrder.image
open LeanGuard.Days LeanGuard.Days.MechanismEventLog

/-- A checkpoint can report a pause before the identities of its controllers
    are known. Once known, only the order of the controllers may differ. -/
def FifoPauses (p : PfcQueueState) (q : FifoLog.Queue) : Prop :=
  ∀ i < 8, match q.pauses.getD i (.controllers []) with
    | .controllers ids => ids.Perm ((mask p).getD i [])
    | .pausedAtStart => (mask p).getD i [] ≠ []

def FifoOrder (xs : List Entry) (q : FifoLog.Queue) : Prop :=
  xs.map Prod.fst = q.waiting.map FifoLog.Packet.priority

def pausedClasses (p : PfcQueueState) : List Nat :=
  (List.range 8).filter fun i => !Semantics.Pfc.eligible (mask p) i

variable {p : PfcQueueState} {q : FifoLog.Queue} {xs : List Entry} {order : PfcClassOrder}

private theorem held (same : FifoPauses p q) (i : Nat) (valid : i < 8) :
    q.isPaused i = !Semantics.Pfc.eligible (mask p) i := by
  specialize same i valid
  simp only [FifoLog.Queue.isPaused, Semantics.Pfc.eligible]
  cases h : q.pauses.getD i (.controllers []) with
  | controllers ids =>
    rw [h] at same
    exact congrArg Bool.not (List.Perm.isEmpty_eq same)
  | pausedAtStart =>
    rw [h] at same
    simp only [WfqLog.PauseState.paused, List.isEmpty_eq_false_iff.mpr same, Bool.not_false]

theorem fifo_pauses_refine (same : FifoPauses p q) :
    pausedClasses p = (List.range 8).filter q.isPaused ∧
      pfc_any_paused p = ok (! (pausedClasses p).isEmpty) := by
  constructor
  · exact List.filter_congr (fun i hi => (held same i (List.mem_range.mp hi)).symm)
  obtain ⟨b, run, present⟩ := any_paused_eligible_refines p
  rw [run, Result.ok.injEq, Bool.eq_iff_iff, present]
  simp [pausedClasses, List.filter_eq_nil_iff]

private theorem index_matches (same : FifoPauses p q) (physical : FifoOrder xs q)
    (valid : ∀ x ∈ xs, x.1 < 8) :
    xs.findIdx? (fun x => Semantics.Pfc.eligible (mask p) x.1) =
      q.waiting.findIdx? (fun pkt => !q.isPaused pkt.priority) := by
  let a := Semantics.Pfc.eligible (mask p)
  let b := fun i => !q.isPaused i
  have congruent (ys : List Nat) (small : ∀ y ∈ ys, y < 8) :
      ys.findIdx? a = ys.findIdx? b := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have eq : a y = b y := by simp only [a, b, held same y (small y (by simp)), Bool.not_not]
      rw [List.findIdx?_cons, List.findIdx?_cons, eq, ih (fun z hz => small z (by simp [hz]))]
  have eq := congruent (xs.map Prod.fst) (by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact valid x hx)
  have result := eq.trans (congrArg (List.findIdx? b) physical)
  simp only [List.findIdx?_map] at result
  exact result

/-- The selected slot indexes precisely the FIFO checker's first eligible
    packet. There is no assumption that a packet is eligible. -/
theorem fifo_first_refines (tracks : Tracks order xs) (fits : xs.length ≤ Usize.max)
    (same : FifoPauses p q) (physical : FifoOrder xs q) :
    ∃ slot, order.first_unpaused_position p = ok slot ∧
      slot.map (·.val) = q.waiting.findIdx? (fun pkt => !q.isPaused pkt.priority) ∧
      q.firstEligible = slot.bind (fun i => q.waiting[i.val]?) := by
  obtain ⟨slot, run, index⟩ := first_eligible_refines order p xs tracks fits
  rw [index_matches same physical tracks.valid] at index
  refine ⟨slot, run, index, ?_⟩
  rw [FifoLog.Queue.firstEligible, List.find?_eq_bind_findIdx?_getElem?, ← index, Option.bind_map]
  rfl

/-- The idle-service check accepts the branch on which no slot is returned. -/
theorem fifo_idle_refines (tracks : Tracks order xs) (fits : xs.length ≤ Usize.max)
    (same : FifoPauses p q) (physical : FifoOrder xs q)
    (noneFound : order.first_unpaused_position p = ok none) :
    q.firstEligible = none ∧ q.checkDecision = .ok () := by
  obtain ⟨slot, run, _, first⟩ := fifo_first_refines tracks fits same physical
  rw [noneFound, Result.ok.injEq] at run
  subst slot
  refine ⟨first, ?_⟩
  simp only [FifoLog.Queue.checkDecision, first]
  split <;> first | rfl | split <;> rfl

private theorem packet_beq (a b : FifoLog.Packet) : (a == b) = true ↔ a = b := by
  cases a
  cases b
  simp [BEq.beq, FifoLog.instBEqPacket.beq]

private theorem remove_first {slot : Nat} {packet : FifoLog.Packet}
    (first : q.waiting.findIdx? (fun pkt => !q.isPaused pkt.priority) = some slot)
    (found : q.waiting[slot]? = some packet) :
    q.isPaused packet.priority = false ∧ q.waiting.erase packet = q.waiting.eraseIdx slot := by
  obtain ⟨bound, active, earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp first
  have eq := Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans found)
  rw [eq] at active
  have index : q.waiting.idxOf? packet = some slot := by
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨bound, (packet_beq _ _).mpr eq, ?_⟩
    intro j hj hit
    apply earlier j hj
    rwa [(packet_beq _ _).mp hit]
  rw [List.erase_eq_eraseIdx, index]
  exact ⟨by simpa using active, rfl⟩

/-- Project only the fields observed by FifoLog.step. The caller supplies
    external row metadata, including the line and queue identity. -/
def observed (q : FifoLog.Queue) (p : PfcQueueState) (r : FifoLog.Row) (kind : FifoLog.Kind)
    (t : Nat) (packet : FifoLog.Packet) (due : Option Nat) : FifoLog.Row :=
  {r with
    key := {r.key with timeNs := t}, kind, rate := q.rate, monitor := q.monitor,
    packet := some packet, paused := pausedClasses p, departure := due}

/-- An admission appends the same priority to the class order and the
    physical FIFO. The row requests service with the checker's reservation rule. -/
theorem fifo_enqueue_refines (tracks : Tracks order xs) (fresh : Fresh order xs)
    (same : FifoPauses p q) (physical : FifoOrder xs q)
    (r : FifoLog.Row) (packet : FifoLog.Packet) (i : Usize)
    (priority : packet.priority = i.val) (valid : i.val < 8) (room : order.next_seq.val < U64.max) :
    ∃ next, order.push i = ok next ∧
      let ys := xs ++ [(i.val, order.next_seq)]
      let after := {q with
        waiting := q.waiting ++ [packet],
        decision := q.requestService r.key.timeNs r.line}
      FifoLog.step q (observed q p r .enqueue r.key.timeNs packet none) = .ok after ∧
      Tracks next ys ∧ Fresh next ys ∧ FifoOrder ys after := by
  obtain ⟨next, push, _, updated, fresh'⟩ := push_tracks order i xs tracks fresh valid room
  refine ⟨next, push, ?_, updated, fresh', ?_⟩
  · simp [FifoLog.step, FifoLog.checkConfig, observed, (fifo_pauses_refine same).1,
      LeanGuard.Shared.require, LeanGuard.Shared.requireSome, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  · unfold FifoOrder at physical ⊢
    simp [priority, physical]

/-- The packet selected by the class index satisfies the actual FIFO service
    decision with the deadline obtained from the checked Rust arrival. -/
theorem fifo_schedule_refines (tracks : Tracks order xs) (fits : xs.length ≤ Usize.max)
    (same : FifoPauses p q) (physical : FifoOrder xs q)
    (r : FifoLog.Row) (slot : Usize) (packet : FifoLog.Packet)
    (selected : order.first_unpaused_position p = ok (some slot))
    (found : q.waiting[slot.val]? = some packet)
    (link : RustTime.image.LinkDescriptor) (start bytes arrival : U64)
    (idle : q.inService = none)
    (reserved : ∀ t line, q.decision = some (t, line) → t ≤ start.val)
    (size : packet.sizeBytes = bytes.val) (rate : q.rate = link.rate_bps.val)
    (clock : link.arrival_time_ns start bytes = ok (.Ok arrival)) :
    ∃ due, U64.checked_sub arrival link.propagation_ns = some due ∧
      let after := {q with
        waiting := q.waiting.eraseIdx slot.val,
        inService := some (packet, due.val), decision := none}
      FifoLog.step q (observed q p r .schedule start.val packet (some due.val)) = .ok after ∧
      FifoOrder (xs.eraseIdx slot.val) after := by
  obtain ⟨idx, run, index, first⟩ := fifo_first_refines tracks fits same physical
  rw [selected, Result.ok.injEq] at run
  subst idx
  rw [Option.bind_some, found] at first
  obtain ⟨unpaused, erase⟩ := remove_first index.symm found
  obtain ⟨due, sub, deadline, _⟩ := TimeProof.departure_refines link start bytes arrival clock
  have bounded : due.val < 18446744073709551616 := BitVec.isLt due.bv
  rw [← size, ← rate] at deadline
  refine ⟨due, sub, ?_, ?_⟩
  · cases decision : q.decision with
    | none =>
      simp [FifoLog.step, FifoLog.checkConfig, observed, (fifo_pauses_refine same).1,
        LeanGuard.Shared.require, LeanGuard.Shared.requireSome, Bind.bind, Except.bind,
        Pure.pure, Except.pure, idle, decision, unpaused, first, erase, ← deadline, bounded]
    | some pair =>
      obtain ⟨t, line⟩ := pair
      have ready := reserved t line decision
      simp [FifoLog.step, FifoLog.checkConfig, observed, (fifo_pauses_refine same).1,
        LeanGuard.Shared.require, LeanGuard.Shared.requireSome, Bind.bind, Except.bind,
        Pure.pure, Except.pure, idle, decision, ready, unpaused, first, erase, ← deadline, bounded]
  · unfold FifoOrder at physical ⊢
    simpa only [List.eraseIdx_map] using congrArg (fun ys => ys.eraseIdx slot.val) physical

/-- The pending packet departs at exactly its stored deadline, regardless
    of any changes in the pause mask while it was in service. -/
theorem fifo_depart_refines (same : FifoPauses p q) (r : FifoLog.Row) (packet : FifoLog.Packet)
    (due : U64) (busy : q.inService = some (packet, due.val)) :
    FifoLog.step q (observed q p r .depart due.val packet (some due.val)) =
      .ok {q with inService := none, decision := q.requestService due.val r.line} := by
  simp [FifoLog.step, FifoLog.checkConfig, observed, (fifo_pauses_refine same).1,
    LeanGuard.Shared.require, LeanGuard.Shared.requireSome, Bind.bind, Except.bind,
    Pure.pure, Except.pure, busy]

/-- The no-controller path returns the physical head without querying the
    class index. Only that packet's priority, if present, must be valid. -/
theorem fifo_front_refines (same : FifoPauses p q) (fast : pfc_any_paused p = ok false)
    (valid : ∀ pkt ∈ q.waiting.head?, pkt.priority < 8) :
    q.firstEligible = q.waiting.head? := by
  obtain ⟨b, run, present⟩ := any_paused_eligible_refines p
  rw [fast, Result.ok.injEq] at run
  subst b
  rw [FifoLog.Queue.firstEligible]
  cases waiting : q.waiting with
  | nil => rfl
  | cons packet rest =>
    have small := valid packet (by simp [waiting])
    have free : Semantics.Pfc.eligible (mask p) packet.priority = true := by
      apply Bool.eq_true_of_not_eq_false
      intro blocked
      exact Bool.false_ne_true (present.mpr ⟨_, small, blocked⟩)
    simp [held same _ small, free]

end QueueOrderProof
