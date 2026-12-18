import Proof.QueueOrder.Retire

namespace QueueOrderProof

open Aeneas Aeneas.Std Result RustQueueOrder.scalar RustQueueOrder.image
open LeanGuard.Days LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private LeanGuard.Days.LinkReplay.select LeanGuard.Days.LinkReplay.priority
  from LeanGuard.Days.LinkReplay

/-- A single physical descriptor represented in the two checkers. -/
def Traffic (net : Network) (packets : Packets) (pkt : FifoLog.Packet) (pos : Position) : Prop :=
  ∃ p f, lookup packets pos.1 "waiting packet" = .ok p ∧
    lookup net.flows p.flow "flow" = .ok f ∧ p.payload = pos.1 ∧
    pkt = ⟨p.payload, p.flow, p.bytes, LeanGuard.Days.LinkReplay.priority p f⟩

variable {net : Network} {packets : Packets} {p : PfcQueueState} {q : FifoLog.Queue}
         {xs : List Entry} {order : PfcClassOrder} {state : Queue}

theorem aligned_entries (physical : FifoOrder xs q)
    (traffic : List.Forall₂ (Traffic net packets) q.waiting state.waiting) :
    List.Forall₂ (Represents net packets) xs state.waiting := by
  have len : xs.length = q.waiting.length := by
    simpa using congrArg List.length physical
  apply List.forall₂_iff_get.mpr
  refine ⟨len.trans traffic.length_eq, ?_⟩
  intro i left right
  have mid : i < q.waiting.length := len ▸ left
  have same : xs[i].1 = q.waiting[i].priority := by
    have prio := congrArg (fun ts => ts[i]?) physical
    simpa only [List.getElem?_map, List.getElem?_eq_getElem left, List.getElem?_eq_getElem mid,
      Option.map_some, Option.some.injEq] using prio
  obtain ⟨pkt, f, found, flow, _, eq⟩ := traffic.get mid right
  refine ⟨pkt, f, found, flow, Eq.trans ?_ same.symm⟩
  rw [show q.waiting[i] = _ from eq]

private theorem descriptor {a b : FifoLog.Packet} {pos : Position}
    (x : Traffic net packets a pos) (y : Traffic net packets b pos) : a = b := by
  obtain ⟨p, f, xp, xf, _, rfl⟩ := x
  obtain ⟨p', f', yp, yf, _, rfl⟩ := y
  rw [xp, Except.ok.injEq] at yp
  subst p'
  rw [xf, Except.ok.injEq] at yf
  subst f'
  rfl

private theorem erase_both {α β : Type} {r : α → β → Prop} {left : List α} {right : List β}
    (h : List.Forall₂ r left right) (i : Nat) :
    List.Forall₂ r (left.eraseIdx i) (right.eraseIdx i) := by
  induction h generalizing i with
  | nil => simp
  | cons head tail ih =>
    cases i with
    | zero => exact tail
    | succ i => exact .cons head (ih i)

/-- Replay erases by pair value, Scalar by position. An earlier equal
    pair would have the same priority, contradicting first eligibility.
    No uniqueness assumption on payloads or hops is needed. -/
theorem erase_agrees (traffic : List.Forall₂ (Traffic net packets) q.waiting state.waiting)
    {slot : Nat} {pos : Position}
    (first : q.waiting.findIdx? (fun pkt => !q.isPaused pkt.priority) = some slot)
    (hit : state.waiting[slot]? = some pos) :
    state.waiting.erase pos = state.waiting.eraseIdx slot ∧
    List.Forall₂ (Traffic net packets) (q.waiting.eraseIdx slot) (state.waiting.erase pos) := by
  obtain ⟨left, active, earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp first
  have right : slot < state.waiting.length := traffic.length_eq ▸ left
  have eq := Option.some.inj ((List.getElem?_eq_getElem right).symm.trans hit)
  subst pos
  have index : state.waiting.idxOf? state.waiting[slot] = some slot := by
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨right, by simp, ?_⟩
    intro j before same
    apply earlier j before
    have hj := before.trans right
    have rel : Traffic net packets q.waiting[j] state.waiting[j] :=
      traffic.get (before.trans left) hj
    rw [beq_iff_eq.mp same] at rel
    rw [descriptor rel (traffic.get left right)]
    exact active
  rw [List.erase_eq_eraseIdx, index]
  exact ⟨rfl, erase_both traffic slot⟩

/-- Compare a single returned option, including the empty or all-paused
    case. Both representations of the remaining queue stay aligned. -/
theorem joint_selection (tracks : Tracks order xs) (fits : xs.length ≤ Usize.max)
    (same : FifoPauses p q) (physical : FifoOrder xs q)
    (traffic : List.Forall₂ (Traffic net packets) q.waiting state.waiting)
    (ps : Pauses) (id line : Nat) (maskEq : SamePauses p ps id)
    (fifo : state.scheduler = .fifo) :
    ∃ slot, order.first_unpaused_position p = ok slot ∧
      match slot with
      | none =>
        q.firstEligible = none ∧ q.checkDecision = .ok () ∧
        LeanGuard.Days.LinkReplay.select net packets ps id line state =
          .ok ({state with ready := false, busy := none}, none)
      | some i =>
        ∃ pkt pos, q.waiting[i.val]? = some pkt ∧ state.waiting[i.val]? = some pos ∧
        q.firstEligible = some pkt ∧ Traffic net packets pkt pos ∧
        LeanGuard.Days.LinkReplay.select net packets ps id line state =
          .ok ({state with
            ready := false, busy := some pos,
            waiting := state.waiting.eraseIdx i.val}, some pos) ∧
        List.Forall₂ (Traffic net packets) (q.waiting.eraseIdx i.val)
          (state.waiting.eraseIdx i.val) := by
  obtain ⟨slot, run, replay⟩ := replay_select_refines order p xs net packets ps id line state
    fifo tracks fits (aligned_entries physical traffic) maskEq
  refine ⟨slot, run, ?_⟩
  cases slot with
  | none =>
    obtain ⟨empty, check⟩ := fifo_idle_refines tracks fits same physical run
    exact ⟨empty, check, replay⟩
  | some i =>
    obtain ⟨o, test, index, named⟩ := fifo_first_refines tracks fits same physical
    rw [run, Result.ok.injEq] at test
    subst o
    obtain ⟨left, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp index.symm
    have right : i.val < state.waiting.length := traffic.length_eq ▸ left
    obtain ⟨erase, after⟩ := erase_agrees traffic index.symm (List.getElem?_eq_getElem right)
    rw [erase] at after
    simp only [Option.bind_some, List.getElem?_eq_getElem right, Option.elim_some, erase] at replay
    exact ⟨_, _, List.getElem?_eq_getElem left, List.getElem?_eq_getElem right,
      by simpa only [Option.bind_some, List.getElem?_eq_getElem left] using named,
      traffic.get left right, replay, after⟩

theorem selected_packet {pkt : FifoLog.Packet} {pos : Position}
    (row : Traffic net packets pkt pos) :
    ∃ descriptor, lookup packets pos.1 "selected packet" = .ok descriptor ∧
      descriptor.payload = pos.1 ∧ pkt.payload = pos.1 ∧
      pkt.flow = descriptor.flow ∧ pkt.sizeBytes = descriptor.bytes := by
  obtain ⟨descriptor, _, read, _, id, rfl⟩ := row
  refine ⟨descriptor, ?_, id, id, rfl, rfl⟩
  unfold lookup at read ⊢
  split at read <;> simp_all [Pure.pure, Except.pure, throw]

end QueueOrderProof
