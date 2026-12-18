import Proof.QueueOrder.Joint

namespace QueueOrderProof

open Aeneas Aeneas.Std Result RustQueueOrder.scalar RustQueueOrder.image
open EventProof ServiceProof
open LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog
open LeanGuard.Days.MechanismEventLog.EcmpLog
open private LeanGuard.Days.LinkReplay.select LeanGuard.Days.LinkReplay.transmit
  LeanGuard.Days.LinkReplay.checkOrigin from LeanGuard.Days.LinkReplay

/-- One selected service, observed by both log checkers. The slot names
    the packet and hop supplied to the emission code. Time, counters and
    the actual FIFO rows are conclusions, not assumed successful runs. -/
theorem fifo_transmission (order : PfcClassOrder) (p : PfcQueueState) (xs : List Entry)
    (q : FifoLog.Queue) (tracks : Tracks order xs) (fits : xs.length ≤ Usize.max)
    (same : FifoPauses p q) (physical : FifoOrder xs q)
    (net : Network) (packets : Packets) (state : Queue) (ps : Pauses)
    (traffic : List.Forall₂ (Traffic net packets) q.waiting state.waiting)
    (fifo : state.scheduler = .fifo) (s : Service) (slot : Usize)
    (pauses : SamePauses p ps s.parent.target.val)
    (selected : order.first_unpaused_position p = ok (some slot))
    (hit : state.waiting[slot.val]? = some (s.payload.val, s.hop))
    (size : ∀ pkt, lookup packets s.payload.val "selected packet" = .ok pkt →
      pkt.bytes = s.bytes.val)
    (idle : q.inService = none)
    (reserved : ∀ t line, q.decision = some (t, line) → t ≤ s.start.val)
    (rate : q.rate = s.link.rate_bps.val) (positive : 0 < q.rate) (nonempty : 0 < s.bytes.val)
    (phase : s.parent.key.phase.val = 2)
    (bound : s.start.val + DaysExecutor.linkDelayNs (TimeProof.link s.link) s.bytes.val ≤ U64.max)
    (cursor : U64) (init before : Children) (frame : Option Recorded)
    (prior : Batch s.parent cursor init frame.toList s.seq before)
    (control : ∀ c ∈ frame, c.event.kind = .RemoteArrival)
    (room : s.seq.val + 2 ≤ U64.max) (space : before.val.length + 2 ≤ Usize.max)
    (node : Node) (index : node.origin = cursor.val) (cs : Channels) (line : Nat)
    (schedule depart : FifoLog.Row) :
    ∃ (pkt : FifoLog.Packet) (desc : LeanGuard.Shared.Witness.Packet) (i : Usize) (k : U64)
      (updated : PfcClassOrder) (d a next last : U64) (out : Children),
      q.firstEligible = some pkt ∧ pkt.payload = s.payload.val ∧ pkt.sizeBytes = s.bytes.val ∧
      lookup packets s.payload.val "selected packet" = .ok desc ∧
      i.val = pkt.priority ∧ order.pop i = ok (some k, updated) ∧
      Sent s before d a next last out ∧
      let chosen := some (s.payload.val, s.hop)
      let busy := {q with
        waiting := q.waiting.eraseIdx slot.val, inService := some (pkt, d.val), decision := none}
      let after := {busy with inService := none, decision := some (d.val, depart.line)}
      let waiting := state.waiting.eraseIdx slot.val
      let l : RunLink :=
        ⟨s.parent.target.val, s.link.target.val, s.link.rate_bps.val, s.link.propagation_ns.val⟩
      let children := (frame.toList ++ s.pair d a next).map Recorded.witness
      LeanGuard.Days.LinkReplay.select net packets ps s.parent.target.val line state =
        .ok ({state with ready := false, busy := chosen, waiting}, chosen) ∧
      FifoLog.step q (observed q p schedule .schedule s.start.val pkt (some d.val)) = .ok busy ∧
      FifoLog.step busy (observed busy p depart .depart d.val pkt (some d.val)) = .ok after ∧
      Tracks updated (xs.eraseIdx slot.val) ∧ FifoOrder (xs.eraseIdx slot.val) after ∧
      List.Forall₂ (Traffic net packets) after.waiting waiting ∧
      (Fresh order xs → Fresh updated (xs.eraseIdx slot.val)) ∧
      LeanGuard.Days.LinkReplay.checkOrigin line node (witness s.parent none) children = .ok () ∧
      last.val = node.origin + children.length ∧
      (LeanGuard.Days.LinkReplay.transmit net cs state l desc s.hop s.start.val
        (node.origin + frame.toList.length) line = .ok ((s.pair d a next).map Recorded.witness) ↔
        Allows net cs state desc s.hop s.target.val s.start.val a.val) := by
  obtain ⟨idx, run, agreement⟩ := joint_selection tracks fits same physical traffic ps
    s.parent.target.val line pauses fifo
  rw [selected, Result.ok.injEq] at run
  subst idx
  obtain ⟨pkt, pos, found, location, first, row, choice, related⟩ := agreement
  rw [hit, Option.some.injEq] at location
  subst pos
  obtain ⟨desc, lookup, id, payload, _, bytes⟩ := selected_packet row
  have length := size desc lookup
  rw [length] at bytes
  obtain ⟨d, a, next, last, out, sent⟩ := (sent_iff s before phase).mpr
    ⟨rate ▸ positive, nonempty, bound, room, space⟩
  obtain ⟨i, k, updated, due, classEq, pop, sub, start, finish, tracks', order', fresh⟩ :=
    fifo_service_refines order p xs q tracks fits same physical schedule depart slot pkt
      selected found s.link s.start s.bytes a idle reserved bytes rate sent.1
  have hd := Option.some.inj (sent.2.1.symm.trans sub)
  subst due
  obtain ⟨origin, count, _, _⟩ := service_origin sent prior control line node none index
  refine ⟨pkt, desc, i, k, updated, d, a, next, last, out, first, payload, bytes, lookup,
    classEq, pop, sent, choice, start, finish, tracks', order', related, fresh, origin, ?_, ?_⟩
  · simpa only [List.length_map] using count
  · rw [index, ← (batch_result prior).2.1]
    exact transmit_iff sent net cs state _ desc line rfl rfl rfl length id

end QueueOrderProof
