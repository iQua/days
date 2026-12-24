import Proof.Roce.Allocate
import Proof.Swift.Stands

/-!
# The packet that leaves with a frame

`swift::emit` builds the next packet. It is `SwiftSpec.send`.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.event
open CardProof (ran)
open RoceProof (freshPayload)

variable {g g' : FlowGeneratorState} {q q' : SwiftGenerator}

def emissionOf (e : swift.SwiftEmission) : SwiftSpec.Emission := ⟨e.psn.val, e.bytes.val, e.retransmission⟩

/-- What a new packet changes in the Rust state. The tick and the status are not among it. -/
structure Sent (g : FlowGeneratorState) (q : SwiftGenerator) (now : U64) (g' : FlowGeneratorState) (q' : SwiftGenerator) : Prop where
  sender : q' = { q with
    next_psn := q'.next_psn, rto_deadline_ns := q'.rto_deadline_ns, last_send_ns := now, has_sent := true }
  generator : g' = { g with packets_emitted := g'.packets_emitted, bytes_emitted := g'.bytes_emitted }
  bounds : SenderInv q'
  sent : g'.bytes_emitted.val ≤ q'.total_bytes.val

theorem max_time : swift.SWIFT_MAX_TIME_NS = ok (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)) :=
  (show swift.SWIFT_MAX_TIME_NS = RustSwift.swift.SWIFT_MAX_TIME_NS by with_unfolding_all rfl).trans swift_max_time_ns_ok

theorem packet_size_same : RustSwift.swift.packet_size = swift.packet_size := by with_unfolding_all rfl

/-- **`swift::emit` is `SwiftSpec.send`.** -/
theorem emit_spec {now sent packets : U64} {e : swift.SwiftEmission} {timer : Option U64} (bounds : SenderInv q)
    (total : g.bytes_emitted.val ≤ q.total_bytes.val) (left : q.next_psn.val < q.total_bytes.val)
    (run : swift.emit q g.bytes_emitted g.packets_emitted now = ok (.Ok (e, timer), q', sent, packets)) :
    let g' := { g with packets_emitted := packets, bytes_emitted := sent }
    SwiftSpec.send (senderConfigOf q) (senderOf g q) now.val =
        .ok ({ senderOf g' q' with pacer := .resting }, emissionOf e, timer.map (·.val)) ∧
      0 < e.bytes.val ∧ Sent g q now g' q' := by
  intro g'
  unfold swift.emit at run
  rw [max_time] at run
  simp only [bind_ok] at run
  split at run
  · cases CardProof.same run
  rename_i early
  have early : now.val ≤ SwiftSpec.maxSwiftTimeNs := Nat.le_of_not_lt early
  obtain ⟨size, sized, run⟩ := ran run
  obtain ⟨size', again, value⟩ := packet_size_refines q.mtu_bytes q.total_bytes q.next_psn left.le
  rw [packet_size_same] at again
  obtain rfl : size = size' := CardProof.same (sized.symm.trans again)
  have wide : 0 < size.val := by
    rw [value]
    unfold SwiftSpec.packetSize
    have := bounds.mtu_pos
    omega
  have inside : q.next_psn.val + size.val ≤ q.total_bytes.val := by
    rw [value]
    unfold SwiftSpec.packetSize
    omega
  obtain ⟨way, before, run⟩ := ran run
  cases CardProof.same before
  obtain ⟨next, added, run⟩ := ran run
  have next_ := CardProof.more added
  have order := bounds.una_le_next
  have on : q.rto_ns > 0#u64 ↔ 0 < q.rto_ns.val := Iff.rfl
  have bound (d : U64) : SenderInv { q with next_psn := next, rto_deadline_ns := d, last_send_ns := now, has_sent := true } :=
    { bounds with una_le_next := by dsimp only; omega, next_le_total := by dsimp only; omega }
  have starts_ : SwiftSpec.timerStarts (senderOf g q) ↔ 0 < q.rto_ns.val ∧ ¬q.snd_una.val < q.next_psn.val := Iff.rfl
  -- what the packet does to the counts, and then to the timer
  have rest : ∀ {bytes count : U64} {sender : SwiftGenerator} {timer' : Option U64},
      bytes.val = (if q.next_psn.val < g.bytes_emitted.val then g.bytes_emitted.val else q.next_psn.val + size.val) →
      count.val = (if q.next_psn.val < g.bytes_emitted.val then g.packets_emitted.val else g.packets_emitted.val + 1) →
      ((¬SwiftSpec.timerStarts (senderOf g q) ∧ timer' = none ∧
          sender = { q with next_psn := next, last_send_ns := now, has_sent := true }) ∨
        ∃ due : U64, SwiftSpec.timerStarts (senderOf g q) ∧ due.val = now.val + q.rto_ns.val ∧ timer' = some due ∧
          sender = { q with next_psn := next, rto_deadline_ns := due, last_send_ns := now, has_sent := true }) →
      (ok (.Ok (⟨q.next_psn, size, decide (q.next_psn < g.bytes_emitted)⟩, timer'), sender, bytes, count) :
        Result (core.result.Result (swift.SwiftEmission × Option U64) swift.SwiftRefusal × SwiftGenerator × U64 × U64)) =
        ok (.Ok (e, timer), q', sent, packets) →
      SwiftSpec.send (senderConfigOf q) (senderOf g q) now.val =
          .ok ({ senderOf g' q' with pacer := .resting }, emissionOf e, timer.map (·.val)) ∧
        0 < e.bytes.val ∧ Sent g q now g' q' := by
    intro bytes count sender timer' bytes_ count_ cases_ run
    cases CardProof.same run
    have total' : sent.val ≤ q.total_bytes.val := by rw [bytes_]; split <;> omega
    have small : ¬(if q.next_psn.val < g.bytes_emitted.val then g.packets_emitted.val else g.packets_emitted.val + 1) >
        SwiftSpec.maxU64 := by rw [← count_]; exact Nat.not_lt.mpr (U64.le_max _)
    unfold SwiftSpec.send
    rw [ite_eq_right (Nat.not_lt.mpr early)]
    simp only [show SwiftSpec.packetSize (senderConfigOf q).mtuBytes (senderConfigOf q).totalBytes (senderOf g q).nextPsn = size.val
      from value.symm]
    rcases cases_ with ⟨no, rfl, rfl⟩ | ⟨due, yes, due_, rfl, rfl⟩
    · refine ⟨(ite_eq_right small).trans ((ite_eq_right (fun h => no h.1)).trans ?_), wide, ⟨rfl, rfl, bound _, total'⟩⟩
      simp only [ite_eq_right no]
      simp [senderOf, senderStateOf, emissionOf, g', next_, bytes_, count_]
      exact ⟨rfl, rfl, rfl⟩
    · refine ⟨(ite_eq_right small).trans ((ite_eq_right (fun h => Nat.not_lt.mpr (U64.le_max due) (by rw [due_]; exact h.2))).trans ?_),
        wide, ⟨rfl, rfl, bound _, total'⟩⟩
      simp only [ite_eq_left yes]
      simp [senderOf, senderStateOf, emissionOf, g', next_, bytes_, count_, due_]
      exact ⟨rfl, rfl, rfl⟩
  split at run
  · rename_i replay
    have replay : q.next_psn.val < g.bytes_emitted.val := replay
    have bytes_ : g.bytes_emitted.val = if q.next_psn.val < g.bytes_emitted.val then g.bytes_emitted.val else q.next_psn.val + size.val :=
      (ite_eq_left replay).symm
    have count_ : g.packets_emitted.val =
        if q.next_psn.val < g.bytes_emitted.val then g.packets_emitted.val else g.packets_emitted.val + 1 := (ite_eq_left replay).symm
    split at run
    · rename_i some_
      split at run
      · rename_i busy
        exact rest bytes_ count_ (.inl ⟨fun h => h.2 (of_decide_eq_true busy), rfl, rfl⟩) run
      · rename_i idle
        sum run as deadline due
        exact rest bytes_ count_ (.inr ⟨deadline, ⟨on.mp some_, fun h => idle (decide_eq_true h)⟩, due, rfl, rfl⟩) run
    · rename_i off
      exact rest bytes_ count_ (.inl ⟨fun h => off (on.mpr h.1), rfl, rfl⟩) run
  · rename_i first
    have first : ¬q.next_psn.val < g.bytes_emitted.val := first
    sum run as count counted
    have bytes_ : next.val = if q.next_psn.val < g.bytes_emitted.val then g.bytes_emitted.val else q.next_psn.val + size.val := by
      rw [ite_eq_right first, next_]
    have count_ : count.val =
        if q.next_psn.val < g.bytes_emitted.val then g.packets_emitted.val else g.packets_emitted.val + 1 := by
      rw [ite_eq_right first, counted]; rfl
    split at run
    · rename_i some_
      split at run
      · rename_i busy
        exact rest bytes_ count_ (.inl ⟨fun h => h.2 (of_decide_eq_true busy), rfl, rfl⟩) run
      · rename_i idle
        sum run as deadline due
        exact rest bytes_ count_ (.inr ⟨deadline, ⟨on.mp some_, fun h => idle (decide_eq_true h)⟩, due, rfl, rfl⟩) run
    · rename_i off
      exact rest bytes_ count_ (.inl ⟨fun h => off (on.mpr h.1), rfl, rfl⟩) run

end SwiftProof
