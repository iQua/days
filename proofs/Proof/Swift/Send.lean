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
  obtain ⟨next, added, run⟩ := ran run
  have next_ := CardProof.more added
  have order := bounds.una_le_next
  have on : q.rto_ns > 0#u64 ↔ 0 < q.rto_ns.val := Iff.rfl
  have bound (d : U64) : SenderInv { q with next_psn := next, rto_deadline_ns := d, last_send_ns := now, has_sent := true } :=
    { bounds with una_le_next := by dsimp only; omega, next_le_total := by dsimp only; omega }
  -- The present rule of the timer.
  have starts_ : SwiftSpec.timerStarts (senderOf g q) ↔ q.rto_ns.val > 0 ∧ ¬q.snd_una.val < g.bytes_emitted.val := Iff.rfl
  have spec : ∀ {s : SwiftSpec.SenderState} {timer : Option Nat},
      ¬(if q.next_psn.val < g.bytes_emitted.val then g.packets_emitted.val else g.packets_emitted.val + 1) > SwiftSpec.maxU64 →
      ¬(SwiftSpec.timerStarts (senderOf g q) ∧ now.val + q.rto_ns.val > SwiftSpec.maxU64) →
      s = { senderOf g q with
        nextPsn := q.next_psn.val + size.val
        bytesEmitted := if q.next_psn.val < g.bytes_emitted.val then g.bytes_emitted.val else q.next_psn.val + size.val
        packetsEmitted := if q.next_psn.val < g.bytes_emitted.val then g.packets_emitted.val else g.packets_emitted.val + 1
        rtoDeadlineNs := if SwiftSpec.timerStarts (senderOf g q) then now.val + q.rto_ns.val
          else q.rto_deadline_ns.val
        lastSendNs := now.val, hasSent := true, pacer := .resting } →
      timer = (if SwiftSpec.timerStarts (senderOf g q) then some (now.val + q.rto_ns.val) else none) →
      SwiftSpec.send (senderConfigOf q) (senderOf g q) now.val =
        .ok (s, emissionOf ⟨q.next_psn, size, decide (q.next_psn < g.bytes_emitted)⟩, timer) := by
    intro s timer small fits state timer_
    subst state timer_
    unfold SwiftSpec.send
    rw [ite_eq_right (Nat.not_lt.mpr early)]
    simp only [show SwiftSpec.packetSize (senderConfigOf q).mtuBytes (senderConfigOf q).totalBytes (senderOf g q).nextPsn = size.val
      from value.symm]
    exact (ite_eq_right small).trans (ite_eq_right fits)
  split at run
  · rename_i replay
    have replay : q.next_psn.val < g.bytes_emitted.val := replay
    have small : ¬g.packets_emitted.val > SwiftSpec.maxU64 := Nat.not_lt.mpr (U64.le_max _)
    have busy : q.snd_una.val < g.bytes_emitted.val := by omega
    split at run
    · rw [ite_eq_left (show q.snd_una < g.bytes_emitted from busy)] at run
      cases CardProof.same run
      refine ⟨spec (by rw [ite_eq_left replay]; exact small) (by simp [starts_, busy]) ?_ (by simp [starts_, busy]), wide,
        ⟨rfl, rfl, bound _, total⟩⟩
      simp only [starts_]
      simp [senderOf, senderStateOf, g', next_, replay, busy]
    · cases CardProof.same run
      refine ⟨spec (by rw [ite_eq_left replay]; exact small) (by simp [starts_, busy]) ?_ (by simp [starts_, busy]), wide,
        ⟨rfl, rfl, bound _, total⟩⟩
      simp only [starts_]
      simp [senderOf, senderStateOf, g', next_, replay, busy]
  · rename_i first
    have first : ¬q.next_psn.val < g.bytes_emitted.val := first
    have busy : q.snd_una.val < next.val := by omega
    sum run as total' counted
    have counted : total'.val = g.packets_emitted.val + 1 := counted
    have small : ¬(if q.next_psn.val < g.bytes_emitted.val then g.packets_emitted.val else g.packets_emitted.val + 1) >
        SwiftSpec.maxU64 := by
      rw [ite_eq_right first, ← counted]
      exact Nat.not_lt.mpr (U64.le_max _)
    have top : next.val ≤ q.total_bytes.val := by omega
    split at run
    · rename_i some_
      have some_ := on.mp some_
      split at run
      · rename_i before
        have before : q.snd_una.val < g.bytes_emitted.val := before
        cases CardProof.same run
        refine ⟨spec small (by simp [starts_, before]) ?_ (by simp [starts_, before]), wide,
          ⟨rfl, rfl, bound _, top⟩⟩
        simp only [starts_]
        simp [senderOf, senderStateOf, g', next_, counted, first, before]
      · rename_i before
        have before : ¬q.snd_una.val < g.bytes_emitted.val := before
        have starts : SwiftSpec.timerStarts (senderOf g q) := ⟨some_, before⟩
        sum run as deadline due
        cases CardProof.same run
        refine ⟨spec small (fun h => Nat.not_lt.mpr (U64.le_max deadline) (by rw [due]; exact h.2)) ?_
          (by rw [ite_eq_left starts, ← due]; rfl), wide,
          ⟨rfl, rfl, bound _, top⟩⟩
        rw [ite_eq_left starts, ite_eq_right first, ite_eq_right first]
        simp [senderOf, senderStateOf, g', next_, counted, due]
    · rename_i off
      have off : q.rto_ns.val = 0 := by have := mt on.mpr off; omega
      cases CardProof.same run
      refine ⟨spec small (by simp [starts_, off]) ?_ (by simp [starts_, off]), wide,
        ⟨rfl, rfl, bound _, top⟩⟩
      simp only [starts_]
      simp [senderOf, senderStateOf, g', next_, counted, first, off]

end SwiftProof
