import Proof.Roce.Fronts
import Proof.Roce.HostTick

/-! The first-send count may exceed the canonical count at the end of
an imported transfer. During replay it stays fixed. A replay below the
recorded high-water mark always fits in the emitted prefix. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RustTime.image
open PfcControl.Grid (senderConfig senderState)

structure Prefix (c : SenderConfig) (s : SenderState) : Prop where
  mtu : 0 < c.mtuBytes
  una : s.sndUna ≤ s.nextPsn
  high : s.nextPsn ≤ s.bytesEmitted
  total : s.bytesEmitted ≤ c.totalBytes
  left : boundary c s.sndUna = true
  cursor : boundary c s.nextPsn = true
  right : boundary c s.bytesEmitted = true
  count : s.bytesEmitted = RoceSpec.prefixBytes c.mtuBytes c.totalBytes s.packetsEmitted

variable {c : SenderConfig} {s t : SenderState} {psn high : Nat}

theorem StateOk.prefix {g : FlowGeneratorState} {r : RoceGenerator} (h : StateOk g r) :
    Prefix (senderConfig r) (senderState g r) := by
  have seq := h.sequence
  simp only [RoceSpec.sequence, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at seq
  obtain ⟨u, n, b, a, p, e⟩ := seq
  exact ⟨h.mtu, u, n, b, a, p, e, h.emitted⟩

theorem Prefix.sequence {g : FlowGeneratorState} {r : RoceGenerator}
    (h : Prefix (senderConfig r) (senderState g r)) : Sequence g r :=
  ⟨h.mtu, h.una, h.high, h.total, h.count⟩

theorem Prefix.same (h : Prefix c s) (eq : SameData s t) : Prefix c t := by
  refine ⟨h.mtu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [eq.una, eq.cursor, eq.high, eq.count]
  exact h.una
  exact h.high
  exact h.total
  exact h.left
  exact h.cursor
  exact h.right
  exact h.count

theorem packet_end (start : boundary c psn = true) (live : psn < c.totalBytes) :
    boundary c (psn + packetSize c psn) = true := by
  simp only [boundary, Bool.or_eq_true, decide_eq_true_eq] at *
  have aligned := start.resolve_right (Nat.ne_of_lt live)
  unfold packetSize
  by_cases whole : c.mtuBytes ≤ c.totalBytes - psn
  · rw [min_eq_left whole, Nat.add_mod_right, aligned]
    exact .inl rfl
  · rw [min_eq_right (by omega)]
    exact .inr (by omega)

theorem packet_fits (start : boundary c psn = true) (finish : boundary c high = true)
    (replay : psn < high) (bound : high ≤ c.totalBytes) :
    psn + packetSize c psn ≤ high := by
  simp only [boundary, Bool.or_eq_true, decide_eq_true_eq] at start finish
  have left := Nat.dvd_of_mod_eq_zero (start.resolve_right (by omega))
  unfold packetSize
  rcases finish with aligned | rfl
  · have gap := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero aligned) left
    have enough := Nat.le_of_dvd (Nat.sub_pos_of_lt replay) gap
    omega
  · omega

theorem Prefix.extend (h : Prefix c s) (first : s.nextPsn = s.bytesEmitted)
    (live : s.nextPsn < c.totalBytes) :
    s.nextPsn + packetSize c s.nextPsn =
      RoceSpec.prefixBytes c.mtuBytes c.totalBytes (s.packetsEmitted + 1) := by
  have high := h.count
  unfold RoceSpec.prefixBytes at *
  rw [Nat.succ_mul]
  unfold packetSize
  omega

end RoceProof
