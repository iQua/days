import Proof.Roce.Ack

/-! The old and new timer slots are separate. An advancing ACK can
cancel the last one. A live NACK at the same UNA replaces it. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def deadlineFits (g : FlowGeneratorState) (r : RoceGenerator) (ack now : U64) : Prop :=
  r.rto_ns.val ≠ 0 → ack.val < g.bytes_emitted.val → now.val + r.rto_ns.val ≤ maxU64

def replacement (g : FlowGeneratorState) (r : RoceGenerator) (ack now : U64) : Option U64 :=
  if r.rto_ns.val ≠ 0 ∧ ack.val < g.bytes_emitted.val then U64.checked_add now r.rto_ns else none

def updated (g : FlowGeneratorState) (r : RoceGenerator) (ack : U64) (nack : Bool)
    (now : U64) : RoceGenerator :=
  let d := if r.rto_ns.val = 0 then r.rto_deadline_ns
    else (replacement g r ack now).getD 0#u64
  setTimer (ackCursor r ack nack) d

theorem fresh_una (g : FlowGeneratorState) (r : RoceGenerator) (ack : U64) (nack : Bool)
    (hf : freshAck (senderState g r) ack.val nack) : r.snd_una.val ≤ ack.val := by
  cases nack <;> simp [freshAck, senderState] at hf <;> omega

theorem old_timer (g : FlowGeneratorState) (r : RoceGenerator) :
    (oldTimer g r).map UScalar.val = (senderState g r).rtoDeadlineNs := by
  unfold oldTimer senderState
  split <;> rfl

theorem replacement_time (g : FlowGeneratorState) (r : RoceGenerator) (ack now : U64)
    (fit : deadlineFits g r ack now) :
    (replacement g r ack now).map UScalar.val =
      if r.rto_ns.val ≠ 0 ∧ ack.val < g.bytes_emitted.val
        then some (now.val + r.rto_ns.val) else none := by
  unfold replacement
  split
  · rename_i h
    have hd := check_add now r.rto_ns
    rw [ite_eq_left (fit h.1 h.2)] at hd
    obtain ⟨d, hd, vd⟩ := hd
    simp [hd, vd]
  · rfl

theorem updated_view (g : FlowGeneratorState) (r : RoceGenerator)
    (ack : U64) (nack : Bool) (now : U64)
    (hf : freshAck (senderState g r) ack.val nack) (fit : deadlineFits g r ack now) :
    senderState g (updated g r ack nack now) =
      afterAck (senderConfig r) now.val ack.val nack (senderState g r) := by
  have le := fresh_una g r ack nack hf
  have hd := replacement_time g r ack now fit
  simp only [senderState, updated, setTimer, cursor_una, cursor_position, afterAck, withDeadline,
    max_eq_right le, senderConfig]
  by_cases enabled : r.rto_ns.val ≠ 0 ∧ ack.val < g.bytes_emitted.val
  · rw [ite_eq_left enabled] at hd
    obtain ⟨d, he, vd⟩ := Option.map_eq_some_iff.mp hd
    simp [ackCursor, enabled.1, enabled.2, he, vd]
    rfl
  · simp [ackCursor, enabled]
    rfl

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual lift

theorem renew_refines (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor)
    (ack : U64) (nack : Bool) (now stop : U64)
    (hf : freshAck (senderState g r) ack.val nack) (fit : deadlineFits g r ack now) :
    renew g r p ack nack now stop =
      resumeAck g (updated g r ack nack now) now stop (oldTimer g r) (replacement g r ack now) := by
  have le := fresh_una g r ack nack hf
  by_cases off : r.rto_ns.val = 0
  · simp [renew, updated, off, replacement, oldTimer]
    rfl
  simp only [renew, bne_iff_ne, off, branch, UScalar.lt_equiv, cursor_una, max_eq_right le,
    bind_ok, updated, replacement, oldTimer, ite_false]
  by_cases more : ack.val < g.bytes_emitted.val
  · have hd := check_add now r.rto_ns
    rw [ite_eq_left (fit off more)] at hd
    obtain ⟨d, hd, _⟩ := hd
    simp [off, more, hd]
  · simp [off, more]

theorem renew_overflow (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor)
    (ack : U64) (nack : Bool) (now stop : U64)
    (hf : freshAck (senderState g r) ack.val nack) (bad : ¬deadlineFits g r ack now) :
    renew g r p ack nack now stop =
      ok (.Err (.GeneratorTimeOverflow p.flow), g, ackCursor r ack nack) := by
  obtain ⟨onTime, bad⟩ := not_imp.mp bad
  obtain ⟨outstanding, late⟩ := not_imp.mp bad
  have hd := check_add now r.rto_ns
  rw [ite_eq_right late] at hd
  simp [renew, onTime, cursor_una, max_eq_right (fresh_una g r ack nack hf), outstanding, hd, branch]

end RoceProof
