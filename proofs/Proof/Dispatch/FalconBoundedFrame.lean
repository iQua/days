import Proof.Dispatch.FalconLeaves
import Proof.Dispatch.FalconWindowLoss

/-! # The sender after the port has chosen a Falcon frame -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

variable {w v w' v' : FalconWindow} {k base : Nat} {ps : List Packet}

variable {s s' : falcon.FalconSender} {now : U64}

/-- A transmission changes the activity time and may add an in-flight
    packet. The timeout and RACK parameters stay with the old packets. -/
structure Transmitted (s s' : falcon.FalconSender) (now : U64) : Prop where
  leaves : Leaves s.window s'.window
  failed : s'.failed = s.failed
  rto : s'.control.rto_ns = s.control.rto_ns
  limit : s'.rack_limit = s.rack_limit
  sent : s'.rack_sent_ns = s.rack_sent_ns
  delay : s'.rack_rto_ns = s.rack_rto_ns
  mode : s'.config.recovery = s.config.recovery
  sample : s'.control.has_sample = s.control.has_sample
  probe : s'.probed = false
  activity : s'.last_activity_ns = now
  pto : s'.tlp_pto_ns = s.tlp_pto_ns

theorem Bounded.choice (h : Bounded s k) {x} (step : falcon.choice s = ok x) :
    match x with
    | .First => s.window.next.val < s.packets.val ∧ s.window.next.val - s.window.base.val < 2 ^ k
    | .Again n => lowest_waiting s.window = ok (some n)
    | .Nothing => True := by
  unfold falcon.choice at step
  obtain ⟨f, allowed, step⟩ := ran step
  obtain ⟨_, _, step⟩ := ran step
  obtain ⟨o, first, step⟩ := ran step
  cases o with
  | some n =>
    obtain ⟨_, _, step⟩ := ran step
    split at step
    · split at step <;> cases same step
      · exact first
      · trivial
    · cases same step; trivial
  | none =>
    simp only [lift, bind_ok] at step
    obtain ⟨m, pick, step⟩ := ran step
    have max := h.capacity.allowed allowed
    have cast : (UScalar.cast .U64 s.config.tx_window).val = s.config.tx_window.val := by simp
    have le : m.val ≤ min s.control.max_cwnd_packets.val s.config.tx_window.val := by
      split at pick <;> cases same pick <;> scalar_tac
    split at step
    case isFalse => cases same step; trivial
    rename_i before
    obtain ⟨edge, add, step⟩ := ran step
    split at step
    case isFalse => cases same step; trivial
    rename_i inside
    split at step
    case isFalse => cases same step; trivial
    cases same step
    have end' := CardProof.more add
    have lt : s.window.next.val < edge.val := inside
    have early : s.window.next.val < s.packets.val := before
    have := h.window.order.1
    refine ⟨early, lt_of_lt_of_le (lt_min (by omega) (lt_of_lt_of_le ?_ le)) h.room⟩
    omega

theorem Bounded.frame (h : Bounded s k) {sent}
    (step : falcon.on_frame s now = ok (.Ok sent, s')) :
    Bounded s' k ∧ Transmitted s s' now := by
  unfold falcon.on_frame at step
  obtain ⟨l, check, step⟩ := ran step
  have size : l.val = SwiftSpec.maxSwiftTimeNs := by rw [same (check.symm.trans max_time)]; rfl
  split at step
  · cases same step
  rename_i before
  have finite := finite_time (now := now) (by rw [← size]; exact Nat.le_of_not_lt before)
  obtain ⟨x, choice, step⟩ := ran step
  have room := h.choice choice
  cases x with
  | Nothing => cases same step
  | First =>
    obtain ⟨_, _, step⟩ := ran step
    obtain ⟨_, issued, step⟩ := ran step
    obtain ⟨_, _, step⟩ := ran step
    obtain ⟨_, _, step⟩ := ran step
    obtain ⟨_, _, step⟩ := ran step
    obtain ⟨_, _, step⟩ := ran step
    cases same step
    obtain ⟨tracks, leaves, next⟩ := h.window.first room.2 (lt_of_lt_of_le room.1 h.packets) finite issued
    exact ⟨⟨tracks, ⟨h.capacity.pos, h.capacity.minimum, h.capacity.current⟩, h.room, next ▸ room.1, h.packets⟩,
      ⟨leaves, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | Again n =>
    obtain ⟨⟨old, _⟩, pick, step⟩ := ran step
    have eq : old = s.window := by split at pick <;> cases same pick <;> rfl
    subst old
    obtain ⟨_, _, step⟩ := ran step
    obtain ⟨_, issued, step⟩ := ran step
    obtain ⟨_, _, step⟩ := ran step
    obtain ⟨_, _, step⟩ := ran step
    obtain ⟨_, _, step⟩ := ran step
    obtain ⟨_, _, step⟩ := ran step
    obtain ⟨_, _, step⟩ := ran step
    cases same step
    obtain ⟨tracks, leaves, next⟩ := h.window.again room finite issued
    exact ⟨⟨tracks, ⟨h.capacity.pos, h.capacity.minimum, h.capacity.current⟩, h.room, next ▸ h.sent, h.packets⟩,
      ⟨leaves, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end DispatchProof.Window
