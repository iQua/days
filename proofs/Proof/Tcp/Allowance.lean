import Proof.Tcp.Action
import Proof.Tcp.Window

/-! The window limit in byte units. CUBIC agrees with the event log's
fixed-point conversion, including the clamped 128-bit product. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost
open LeanGuard.Days.TcpEventLog (scaledToBytes)

set_option maxHeartbeats 700000

def cubic : Control → Bool
  | .reno _ => false
  | .cubic _ => true
  | .dctcp _ => false

def window : Control → ℕ
  | .reno r => r.cwnd
  | .cubic c => TcpSpec.sat (c.cwnd * c.smss / TcpSpec.seg)
  | .dctcp s => s.reno.cwnd

def recovery (s : Sender) : Bool := decide ((controlOf s.control).phase = .recovery)

def left (s : Sender) : ℕ := s.total_bytes.val - s.next_sequence.val

def room (s : Sender) : ℕ := window (controlOf s.control) - s.bytes_in_flight.val

def nextSize (s : Sender) : ℕ :=
  amount (cubic (controlOf s.control)) s.mss_bytes.val (left s) (room s)

def sizes (s : Sender) : List ℕ :=
  lengths (cubic (controlOf s.control)) (recovery s) s.mss_bytes.val (left s) (room s)

theorem scaled (w m : U64) (hm : 0 < m.val) :
    ∃ n, tcp.scaled_to_bytes_const w m = ok n ∧ n.val = scaledToBytes w.val m.val := by
  have hw := fits w
  have cap := fits m
  obtain ⟨p, hp, pv⟩ := Protocols.success (U128.mul_spec (x := UScalar.cast .U128 w)
    (y := UScalar.cast .U128 m) (by
      rw [cast128, cast128, U128.max_eq]
      exact le_trans (Nat.mul_le_mul hw cap) (by unfold word TcpStream.word; norm_num)))
  obtain ⟨q, hq, qv⟩ := Protocols.success
    (U128.div_spec p (y := UScalar.cast .U128 tcp.CUBIC_WINDOW_SCALE) (by
      rw [cast128, scale_val]; unfold TcpSpec.seg; norm_num))
  rw [pv, cast128, cast128, cast128, scale_val] at qv
  have maxVal : (UScalar.cast .U128 core.num.U64.MAX).val = word := by rw [cast128, u64_max_val]; rfl
  have out : scaledToBytes w.val m.val = min q.val word := by rw [qv]; rfl
  simp only [tcp.scaled_to_bytes_const, lift, bind_ok, nonzero_eq m hm, hp, hq, out,
    gt_iff_lt, UScalar.lt_equiv, maxVal]
  split
  · exact ⟨_, rfl, by rw [u64_max_val, min_eq_right (by omega)]; rfl⟩
  · exact ⟨_, rfl, by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
        simp only [UScalarTy.U64_numBits_eq]
        unfold word TcpStream.word at *
        omega), min_eq_left (by omega)]⟩

theorem cwnd (s : Sender) (v : Valid s) :
    ∃ w, s.control.cwnd_bytes s.mss_bytes = ok w ∧ w.val = window (controlOf s.control) := by
  have m := v.control.2.1
  cases e : s.control with
  | Reno r => exact ⟨_, rfl, rfl⟩
  | Dctcp r _ => exact ⟨_, rfl, rfl⟩
  | Cubic c =>
    rw [e] at m
    have pos : 0 < c.mss_bytes.val := by
      change c.mss_bytes.val = s.mss_bytes.val at m
      rw [m]; exact v.mss
    exact scaled c.cwnd_scaled c.mss_bytes pos

theorem is_cubic (c : Controller) :
    (match c with
     | .Cubic _ => ok true
     | _ => ok false) = ok (cubic (controlOf c)) := by cases c <;> rfl

theorem allowance (s : Sender) (v : Valid s) :
    ∃ n, scalar.tcp.allowance s = ok n ∧ n.val = nextSize s := by
  obtain ⟨w, get, val⟩ := cwnd s v
  obtain ⟨l, sub, lv, _⟩ := Protocols.success
    (U64.sub_spec (x := s.total_bytes) (y := s.next_sequence) v.sent)
  have rv : (core.num.U64.saturating_sub w s.bytes_in_flight).val = room s := by
    rw [sat_sub_val, val]; rfl
  simp only [scalar.tcp.allowance, get, lift, bind_ok, UScalar.eq_equiv, zero_val,
    ge_iff_le, UScalar.le_equiv, sub, gt_iff_lt, UScalar.lt_equiv, core.cmp.impls.OrdU64.min_val, rv, lv]
  by_cases z : room s = 0
  · exact ⟨0#u64, by simp [z], by simp [nextSize, amount, z]⟩
  by_cases lz : s.total_bytes.val ≤ s.next_sequence.val
  · exact ⟨0#u64, by simp [z, lz], by simp [nextSize, amount, left, Nat.sub_eq_zero_of_le lz]⟩
  simp only [z, lz, ↓reduceIte, nextSize, left, amount]
  split
  · rename_i small
    cases s.control <;>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, cubic, controlOf, true_and, false_and,
        small] <;> exact ⟨_, rfl, by simp only [zero_val, core.cmp.impls.OrdU64.min_val, rv, lv]⟩
  · rename_i big
    simp only [big, and_false, ↓reduceIte]
    exact ⟨_, rfl, by rw [core.cmp.impls.OrdU64.min_val, rv, core.cmp.impls.OrdU64.min_val, lv]⟩

end TcpProof.Host
