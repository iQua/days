import Proof.Tcp.Dispatch
import Proof.Tcp.CubicMath

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

/-- The checker may test the candidate K before producing its expected state.
    Success determines that state uniquely. The right K suffices for success. -/
structure Predicts (r : Row) (read : Except String Snapshot) (out : Snapshot) : Prop where
  sound : ∀ y, read = .ok y → y = out
  complete : r.after.kNs = out.kNs → read = .ok out

theorem predict_pure (r : Row) (s : Snapshot) : Predicts r (pure s) s :=
  ⟨fun _ h => (Except.ok.inj h).symm, fun _ => rfl⟩

theorem Predicts.check {r : Row} {read : Except String Snapshot} {out : Snapshot}
    (h : Predicts r read out) (f : Snapshot → Snapshot) (hk : (f out).kNs = out.kNs)
    (msg : String) :
    ((do
      let y ← read
      require r.srcLine (r.after = f y) msg) = .ok () ↔ r.after = f out) := by
  constructor
  · intro success
    cases run : read with
    | error e => rw [run] at success; contradiction
    | ok y =>
      rw [run] at success
      have ok : require r.srcLine (r.after = f y) msg = .ok () := success
      rw [h.sound y run] at ok
      exact of_decide_eq_true ((RoceProof.require_last_iff ..).mp ok)
  · intro same
    rw [h.complete ((congrArg Snapshot.kNs same).trans hk)]
    exact (RoceProof.require_last_iff ..).mpr (decide_eq_true same)

/-- The outer dispatch adjusts the high sequence after the private method. -/
def project (s : TcpCubic) (ack : U64) : Snapshot :=
  cubic {s with recovery_high_sequence := advanced s.recovery_high_sequence ack}

def prior (old window : U64) : U64 := if old = 0#u64 then window else old

theorem prior_val (old window : U64) :
    (prior old window).val = if old.val = 0 then window.val else old.val := by
  simp only [prior, UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  split <;> rfl

private theorem predict_epoch (r : Row) (s : Snapshot) (k : Nat)
    (hk : IsFloor (((if s.wMaxScaled = 0 then s.cwndScaled else s.wMaxScaled) -
      s.cwndScaled) * divisor) k) :
    Predicts r (startCubicEpoch r s)
      {s with
        phase := .congestionAvoidance, epochStartNs := encodedEpoch r.timeNs,
        wMaxScaled := if s.wMaxScaled = 0 then s.cwndScaled else s.wMaxScaled,
        wLastMaxScaled := if s.wLastMaxScaled = 0 then s.cwndScaled else s.wLastMaxScaled,
        caCredit := s.cwndScaled, kNs := k} := by
  unfold startCubicEpoch
  constructor
  · intro y run
    simp only [RoceProof.require_iff, Bool.and_eq_true, decide_eq_true_eq] at run
    have eq := floor_unique (x := r.after.kNs) run.1 hk
    have e := run.2
    rw [eq] at e
    exact (Except.ok.inj e).symm
  · intro same
    change r.after.kNs = k at same
    simp only [RoceProof.require_iff, Bool.and_eq_true, decide_eq_true_eq, same]
    exact ⟨hk, rfl⟩

theorem epoch_refines (s : TcpCubic) (now ack : U64)
    (peak : s.w_max_scaled.val ≤ maxCubicWindow)
    (ca : s.phase = .CongestionAvoidance) :
    ∃ x, s.start_epoch now = ok x ∧ x.cwnd_scaled = s.cwnd_scaled ∧
      x.mss_bytes = s.mss_bytes ∧ x.ssthresh_scaled = s.ssthresh_scaled ∧
      ∀ r : Row, r.timeNs = now.val →
        Predicts r (startCubicEpoch r (project s ack)) (project x ack) := by
  let w := prior s.w_max_scaled s.cwnd_scaled
  let last := prior s.w_last_max_scaled s.cwnd_scaled
  let gap := core.num.U64.saturating_sub w s.cwnd_scaled
  have gv : gap.val = w.val - s.cwnd_scaled.val := sat_sub _ _
  have cap : gap.val ≤ maxCubicWindow := by
    rw [gv, show w = prior _ _ from rfl, prior_val]
    split <;> omega
  obtain ⟨k, run, floor⟩ := k_refines gap (k_window_bound _ cap)
  let x := {s with
    w_max_scaled := w, w_last_max_scaled := last, w_est_scaled := s.cwnd_scaled,
    epoch_start_ns := now, k_ns := k}
  refine ⟨x, ?_, rfl, rfl, rfl, ?_⟩
  · have pick (a : U64) : (if a = 0#u64 then ok s.cwnd_scaled else ok a) =
        ok (prior a s.cwnd_scaled) := by unfold prior; split <;> rfl
    dsimp only [w, gap] at run
    simp only [TcpCubic.start_epoch, pick, lift, bind_ok, run]
    rfl
  · intro r atTime
    rw [gv] at floor
    unfold w at floor
    rw [prior_val] at floor
    have h := predict_epoch r (project s ack) k.val floor
    simp only [project, cubic, x, w, last, atTime, prior_val, ca, phase] at h ⊢
    exact h

end TcpProof
