import Proof.Tcp.Credit
import Proof.Tcp.RenoLoss

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

/-- Only a full ACK in fast recovery reads the lower bound. -/
def RenoExit (s : TcpReno) (ack : U64) : Prop :=
  s.phase = .FastRecovery → fullAck (reno s) ack.val = true →
    s.mss_bytes.val ≤ s.ssthresh_bytes.val

theorem reno_new_ack_iff (r : Row) (s : TcpReno) (n t sample flight ack : U64) :
    ∃ x, (TcpCongestionControl.Reno s).on_new_ack n t sample flight ack = ok (.Reno x) ∧
      x.mss_bytes = s.mss_bytes ∧ (RenoBound s → RenoBound x) ∧
      (Total.renoExpected (newRow r (.Reno s) n t sample flight ack) = .ok (reno x) ↔
        RenoExit s ack) := by
  cases hp : s.phase with
  | SlowStart =>
    let d := core.cmp.impls.OrdU64.min s.mss_bytes n
    let w := core.num.U64.saturating_add s.cwnd_bytes d
    have value : w.val = saturatingAdd s.cwnd_bytes.val (min s.mss_bytes.val n.val) := by
      unfold w d
      rw [sat_add, core.cmp.impls.OrdU64.min_val]
    by_cases grown : w.val ≥ s.ssthresh_bytes.val
    · let next := {s with
        cwnd_bytes := s.ssthresh_bytes, phase := TcpPhase.CongestionAvoidance,
        duplicate_acks := 0#u64, ca_credit := 0#u64}
      have run : s.on_new_ack n ack = ok next := by
        simp only [TcpReno.on_new_ack, hp, lift, bind_ok, ge_iff_le, UScalar.le_equiv]
        exact ite_eq_left grown
      refine ⟨_, reno_dispatch s next n t sample flight ack run, rfl, fun _ h => by contradiction, ?_⟩
      rw [value] at grown
      simp only [Total.renoExpected, newRow, requireSome, pure_bind, mss, view, reno, hp,
        phase, onProgress, next, advanced_val, RenoExit, ite_eq_left grown]
      exact ⟨fun _ h => by contradiction, fun _ => rfl⟩
    · let next := {s with cwnd_bytes := w, duplicate_acks := 0#u64}
      have run : s.on_new_ack n ack = ok next := by
        simp only [TcpReno.on_new_ack, hp, lift, bind_ok, ge_iff_le, UScalar.le_equiv]
        rw [ite_eq_right (show ¬s.ssthresh_bytes.val ≤ w.val from grown)]
        simp only [next, hp]
        rfl
      refine ⟨_, reno_dispatch s next n t sample flight ack run, rfl, fun h => h, ?_⟩
      rw [value] at grown
      simp only [Total.renoExpected, newRow, requireSome, pure_bind, mss, view, reno, hp,
        phase, onProgress, next, advanced_val, RenoExit, ite_eq_right grown, value]
      exact ⟨fun _ h => by contradiction, fun _ => rfl⟩
  | CongestionAvoidance =>
    obtain ⟨x, y, loop, same, _⟩ :=
      credit_refines s.mss_bytes s.cwnd_bytes (core.num.U64.saturating_add s.ca_credit n)
    rw [sat_add] at same
    let next := {s with cwnd_bytes := x, duplicate_acks := 0#u64, ca_credit := y}
    have run : s.on_new_ack n ack = ok next := by
      simp only [TcpReno.on_new_ack, hp, lift, bind_ok, loop, next]
      rfl
    refine ⟨_, reno_dispatch s next n t sample flight ack run, rfl, fun h => h, ?_⟩
    simp only [Total.renoExpected, newRow, requireSome, pure_bind, mss, view, reno, hp,
      phase, onProgress, next, advanced_val, RenoExit, same]
    exact ⟨fun _ h => by contradiction, fun _ => rfl⟩
  | FastRecovery =>
    have full := completes s.recovery_high_sequence ack (reno s) rfl
    by_cases done : fullAck (reno s) ack.val = true
    · have both := Bool.and_eq_true_iff.mp (full.symm.trans done)
      let next := {s with
        cwnd_bytes := core.cmp.impls.OrdU64.max s.ssthresh_bytes s.mss_bytes,
        phase := TcpPhase.CongestionAvoidance, duplicate_acks := 0#u64, ca_credit := 0#u64}
      have run : s.on_new_ack n ack = ok next := by
        simp only [TcpReno.on_new_ack, hp, both.1, ite_true, ite_eq_left (of_decide_eq_true both.2),
          TcpReno.on_recovery_exit, lift, bind_ok]
        rfl
      refine ⟨_, reno_dispatch s next n t sample flight ack run, rfl, fun _ h => by contradiction, ?_⟩
      simp only [Total.renoExpected, newRow, requireSome, pure_bind, mss, view, RenoExit, done,
        ite_true, hp, forall_const]
      simp only [reno, hp, phase, onProgress, next, advanced_val, core.cmp.impls.OrdU64.max_val]
      constructor
      · intro same
        have eq := congrArg Snapshot.cwndBytes (Except.ok.inj same)
        dsimp only at eq
        omega
      · intro enough
        rw [max_eq_left enough]
        rfl
    · obtain ⟨w, hw, wv⟩ := partial_window_refines s.cwnd_bytes n s.mss_bytes
      let next := {s with cwnd_bytes := w, duplicate_acks := 0#u64}
      have run : s.on_new_ack n ack = ok next := by
        simp only [full, Bool.and_eq_true, decide_eq_true_eq] at done
        simp only [TcpReno.on_new_ack, hp, hw, next, bind_ok]
        split_ifs <;> first | rfl | exact absurd ⟨by assumption, by assumption⟩ done
      refine ⟨_, reno_dispatch s next n t sample flight ack run, rfl, fun h => h, ?_⟩
      simp only [Total.renoExpected, newRow, requireSome, pure_bind, mss, view, RenoExit, done]
      simp only [reno, hp, phase, onProgress, next, advanced_val, wv]
      exact ⟨fun _ _ h => by contradiction, fun _ => rfl⟩

theorem reno_new_ack (r : Row) (s : TcpReno) (n t sample flight ack : U64)
    (h : RenoExit s ack) (original : s.phase ≠ .CongestionAvoidance) :
    ∃ x, (TcpCongestionControl.Reno s).on_new_ack n t sample flight ack = ok (.Reno x) ∧
      x.mss_bytes = s.mss_bytes ∧ (RenoBound s → RenoBound x) ∧
      renoExpected (newRow r (.Reno s) n t sample flight ack) = .ok (reno x) := by
  obtain ⟨x, run, m, bound, iff⟩ := reno_new_ack_iff r s n t sample flight ack
  refine ⟨x, run, m, bound, ?_⟩
  rw [original_eq _ (.inr ?_)]
  · exact iff.mpr h
  · change phase s.phase ≠ .congestionAvoidance
    cases hp : s.phase <;> simp_all [phase]

end TcpProof
