import Proof.FlowLimit.Completion
import Proof.Rate.Reference

namespace FlowLimitProof
open Aeneas.Std Result RustFlowLimit RateProof
open LeanGuard.Days.Semantics.Rate LeanGuard.Days.MechanismEventLog.RateLog

def post (w : Row) : State :=
  { rowState w with emittedBytes := w.afterBytesEmitted, creditQuanta := w.afterCreditQuanta }

theorem link_state (a b : Row) (h : linked a b) : post a = rowState b := by
  simp only [linked, sameConfig, continuous, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [post, rowState, State.mk.injEq]
  grind

theorem finished_iff (s : State) (p now stop : Nat) :
    (tick s p now stop).nextStatus = .finished ↔ s.totalBytes ≤ (tick s p now stop).state.emittedBytes := by
  unfold tick
  dsimp only
  split_ifs <;> simp_all

theorem checked_effect (w : Row) (h : checkRow w = .ok ()) :
    validInput w ∧
    (∀ now stop, (tick (rowState w) w.currentPacketSizeBytes now stop).state = post w) ∧
    (w.afterStatus = .finished ↔ w.totalBytes ≤ w.afterBytesEmitted) := by
  obtain ⟨valid, _, _, bytes, balance, _, status⟩ := (reference_iff w).mp h
  refine ⟨valid, ?_, ?_⟩
  · intro now stop
    unfold post
    rw [bytes, balance, tick_state, tick_state]
    split <;> rfl
  · rw [status, bytes]
    exact finished_iff ..

theorem accepted_prefix (w : Row) (ws : List Row)
    (steps : ∀ a ∈ w :: ws, checkRow a = .ok ()) (chain : (w :: ws).IsChain linked) (now : Nat) :
    let last := ws.getLastD w
    run (rowState w) now ws.length = rowState last ∧
    run (rowState w) now (ws.length + 1) = post last ∧
    w.totalBytes = last.totalBytes := by
  induction ws generalizing w now with
  | nil =>
    have ⟨valid, step, _⟩ := checked_effect w (steps _ (List.mem_cons_self ..))
    obtain ⟨_, _, _, _, _, _, _, live, _, packet⟩ := valid
    refine ⟨rfl, ?_, rfl⟩
    rw [List.length_nil, run, ite_eq_right
      (show ¬(rowState w).totalBytes ≤ (rowState w).emittedBytes from Nat.not_le_of_lt live)]
    dsimp only
    rw [show min (rowState w).packetSizeBytes ((rowState w).totalBytes - (rowState w).emittedBytes)
        = w.currentPacketSizeBytes from packet.symm, step, run]
    rfl
  | cons x xs ih =>
    obtain ⟨edge, rest⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨one, more⟩ := List.forall_mem_cons.mp steps
    have ⟨valid, step, _⟩ := checked_effect w one
    obtain ⟨_, _, _, _, _, _, _, live, _, packet⟩ := valid
    have last := link_state w x edge
    have eq : w.totalBytes = x.totalBytes := congrArg State.totalBytes last
    have next := ih x more rest (now + (rowState w).pacingIntervalNs)
    dsimp only at next ⊢
    rw [List.getLastD_cons, List.length_cons, run, ite_eq_right
      (show ¬(rowState w).totalBytes ≤ (rowState w).emittedBytes from Nat.not_le_of_lt live)]
    conv => lhs; lhs; dsimp only
    have p : min (rowState w).packetSizeBytes ((rowState w).totalBytes - (rowState w).emittedBytes)
        = w.currentPacketSizeBytes := packet.symm
    rw [p, step, last]
    refine ⟨next.1, ?_, eq.trans next.2.2⟩
    rw [run, ite_eq_right
      (show ¬(rowState w).totalBytes ≤ (rowState w).emittedBytes from Nat.not_le_of_lt live)]
    dsimp only
    rw [p, step, last]
    exact next.2.1

theorem accepted_count (g : validate.StagedGenerator) (r : image.RateGenerator)
    (mode : selected g r) (rows : List Row) (accepted : checkRows rows = .ok ())
    (id : Nat × Nat) (w : Row) (ws : List Row)
    (picked : (sortedRows rows).filter (belongs id) = w :: ws)
    (same : state g r = rowState w) :
    ∃ t, validate.remaining_rate_pacing_ticks g = ok (.Ok t) ∧
      ws.length + 1 ≤ t ∧
      ((ws.getLastD w).afterStatus = .finished ↔ t = ws.length + 1) := by
  obtain ⟨_, paths, checked⟩ := (check_iff rows).mp accepted
  have chain := paths id
  rw [picked] at chain
  have steps : ∀ a ∈ w :: ws, checkRow a = .ok () := by
    rw [← picked]
    exact fun a mem => checked a (List.mem_filter.mp mem).1
  obtain ⟨valid, _⟩ := checked_effect w (steps w (List.mem_cons_self ..))
  obtain ⟨_, interval, width, _, rate, _, _, live, _⟩ := valid
  have count_ok : (state g r).emittedBytes ≤ (state g r).totalBytes := by
    rw [same]
    exact Nat.le_of_lt live
  have width_ok : 0 < (state g r).packetSizeBytes := by rw [same]; exact width
  have enough : canPay (state g r) := by
    rw [same]
    exact Or.inl (Nat.mul_pos rate interval)
  obtain ⟨t, found, exact_time⟩ := exact_ticks g r mode count_ok width_ok enough
  rw [same] at exact_time
  obtain ⟨before, after, total⟩ := accepted_prefix w ws steps chain 0
  have last := checked_effect (ws.getLastD w)
    (steps _ List.getLastD_mem_cons)
  obtain ⟨⟨_, _, _, _, _, _, _, short, _⟩, _, finished⟩ := last
  have early := exact_time 0 ws.length
  have final := exact_time 0 (ws.length + 1)
  rw [before] at early
  rw [after] at final
  change w.totalBytes ≤ (ws.getLastD w).beforeBytesEmitted ↔ _ at early
  change w.totalBytes ≤ (ws.getLastD w).afterBytesEmitted ↔ _ at final
  rw [total] at early final
  have bound := Nat.lt_of_not_ge (mt early.mpr (Nat.not_le_of_lt short))
  exact ⟨t, found, bound, finished.trans (final.trans
    ⟨fun le => Nat.le_antisymm le bound, fun h => h.le⟩)⟩

end FlowLimitProof
