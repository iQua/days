import Proof.Hpcc.SenderReply
import Proof.Hpcc.Admit

/-!
# The start state of an HPCC sender is valid

The validator admits an image only if `validate_config` and `validate_generator_state` return no
error for each HPCC sender. These two results give `SenderHolds`, which every shipped step then keeps
(`pace_spec`, `gate_spec`, `feedback_spec`, `restart_spec`, `timeout_spec`, `start_spec`).
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime
open HpccSpec (Flow Sender Pacer Status)
open Run

namespace Run

/-- A check of the validator that found nothing. -/
theorem passed {α : Type} {c : Prop} [Decidable c] {m : α} {rest : Result (Option α)}
    (run : (if c then ok (some m) else rest) = ok none) : ¬ c ∧ rest = ok none := by
  by_cases h : c
  · rw [ite_eq_left h] at run; cases same run
  · rw [ite_eq_right h] at run; exact ⟨h, run⟩

/-- A check that has to be true. -/
theorem demanded {α : Type} {c : Prop} [Decidable c] {m : α} {rest : Result (Option α)}
    (run : (if c then rest else ok (some m)) = ok none) : c ∧ rest = ok none := by
  by_cases h : c
  · rw [ite_eq_left h] at run; exact ⟨h, run⟩
  · rw [ite_eq_right h] at run; cases same run

theorem status_same {a b : image.GeneratorStatus} {m : Str} {rest : Result (Option Str)}
    (run : (do
      let c ← core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus a b
      if c = true then ok (some m) else rest) = ok none) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, image.GeneratorStatus.read_discriminant] at run

end Run

/-- The flags: a sender is not both scheduled and waiting, and stores no old timeout. A waiting one is `Blocked`. -/
theorem flags_props {g q} {history} (run : validate.hpcc.validate_generator_flags g q = ok none) :
    (q.pacer_armed = true → q.window_parked = false) ∧
      ((senderOf g q history).deadline = none → q.rto_deadline_ns.val = 0) ∧
      (q.window_parked = true → q.next_psn.val < q.pacer.total_bytes.val ∧
        q.snd_una.val < q.pacer.total_bytes.val ∧ g.next_emission.status = .Blocked) := by
  have old (run : (if q.rto_ns = 0#u64 then
        if (q.rto_deadline_ns != 0#u64) = true then ok (some (toStr "HPCC rto_deadline_ns must be zero when rto_ns is zero"))
        else if (q.rto_ns != 0#u64) = true then
          if q.snd_una ≥ g.bytes_emitted then
            if (q.rto_deadline_ns != 0#u64) = true then
              ok (some (toStr "HPCC rto_deadline_ns must be zero when no bytes are outstanding"))
            else ok none
          else ok none
        else ok none
      else if (q.rto_ns != 0#u64) = true then
          if q.snd_una ≥ g.bytes_emitted then
            if (q.rto_deadline_ns != 0#u64) = true then
              ok (some (toStr "HPCC rto_deadline_ns must be zero when no bytes are outstanding"))
            else ok none
          else ok none
        else ok none) = ok none) :
      (senderOf g q history).deadline = none → q.rto_deadline_ns.val = 0 := by
    intro none'
    have none' : ¬ (q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val) := by
      intro h; simp only [senderOf] at none'; rw [ite_eq_left h] at none'; cases none'
    have zero : ¬ (q.rto_deadline_ns != 0#u64) = true → q.rto_deadline_ns.val = 0 := by
      intro h; simpa [bne_iff_ne, UScalar.eq_equiv] using h
    by_cases r : q.rto_ns = 0#u64
    · rw [ite_eq_left r] at run; exact zero (passed run).1
    · rw [ite_eq_right r] at run
      have r' : (q.rto_ns != 0#u64) = true := by simpa [bne_iff_ne] using r
      rw [ite_eq_left r'] at run
      have r'' : q.rto_ns.val ≠ 0 := fun e => r (UScalar.eq_of_val_eq e)
      have out : q.snd_una ≥ g.bytes_emitted := (UScalar.le_equiv _ _).mpr (by
        by_contra h; exact none' ⟨r'', by omega⟩)
      rw [ite_eq_left out] at run; exact zero (passed run).1
  unfold validate.hpcc.validate_generator_flags at run
  cases a : q.pacer_armed <;> cases w : q.window_parked <;> rw [a, w] at run <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] at run
  · exact ⟨fun _ => rfl, old run, fun h => by cases h⟩
  · have blocked := status_same run
    obtain ⟨b, _, run⟩ := bound run
    obtain ⟨_, run⟩ := passed run
    by_cases h1 : q.next_psn ≥ q.pacer.total_bytes
    · rw [ite_eq_left h1] at run; cases same run
    rw [ite_eq_right h1] at run
    by_cases h2 : q.snd_una ≥ q.pacer.total_bytes
    · rw [ite_eq_left h2] at run; cases same run
    rw [ite_eq_right h2] at run
    have h1 := mt (UScalar.le_equiv _ _).mpr h1
    have h2 := mt (UScalar.le_equiv _ _).mpr h2
    exact ⟨fun h => (by cases h), old run, fun _ => ⟨by omega, by omega, blocked⟩⟩
  · exact ⟨fun _ => rfl, old run, fun h => by cases h⟩
  · cases same run

/-- The status of an admitted sender is the one that the specification reports. -/
theorem status_props {g q} {history} (hf : (flowOf q).Valid) (rate : 0 < q.current_rate_bps.val)
    (run : validate.hpcc.validate_generator_status g q = ok none) :
    validate.hpcc.validate_generator_flags g q = ok none ∧
      statusOf g.next_emission.status = (senderOf g q history).status (flowOf q) := by
  unfold validate.hpcc.validate_generator_status at run
  obtain ⟨o, flags, run⟩ := bound run
  cases o with
  | some m => cases same run
  | none =>
  refine ⟨flags, ?_⟩
  obtain ⟨b, _, run⟩ := bound run
  obtain ⟨_, run⟩ := passed run
  unfold Sender.status
  by_cases fin : q.snd_una ≥ q.pacer.total_bytes
  · rw [ite_eq_left fin] at run
    rw [ite_eq_left (by exact (UScalar.le_equiv _ _).mp fin), status_same run]; rfl
  · rw [ite_eq_right fin] at run
    rw [ite_eq_right (by exact mt (UScalar.le_equiv _ _).mpr fin)]
    obtain ⟨one, _, waits⟩ := flags_props (history := history) flags
    cases a : q.pacer_armed
    · rw [a] at run
      simp only [Bool.false_eq_true, ite_false] at run
      cases st : g.next_emission.status <;> rw [st] at run <;> simp only at run
      · cases same run
      · cases w : q.window_parked <;> simp [senderOf, pacerOf, a, w, st, statusOf]
      · cases same run
      · cases w : q.window_parked
        · simp [senderOf, pacerOf, a, w, st, statusOf]
        · exact absurd (waits w).2.2 (by rw [st]; exact fun e => by cases e)
    · rw [a] at run
      simp only [ite_true] at run
      obtain ⟨st, ready, run⟩ := bound run
      have eq := status_same run
      have p : (senderOf g q history).pacer = .armed g.next_emission.departure_time_ns.val := by
        simp [senderOf, pacerOf, a]
      rw [eq, p]
      exact armed_ready history hf rate ready

/-- **The start state is valid**, for each sender that the validator accepts. -/
theorem admitted {g q} {hops : Usize} {path rto ackEvery : U64} {history : Slice hpcc.HpccHistoryEntry}
    (config : validate.hpcc.validate_config q.config path q.pacer.mtu_bytes q.pacer.total_bytes rto ackEvery
      q.pacer.pacing_interval_ns q.int_wire_bytes = ok none)
    (state : validate.hpcc.validate_generator_state g q hops history = ok none) :
    SenderHolds hops.val g q history.val := by
  obtain ⟨_, control, wire, mtu, _, total, ⟨w, data, interval⟩, _⟩ := validate_config_props _ _ _ _ _ _ _ _ config
  have hf : (flowOf q).Valid := by
    refine ⟨control, mtu, total, ?_, ?_⟩
    · unfold HpccSpec.pacingIntervalNs at interval
      split at interval
      · cases interval
      · simp only at interval
        split at interval
        · have e := Option.some.inj interval
          show 0 < q.pacer.pacing_interval_ns.val
          rw [← e]
          have : 0 < w * HpccSpec.bitsPerByteNs := Nat.mul_pos (by omega) (by decide)
          exact Nat.div_pos (by omega) (by omega)
        · cases interval
    · unfold HpccSpec.dataWireBytes at data
      rw [wire] at data
      simp only [Option.bind_eq_bind, Option.bind_some] at data
      split at data
      · assumption
      · cases data
  obtain ⟨sent, una, next, order, outstanding, unacknowledged, controller, _, token⟩ :=
    validate_generator_state_sound g q hops history control mtu state
  have status : validate.hpcc.validate_generator_status g q = ok none := by
    unfold validate.hpcc.validate_generator_state at state
    obtain ⟨o, _, state⟩ := bound state
    cases o with
    | some m => cases same state
    | none =>
      obtain ⟨c, _, state⟩ := bound state
      obtain ⟨b, _, state⟩ := bound state
      exact (demanded state).2
  have rate : 0 < q.current_rate_bps.val := by
    simp only [HpccSpec.validState, Bool.and_eq_true, beq_iff_eq] at controller
    have low := (HpccSpec.rateFromWindow_bounds control q.window_bytes.val).1
    simp only [HpccSpec.validConfig, Bool.and_eq_true, decide_eq_true_eq] at control
    have same : q.current_rate_bps.val = HpccSpec.rateFromWindow (cfgOf q.config) q.window_bytes.val := by
      first | exact controller.1.2 | exact controller.2 | simp_all [stateOf]
    omega
  obtain ⟨flags, status⟩ := status_props (history := history.val) hf rate status
  obtain ⟨one, quiet, parked⟩ := flags_props (history := history.val) flags
  refine ⟨hf, ⟨controller, una, sent, order, next, fun p => ?_, fun t p => ?_, ?_⟩, status, one, quiet, outstanding,
    unacknowledged, token⟩
  · refine (parked ?_).1
    have p : pacerOf g.next_emission.status g.next_emission.departure_time_ns q = .held := p
    unfold pacerOf at p
    cases w : q.window_parked
    · cases a : q.pacer_armed <;> cases st : g.next_emission.status <;> simp [a, w, st] at p
    · rfl
  · by_contra fin
    unfold Sender.status at status
    rw [ite_eq_left (by omega)] at status
    have p : pacerOf g.next_emission.status g.next_emission.departure_time_ns q = .stopped t := p
    unfold pacerOf at p
    cases st : g.next_emission.status <;> rw [st] at status <;> try cases status
    cases a : q.pacer_armed <;> cases w : q.window_parked <;> simp [a, w, st] at p
  · simp only [senderOf]
    split
    · rename_i h; exact iff_of_true rfl h
    · rename_i h; exact iff_of_false (by simp) h

/-- The counters of an admitted sender are packet boundaries. The validator does not check
`behind`. It holds in every compiled image, where both numbers are zero. -/
theorem admitted_whole {g q} {hops : Usize} {history : Slice hpcc.HpccHistoryEntry} (mtu : 0 < q.pacer.mtu_bytes.val)
    (state : validate.hpcc.validate_generator_state g q hops history = ok none)
    (behind : q.next_psn.val ≤ g.bytes_emitted.val) : (senderOf g q history.val).Whole (flowOf q) := by
  unfold validate.hpcc.validate_generator_state at state
  obtain ⟨o, run, state⟩ := bound state
  cases o with
  | some m => cases same state
  | none =>
  clear state
  unfold validate.hpcc.validate_generator_counters at run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  obtain ⟨_, run⟩ := passed run
  have edge {x : U64} {b} (run : validate.hpcc.is_mtu_aligned x q.pacer.total_bytes q.pacer.mtu_bytes = ok b)
      (yes : b = true) : (flowOf q).edge x.val := by
    intro lt
    unfold validate.hpcc.is_mtu_aligned at run
    rw [ite_eq_left ((UScalar.lt_equiv _ _).mpr lt)] at run
    obtain ⟨r, rem, value⟩ := u64_rem x q.pacer.mtu_bytes (by omega)
    rw [rem, bind_ok] at run
    have := same run
    rw [yes] at this
    have zero : r = 0#u64 := by simpa using this
    show x.val % q.pacer.mtu_bytes.val = 0
    rw [← value, zero]; rfl
  obtain ⟨b1, a1, run⟩ := bound run
  obtain ⟨h1, run⟩ := demanded run
  obtain ⟨b2, a2, run⟩ := bound run
  obtain ⟨h2, run⟩ := demanded run
  obtain ⟨b3, a3, run⟩ := bound run
  obtain ⟨h3, run⟩ := demanded run
  obtain ⟨n, count, run⟩ := bound run
  obtain ⟨h4, _⟩ := passed run
  obtain ⟨n', count', value⟩ := u64_div_ceil g.bytes_emitted q.pacer.mtu_bytes mtu
  have h4 : g.packets_emitted = n := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using h4)
  exact ⟨edge a1 h1, edge a2 h2, edge a3 h3, behind, by
    show g.packets_emitted.val = _
    rw [h4, same (count.symm.trans count'), value]; rfl⟩

end HpccProof
