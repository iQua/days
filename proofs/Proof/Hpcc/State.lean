import Proof.Card.Status
import Proof.Hpcc.Admit
import Proof.Hpcc.Stands
import Proof.Source.Admit

/-!
# An HPCC sender in the first state of a run

The validator accepts an image only if `validate_config`, `validate_generator_state` and `card::status` find nothing wrong with each
HPCC sender. **`first_stands`**: then `Stands` holds of the sender.

**`release_refines`** is for a sender of a collective stage that has not started. The validator asks that it has sent nothing and that
it has no tick (`Fresh`). It stands once the stage starts.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open CardProof (ran same Kept needOf pacerOf statusOf)
open HpccSpec (Flow Sender)

variable {g g' : FlowGeneratorState} {q : hpcc.HpccGenerator}

/-- A check of the validator that found nothing. -/
theorem rejectS {α : Type} {p : Prop} [Decidable p] {m : α} {rest : Result (Option α)} :
    (if p then ok (some m) else rest) = ok none ↔ ¬p ∧ rest = ok none := by
  by_cases h : p <;> simp [h]

/-- A check that has to be true. -/
theorem demandS {α : Type} {p : Prop} [Decidable p] {m : α} {rest : Result (Option α)} :
    (if p then rest else ok (some m)) = ok none ↔ p ∧ rest = ok none := by
  by_cases h : p <;> simp [h]

theorem aligned_spec {x : U64} (mtu : 0 < q.pacer.mtu_bytes.val)
    (run : hpcc.is_mtu_aligned x q.pacer.total_bytes q.pacer.mtu_bytes = ok true) : (flowOf q).edge x.val := by
  intro less
  unfold hpcc.is_mtu_aligned at run
  rw [ite_eq_left (show x < q.pacer.total_bytes from less)] at run
  obtain ⟨r, rem, value⟩ := u64_rem x q.pacer.mtu_bytes (by omega)
  rw [rem, bind_ok] at run
  have zero : r = 0#u64 := by simpa using same run
  change x.val % q.pacer.mtu_bytes.val = 0
  rw [← value, zero]
  rfl

/-- The positions of a sender, and the outstanding bytes of its generator. -/
structure Counted (g : FlowGeneratorState) (q : hpcc.HpccGenerator) : Prop where
  sent : g.bytes_emitted.val ≤ q.pacer.total_bytes.val
  una : q.snd_una.val ≤ g.bytes_emitted.val
  next : q.next_psn.val ≤ q.pacer.total_bytes.val
  order : q.snd_una.val ≤ q.next_psn.val
  una_edge : (flowOf q).edge q.snd_una.val
  next_edge : (flowOf q).edge q.next_psn.val
  sent_edge : (flowOf q).edge g.bytes_emitted.val
  packets : g.packets_emitted.val = (g.bytes_emitted.val + q.pacer.mtu_bytes.val - 1) / q.pacer.mtu_bytes.val
  outstanding : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - q.snd_una.val
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes

theorem counters_spec (mtu : 0 < q.pacer.mtu_bytes.val) (run : hpcc.validate_generator_counters g q = ok none) : Counted g q := by
  unfold hpcc.validate_generator_counters at run
  simp only [rejectS, gt_iff_lt, UScalar.lt_equiv, not_lt] at run
  obtain ⟨sent, una, next, order, run⟩ := run
  obtain ⟨b1, a1, run⟩ := ran run
  rw [demandS] at run
  obtain ⟨rfl, run⟩ := run
  obtain ⟨b2, a2, run⟩ := ran run
  rw [demandS] at run
  obtain ⟨rfl, run⟩ := run
  obtain ⟨b3, a3, run⟩ := ran run
  rw [demandS] at run
  obtain ⟨rfl, run⟩ := run
  obtain ⟨n, count, run⟩ := ran run
  obtain ⟨n', again, value⟩ := u64_div_ceil g.bytes_emitted q.pacer.mtu_bytes mtu
  obtain rfl := same (count.symm.trans again)
  simp only [rejectS, bne_iff_ne, ne_eq, not_not] at run
  obtain ⟨packets, run⟩ := run
  obtain ⟨left, sub, run⟩ := ran run
  obtain ⟨_, vo⟩ := CardProof.less sub
  simp only [rejectS, bne_iff_ne, ne_eq, not_not, and_true] at run
  exact ⟨sent, una, next, order, aligned_spec mtu a1, aligned_spec mtu a2, aligned_spec mtu a3, by rw [packets, value],
    by rw [run.1, vo], by rw [run.1, run.2]⟩

theorem flags_spec (run : hpcc.validate_generator_flags g q = ok none) : Quiet g q := by
  intro idle
  unfold hpcc.validate_generator_flags at run
  simp only [bne_iff_ne, ne_eq, ite_not, UScalar.eq_equiv, UScalar.le_equiv, ge_iff_le, show (0#u64).val = 0 from rfl] at run
  by_cases off : q.rto_ns.val = 0
  · simp only [off, ite_true, demandS] at run
    exact run.1
  · have done : g.bytes_emitted.val ≤ q.snd_una.val := by
      by_contra more
      exact idle ⟨off, by omega⟩
    simp only [off, done, ite_true, ite_false, demandS] at run
    exact run.1

/-- **What the validator has checked about an HPCC sender**, if its flow crosses `hops` switches. -/
structure Checked (hops : Nat) (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (history : List hpcc.HpccHistoryEntry) : Prop where
  flow : (flowOf q).Valid
  counted : Counted g q
  control : HpccSpec.validState (cfgOf q.config) hops (controlOf q history) = true
  quiet : Quiet g q
  token : g.next_emission.payload = q.pacing_timer_payload

/-- **`validate::hpcc::{validate_config, validate_generator_state}`** -/
theorem state_spec {hops : Usize} {path rto ackEvery : U64} {history : Slice hpcc.HpccHistoryEntry}
    (config : hpcc.validate_config q.config path q.pacer.mtu_bytes q.pacer.total_bytes rto ackEvery q.pacer.pacing_interval_ns
      q.int_wire_bytes = ok none)
    (run : hpcc.validate_generator_state g q hops history = ok none) : Checked hops.val g q history.val := by
  obtain ⟨_, control, wire, mtu, _, total, ⟨w, data, _⟩, _⟩ := validate_config_props _ _ _ _ _ _ _ _ config
  have flow : (flowOf q).Valid := by
    refine ⟨control, mtu, total, ?_⟩
    unfold HpccSpec.dataWireBytes at data
    rw [wire] at data
    simp only [Option.bind_eq_bind, Option.bind_some] at data
    split at data
    · assumption
    · cases data
  unfold hpcc.validate_generator_state at run
  obtain ⟨o, counters, run⟩ := ran run
  cases o with
  | some m => cases same run
  | none =>
  simp only [hpcc.HpccGenerator.control_state, bind_ok] at run
  rw [valid_control_state_refines _ _ _ _ control] at run
  simp only [bind_ok, demandS] at run
  obtain ⟨valid, run⟩ := run
  unfold hpcc.validate_generator_status at run
  obtain ⟨o, flags, run⟩ := ran run
  cases o with
  | some m => cases same run
  | none =>
  simp only [SourceProof.ne_payload, bind_ok, rejectS, decide_eq_true_eq, not_not, and_true] at run
  exact ⟨flow, counters_spec mtu counters, valid, flags_spec flags, run⟩

variable {hops : Nat} {history : List hpcc.HpccHistoryEntry}

theorem Checked.valid (h : Checked hops g q history) : (senderOf g q history).Valid (flowOf q) hops := by
  refine ⟨h.control, h.counted.una, h.counted.sent, h.counted.order, h.counted.next, ?_⟩
  simp only [senderOf]
  split
  · rename_i on; exact iff_of_true rfl on
  · rename_i off; exact iff_of_false (by simp) off

/-- The sequence numbers are packet boundaries. `behind`: the sender has sent every byte before its position. The validator does not
look at it. It holds of each image that the compiler writes, where both numbers are 0, and each step keeps it (`Sender.Whole`). -/
theorem Checked.whole (h : Checked hops g q history) (behind : q.next_psn.val ≤ g.bytes_emitted.val) :
    (senderOf g q history).Whole (flowOf q) :=
  ⟨h.counted.una_edge, h.counted.next_edge, h.counted.sent_edge, behind, h.counted.packets⟩

/-- **Every HPCC sender in the first state of a run stands**, if its stage has started. A stopped sender has its next turn after the
end of the run. -/
theorem first_stands {stop : U64} {need : scalar.card.Need} (kind : g.kind = .Hpcc q) (h : Checked hops g q history)
    (asked : scalar.hpcc.need q = ok need)
    (run : card.status g.next_emission q.pacer_armed need stop = ok (.Ok ())) :
    Stands hops g q history ∧ ∀ t, (senderOf g q history).pacer = .stopped t → stop.val < t := by
  obtain ⟨m, again, alike, _⟩ := need_refines g q history
  obtain rfl : need = m := same (asked.symm.trans again)
  obtain ⟨kept, stopped⟩ := CardProof.status_spec run
  rw [alike] at kept
  refine ⟨⟨kind, h.flow, h.valid, kept, h.counted.outstanding, h.counted.unacknowledged⟩, fun t at_ => ?_⟩
  refine stopped t ?_
  simp only [alike, never_exhausted, decide_false]
  exact at_

/-- A sender whose stage has not started: it has sent nothing and has no tick. -/
structure Fresh (g : FlowGeneratorState) (q : hpcc.HpccGenerator) : Prop where
  bytes : g.bytes_emitted.val = 0
  armed : q.pacer_armed = false
  status : g.next_emission.status = .Blocked

theorem unreleased_spec (run : hpcc.unreleased g q = ok true) : Fresh g q := by
  unfold hpcc.unreleased at run
  split at run
  · rename_i zero
    split at run
    · cases same run
    · rename_i off
      split at run <;> first
        | exact ⟨by rw [zero]; rfl, by simpa using off, by assumption⟩
        | cases same run
  · cases same run

/-- **A stage that starts makes its sender a sender that starts now** (`Sender.start`), and from then on it stands. -/
theorem release_refines {host : event.NodeId} {now : U64} {pairs pairs' : Option roce_selective.HostSelectiveRoceState}
    {child : Option scalar.ChildEmission} (kind : g.kind = .Hpcc q)
    (h : Checked hops g q history) (fresh : Fresh g q)
    (run : scalar.stage.start_roce g pairs host now = ok (child, g', pairs')) :
    ∃ q', g'.kind = .Hpcc q' ∧ Stands hops g' q' history ∧ senderOf g' q' history = (senderOf g q history).start now.val ∧
      flowOf q' = flowOf q ∧ child = some ⟨host, .PacingTimer, q.pacing_timer_payload, now⟩ := by
  simp only [scalar.stage.start_roce, kind, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, -⟩ := run
  have valid := h.valid
  have una : q.snd_una.val = 0 := by have := h.counted.una; have := fresh.bytes; omega
  refine ⟨_, rfl, ⟨rfl, h.flow, ?_, ?_, h.counted.outstanding, h.counted.unacknowledged⟩, rfl, rfl, rfl⟩
  · exact ⟨valid.control, valid.una_sent, valid.sent_total, valid.una_next, valid.next_total, valid.deadline⟩
  · have more : 0 < (flowOf q).total := h.flow.total
    have fits : ∀ s : Sender, s.una = 0 →
        Kept (s.need (flowOf q)) ⟨.Scheduled, now, q.pacing_timer_payload⟩ true := by
      intro s zero
      have some_ : s.need (flowOf q) = .rest ∨ s.need (flowOf q) = .send := by
        simp only [Sender.need, zero, Nat.not_le.mpr more, ite_false]
        split <;> simp
      rcases some_ with h | h <;> rw [h] <;>
        exact ⟨by simp [pacerOf, statusOf, LeanGuard.Days.Turn.Pacer.status], by simp [pacerOf, LeanGuard.Days.Turn.Pacer.Fits]⟩
    exact fits _ una

end HpccProof
