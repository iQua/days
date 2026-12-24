import Proof.Hpcc.Sender

/-!
# The shipped restarts of an HPCC sender

`restart_pacer` is proved in `Sender.lean` (`restarted`). This file proves two of its callers: the restart of a flow that
waited for its link (`restart_spec`) and the timeout (`timeout_spec`).
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime
open HpccSpec (Flow Sender Pacer Status)
open Run

/-- **The restart after a pause or a credit return.** `restart_one` calls these two functions for
each HPCC flow that waited for the link. -/
theorem restart_spec {hops : Nat} {g q g1 q1 g2 now stop tick} {history}
    (valid : SenderHolds hops g q history)
    (run : scalar.hpcc.restart_pacer g q now stop = ok (.Ok tick, g1, q1))
    (store : scalar.hpcc.settle_sender g1 q1 = ok g2) :
    let s := (senderOf g q history).restart (flowOf q) now.val stop.val
    senderOf { g2 with kind := .Hpcc q1 } q1 history = s ∧
      tick.map (·.val) = HpccSpec.scheduled (senderOf g q history) s ∧
      SenderHolds hops { g2 with kind := .Hpcc q1 } q1 history ∧ SenderStill g q { g2 with kind := .Hpcc q1 } q1 := by
  intro s
  have r := restarted (history := history) valid.flow valid.rate valid.one valid.runs run
  have core := restarted_settle (HpccSpec.restart_valid valid.sender) valid.flow r
    (fun h => valid.quiet (by rw [restart_deadline] at h; exact h)) valid.token store (.Hpcc q1)
  exact ⟨core.1, r.tick, core.2.1, core.2.2⟩

/-! ## The retransmission timeout -/

/-- `live_timeout` accepts the timer event only if it is the current deadline of a sender with bytes
in flight. The other events change nothing. -/
theorem live_spec {g q parent live} {history}
    (run : scalar.hpcc.live_timeout g q parent = ok live) :
    live = true ↔ (senderOf g q history).deadline = some parent.key.time_ns.val ∧
      parent.payload = q.pacing_timer_payload := by
  unfold scalar.hpcc.live_timeout at run
  have rto : (q.rto_ns != 0#u64) = true ↔ q.rto_ns.val ≠ 0 := by
    simp [bne_iff_ne, UScalar.eq_equiv]
  have dead : (senderOf g q history).deadline = if q.rto_ns.val ≠ 0 ∧ q.snd_una.val < g.bytes_emitted.val then
    some q.rto_deadline_ns.val else none := rfl
  rw [dead]
  by_cases r : (q.rto_ns != 0#u64) = true
  · rw [ite_eq_left r] at run
    by_cases o : q.snd_una < g.bytes_emitted
    · rw [ite_eq_left o] at run
      rw [ite_eq_left ⟨rto.mp r, (UScalar.lt_equiv _ _).mp o⟩]
      by_cases d : q.rto_deadline_ns = parent.key.time_ns
      · rw [ite_eq_left d] at run
        rw [d]
        simp only [event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] at run
        have := same run
        rw [← this]
        simp [UScalar.eq_equiv, eq_comm]
      · rw [ite_eq_right d] at run
        rw [← same run]
        simp [show ¬ q.rto_deadline_ns.val = parent.key.time_ns.val from fun e => d (UScalar.eq_of_val_eq e)]
    · rw [ite_eq_right o] at run
      rw [ite_eq_right fun h => o ((UScalar.lt_equiv _ _).mpr h.2), ← same run]; simp
  · rw [ite_eq_right r] at run
    rw [ite_eq_right fun h => r (rto.mpr h.1), ← same run]; simp

/-- **The timeout.** A sender whose deadline is now goes back to the first byte that is not
acknowledged. -/
theorem timeout_spec {hops : Nat} {g q parent g' q' flow stop deadline tick} {history}
    (valid : SenderHolds hops g q history) (live : scalar.hpcc.live_timeout g q parent = ok true)
    (run : scalar.hpcc.timeout g q flow parent.key.time_ns stop = ok (.Ok (deadline, tick), g', q')) :
    let s := (senderOf g q history).timeout (flowOf q) parent.key.time_ns.val stop.val
    senderOf g' q' history = s ∧ s.deadline = some deadline.val ∧
      tick.map (·.val) = HpccSpec.scheduled (senderOf g q history) s ∧
      SenderHolds hops g' q' history ∧ g'.kind = .Hpcc q' ∧ SenderStill g q g' q' := by
  intro s
  have due := ((live_spec (history := history) live).mp rfl).1
  have out := valid.sender.deadline.mp (by rw [due]; rfl)
  have rto : q.rto_ns.val ≠ 0 := out.1
  have open' : q.snd_una.val < g.bytes_emitted.val := out.2
  unfold scalar.hpcc.timeout at run
  obtain ⟨o, add, run⟩ := bound run
  obtain ⟨t, made, run⟩ | ⟨e, run⟩ := asked run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  have tv : t.val = parent.key.time_ns.val + q.rto_ns.val := plus ((same add).trans made)
  obtain ⟨⟨r, g1, q1⟩, one, run⟩ := bound run
  obtain ⟨k, good, run⟩ | ⟨e, run⟩ := tried run
  rotate_left
  · dsimp only at run; obtain ⟨_, run⟩ := broken run; cases same run
  dsimp only at run
  rw [good] at one
  obtain ⟨g2, store, run⟩ := bound run
  have r := restarted (q := { q with next_psn := q.snd_una, rto_deadline_ns := t }) (history := history) valid.flow valid.rate
    valid.one valid.runs one
  have eq : (senderOf g { q with next_psn := q.snd_una, rto_deadline_ns := t } history).restart
      (flowOf q) parent.key.time_ns.val stop.val = s := by
    simp only [s, Sender.timeout]
    congr 1
    simp only [senderOf, rto, open', ne_eq, not_false_eq_true, and_self, ite_true, tv]
    rfl
  have f : flowOf { q with next_psn := q.snd_una, rto_deadline_ns := t } = flowOf q := rfl
  rw [f, eq] at r
  have sd : s.deadline = some t.val := by
    simp only [s, Sender.timeout, tv]
    exact restart_deadline _
  have core := restarted_settle (s := s) (q := { q with next_psn := q.snd_una, rto_deadline_ns := t })
    (HpccSpec.timeout_valid valid.sender (by rw [due]; rfl)) valid.flow r
    (fun h => by rw [sd] at h; cases h) valid.token store (.Hpcc q1)
  cases same run
  have still := core.2.2
  exact ⟨core.1, sd, r.tick, core.2.1, rfl, ⟨still.flow, still.rng, still.arrivals, still.payload,
    still.config, still.mtu, still.total, still.interval, still.overhead, still.rto, still.token⟩⟩

end HpccProof
