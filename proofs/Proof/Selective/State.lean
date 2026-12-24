import Proof.Roce.State
import Proof.Selective.Admit
import Proof.Selective.Stands

/-!
# A selective sender in the first state of a run

`validate::selective::state` refuses an image unless the positions of each sender are in order, its bit maps hold nothing outside its
window, and its counters agree with them. `validate::selective::timeout` counts the pending timeouts. Together they give the
invariant of the sender (`StateOk.inv`).
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.validate SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (Paced pacing_spec rejectL rejectR)
open CardProof (ran)

variable {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState}

/-- What `validate::selective::timeout` finds. `count` is the number of pending timeouts of the sender, and `due` the number of
those at its deadline. -/
structure TimerOk (r : RoceGenerator) (s : RoceSelectiveSenderState) (count due : U64) : Prop where
  timer : s.active_timer_generation.val ≠ 0 ↔ s.exhausted = false ∧ s.una_ord.val < s.high_ord.val
  generation : s.active_timer_generation.val ≠ 0 → s.active_timer_generation.val = s.timer_generation.val
  one : s.active_timer_generation.val ≠ 0 → count.val = 1 ∧ due.val = 1
  none_ : s.active_timer_generation.val = 0 → count.val = 0 ∧ r.rto_deadline_ns.val = 0

theorem timer_spec {T : Type} {f : core.ops.function.FnOnce T Unit U64} {count due : U64} {arg : T}
    (readAt : f.call_once arg () = ok due) (run : selective.timeout f r s count arg = ok (.Ok ())) : TimerOk r s count due := by
  unfold selective.timeout at run
  cases ended : s.exhausted <;> simp only [ended, Bool.false_eq_true, ite_true, ite_false] at run
  · by_cases out : s.una_ord.val < s.high_ord.val
    · rw [ite_eq_right (by simpa using out)] at run
      simp only [rejectL, readAt, bind_ok, bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv] at run
      obtain ⟨some_, same, one, at_, -⟩ := run
      exact ⟨by simp [out, ended]; exact some_, fun _ => same, fun _ => ⟨one, at_⟩, fun none_ => absurd none_ some_⟩
    · rw [ite_eq_left (by simpa using out)] at run
      simp only [rejectL, bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv] at run
      obtain ⟨none_, dead, zero, -⟩ := run
      exact ⟨by simp [out, ended]; exact zero, fun on => absurd zero on, fun on => absurd zero on, fun _ => ⟨none_, dead⟩⟩
  · simp only [rejectL, bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv] at run
    obtain ⟨none_, dead, zero, -⟩ := run
    exact ⟨by simp [ended]; exact zero, fun on => absurd zero on, fun on => absurd zero on, fun _ => ⟨none_, dead⟩⟩

/-- **What `validate::selective::state` gives for a sender.** -/
structure StateOk (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) : Prop where
  paced : Paced r
  rto : 0 < r.rto_ns.val
  reorder : 1 ≤ s.reorder_packets.val
  reorderMax : s.reorder_packets.val ≤ maxReorderPackets
  retry : 1 ≤ s.retry_limit.val
  ackedWords : s.acked.length = bitmapWords s.reorder_packets.val
  repairWords : s.pending_repairs.length = bitmapWords s.reorder_packets.val
  order : s.una_ord.val ≤ s.high_ord.val
  high : s.high_ord.val ≤ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val
  span : s.high_ord.val - s.una_ord.val ≤ s.reorder_packets.val
  una : r.snd_una.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val s.una_ord.val
  next : r.next_psn.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val s.high_ord.val
  bytes : g.bytes_emitted.val = r.next_psn.val
  packets : g.packets_emitted.val = s.high_ord.val
  first : s.first_send_time_ns.isSome = true ↔ 0 < s.high_ord.val
  ackedRing : RingInv s.acked
    (if s.una_ord.val < s.high_ord.val then s.una_ord.val + 1 else s.una_ord.val) s.high_ord.val
  repairRing : RingInv s.pending_repairs s.repair_cursor.val s.high_ord.val
  apart : SliceDisjoint s.acked s.pending_repairs
  cursorLow : s.una_ord.val ≤ s.repair_cursor.val
  cursorHigh : s.repair_cursor.val ≤ s.high_ord.val
  cursorIdle : s.pending_repair_count.val = 0 → s.repair_cursor.val = s.una_ord.val
  count : bitmap_popcount s.pending_repairs = ok s.pending_repair_count
  retries : s.retry_count.val ≤ s.retry_limit.val
  ended : s.exhausted = true → s.pending_repair_count.val = 0 ∧ s.active_timer_generation.val = 0 ∧
    r.rto_deadline_ns.val = 0 ∧
    s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val
  outstanding : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes
  completion : g.next_emission.status = .Finished ↔
    s.una_ord.val = totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val
  variableWindow : r.variable_window = true → r.window_bytes.val ≠ 0

private theorem named {α : Type} {m : Result α} {P : α → Prop} {y : α} (h : ∃ x, m = ok x ∧ P x) (run : m = ok y) : P y := by
  obtain ⟨x, found, holds⟩ := h
  cases CardProof.same (found.symm.trans run)
  exact holds

private theorem wide (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth, UScalarTy.U64_numBits_eq]
  have := x.hBounds
  simp only [UScalarTy.U32_numBits_eq] at this
  exact Nat.mod_eq_of_lt (by change x.val < _; omega)

private theorem sent_first {o : Option U64} {n : U64} (h : core.option.Option.is_some o = decide (n > 0#u64)) :
    o.isSome = true ↔ 0 < n.val := by
  rw [show core.option.Option.is_some o = o.isSome by cases o <;> rfl] at h
  rw [h, decide_eq_true_eq]
  exact Iff.rfl

theorem status_spec {total : U64} (run : selective.state_status g r s total = ok (.Ok ())) :
    (g.next_emission.status = .Finished ↔ s.una_ord.val = total.val) ∧
      (s.exhausted = true → s.pending_repair_count.val = 0 ∧ s.active_timer_generation.val = 0 ∧ r.rto_deadline_ns.val = 0 ∧
        s.una_ord.val < total.val) ∧ (r.variable_window = true → r.window_bytes.val ≠ 0) := by
  unfold selective.state_status at run
  simp only [CardProof.status_eq, bind_ok, rejectL, bne_iff_ne, ne_eq, not_not] at run
  obtain ⟨finished, run⟩ := run
  refine ⟨?_, ?_⟩
  · rw [← UScalar.eq_equiv]
    simpa only [decide_eq_true_eq, CardProof.statusOf_inj] using Bool.eq_iff_iff.mp finished
  · clear finished
    cases ended : s.exhausted <;> cases follows : r.variable_window <;>
      simp only [ended, follows, Bool.false_eq_true, ite_true, ite_false, rejectL, bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv,
        ge_iff_le, UScalar.le_equiv, not_le] at run <;> simp_all

theorem state_spec (run : selective.state g r s = ok (.Ok ())) : StateOk g r s := by
  unfold selective.state at run
  obtain ⟨_, pacing, run⟩ := ran run
  pass run as u
  have paced := pacing_spec pacing
  have mtu := paced.mtu
  simp only [rejectL, UScalar.eq_equiv, gt_iff_lt, UScalar.lt_equiv, not_lt] at run
  obtain ⟨rto, reorder, reorderMax, retry, run⟩ := run
  rw [max_reorder_packets_val] at reorderMax
  obtain ⟨words, made, run⟩ := ran run
  have words_ := named (bitmap_words_refines s.reorder_packets reorderMax) made
  simp only [rejectL, bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv, words_] at run
  obtain ⟨ackedWords, repairWords, run⟩ := run
  have ackedWords : s.acked.length = bitmapWords s.reorder_packets.val := by simpa using ackedWords
  have repairWords : s.pending_repairs.length = bitmapWords s.reorder_packets.val := by simpa using repairWords
  obtain ⟨total, made, run⟩ := ran run
  have total_ := named (total_packets_refines r.pacer.mtu_bytes r.pacer.total_bytes mtu) made
  simp only [rejectL, gt_iff_lt, UScalar.lt_equiv, not_lt, total_] at run
  obtain ⟨order, high, run⟩ := run
  obtain ⟨span, sub, run⟩ := ran run
  obtain ⟨-, span_⟩ := CardProof.less sub
  simp only [lift, bind_ok, rejectL, gt_iff_lt, UScalar.lt_equiv, not_lt, span_, wide] at run
  obtain ⟨span, run⟩ := run
  obtain ⟨low, made, run⟩ := ran run
  have low_ := named (frontier_bytes_refines r.pacer.mtu_bytes r.pacer.total_bytes s.una_ord mtu) made
  obtain ⟨top, made, run⟩ := ran run
  have top_ := named (frontier_bytes_refines r.pacer.mtu_bytes r.pacer.total_bytes s.high_ord mtu) made
  simp only [rejectL, bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv] at run
  obtain ⟨una, next, bytes, packets, first, run⟩ := run
  obtain ⟨out, sub, run⟩ := ran run
  obtain ⟨-, out_⟩ := CardProof.less sub
  simp only [rejectL, bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv] at run
  obtain ⟨outstanding, unacknowledged, run⟩ := run
  have bounds := bitmapWords_bounds (Nat.pos_of_ne_zero reorder) reorderMax
  obtain ⟨start, made, run⟩ := ran run
  have start_ : start.val = if s.una_ord.val < s.high_ord.val then s.una_ord.val + 1 else s.una_ord.val := by
    split at made
    · rename_i more
      rw [ite_eq_left (show s.una_ord.val < s.high_ord.val from more)]
      exact CardProof.more made
    · rename_i more
      rw [ite_eq_right (show ¬s.una_ord.val < s.high_ord.val from more)]
      rw [CardProof.same made]
  obtain ⟨b, ring, run⟩ := ran run
  simp only [rejectR] at run
  obtain ⟨rfl, run⟩ := run
  have ackedRing := ring_zero_outside_sound s.acked start s.high_ord (by omega) ring
  rw [start_] at ackedRing
  simp only [rejectL, gt_iff_lt, UScalar.lt_equiv, not_lt] at run
  obtain ⟨cursorLow, cursorHigh, run⟩ := run
  obtain ⟨b, ring, run⟩ := ran run
  simp only [rejectR] at run
  obtain ⟨rfl, run⟩ := run
  have repairRing := ring_zero_outside_sound s.pending_repairs s.repair_cursor s.high_ord (by omega) ring
  obtain ⟨b, apart, run⟩ := ran run
  simp only [rejectR] at run
  obtain ⟨rfl, run⟩ := run
  obtain ⟨n, count, run⟩ := ran run
  simp only [rejectL, bne_iff_ne, ne_eq, not_not] at run
  obtain ⟨same, run⟩ := run
  obtain rfl : n = s.pending_repair_count := by simpa only [UScalar.eq_equiv] using same
  -- the retries, and the status
  have rest : (s.pending_repair_count.val = 0 → s.repair_cursor.val = s.una_ord.val) ∧ s.retry_count.val ≤ s.retry_limit.val ∧
      selective.state_status g r s total = ok (.Ok ()) := by
    split at run <;> rename_i none_ <;>
      simp only [rejectL, bne_iff_ne, ne_eq, not_not, gt_iff_lt, UScalar.lt_equiv, not_lt] at run
    · exact ⟨fun _ => by rw [run.1], run.2⟩
    · exact ⟨fun zero => absurd zero none_, run⟩
  obtain ⟨cursorIdle, retries, run⟩ := rest
  obtain ⟨completion, ended, variableWindow⟩ := status_spec run
  rw [total_] at completion ended
  exact {
    paced, reorderMax, completion, ended, variableWindow, ackedWords, repairWords, order, high, span, ackedRing, repairRing, cursorLow,
    cursorHigh, cursorIdle, count, retries
    rto := Nat.pos_of_ne_zero rto
    reorder := Nat.pos_of_ne_zero reorder
    retry := Nat.pos_of_ne_zero retry
    una := una.trans low_
    next := next.trans top_
    bytes := bytes.trans next.symm
    packets
    first := sent_first first
    apart := bitmaps_disjoint_sound _ _ apart
    outstanding := by rw [outstanding, out_, bytes, una]
    unacknowledged := UScalar.eq_of_val_eq (unacknowledged.trans outstanding.symm) }

theorem StateOk.inv (h : StateOk g r s) {count due : U64} (timer : TimerOk r s count due) : SenderInv g r s ∧ CursorLeMin s := by
  have bounds := bitmapWords_bounds h.reorder h.reorderMax
  have ring : RingInv s.pending_repairs s.una_ord.val s.high_ord.val := by
    have := h.span; have := h.repairWords
    exact h.repairRing.weaken_lo h.cursorLow (by omega)
  have inv : SenderInv g r s := facts_iff.mpr {
    h with
    mtu := h.paced.mtu
    total := h.paced.total
    repairRing := ring
    count := by
      obtain ⟨n, found, all⟩ := bitmap_popcount_refines s.pending_repairs ring
      cases CardProof.same (h.count.symm.trans found)
      exact all
    timer := timer.timer
    generation := timer.generation
    rate := fun _ => h.paced.maximum }
  refine ⟨inv, fun x has => ?_⟩
  rw [sliceSet_weaken_lo h.repairRing h.cursorLow (by have := h.span; have := h.repairWords; omega),
    mem_sliceSet _ _ _ _ h.repairRing.1] at has
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp has).1).1

end SelectiveProof
