import Proof.Selective.Facts
import Proof.Roce.Send

/-! # The packet that leaves with a frame

`selective::emit` builds the next packet: the smallest repair, or else a new one. It is `send` of the specification. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar SelectiveSpec
open RoceProof (senderConfig emission freshPayload allocated rate)
open CardProof (ran)

/-- What a new packet changes in the Rust state. The tick and the status are not among it. -/
structure Sent (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (now : U64)
    (g' : FlowGeneratorState) (r' : RoceGenerator) (s' : RoceSelectiveSenderState) : Prop where
  generator : ∃ n b, g' = {g with packets_emitted := n, bytes_emitted := b}
  sender : ∃ p d, r' = {r with
    pacer := {r.pacer with first_pacing_time_ns := now}, next_psn := p, rto_deadline_ns := d}
  selective : ∃ m n c h i j e, s' = {s with
    pending_repairs := m, pending_repair_count := n, repair_cursor := c, high_ord := h
    timer_generation := i, active_timer_generation := j, first_send_time_ns := e}

/-- **`selective::emit` is `send`.** `window`: a sender that waits at the card has an open window. -/
theorem emit_spec {g r s g' r' s'} {node : NodeId} {count next sourced now next' sourced' : U64}
    {flow : FlowId} {e : RoceEmission} {timer : Option U64} (ack : Nat)
    (h : SenderInv g r s) (cursor : CursorLeMin s)
    (window : selectiveWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) = false)
    (run : scalar.selective.emit g r s next sourced node count now flow =
      ok (.Ok (e, timer), g', r', s', next', sourced')) :
    send (selectiveConfig r s ack) now.val (selectiveSenderState g r s) =
        some ({ selectiveSenderState g' r' s' with pacer := .resting }, emission e, timer.map (·.val)) ∧
      SenderInv g' r' s' ∧ CursorLeMin s' ∧ freshPayload node count next sourced e.payload next' sourced' ∧
      0 < e.bytes.val ∧ Sent g r s now g' r' s' := by
  have f := h.facts
  obtain ⟨o, pick, view⟩ := next_ordinal_refines (ackSize := ack) h cursor
  obtain ⟨o', pick', what⟩ := next_ordinal_spec h
  obtain rfl := CardProof.same (pick.symm.trans pick')
  unfold send
  rw [← view]
  unfold scalar.selective.emit at run
  rw [pick] at run
  simp only [bind_ok] at run
  cases o with
  | none => simp at run
  | some ord =>
    obtain ⟨live, open', what⟩ := what
    have below : ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
      split at what
      · have m := what.1
        rw [mem_sliceSet _ _ _ _ f.repairRing.1] at m
        simp only [Bool.and_eq_true, decide_eq_true_eq] at m
        have := f.high; omega
      · rw [what.1]; exact what.2
    have start := packet_start f.mtu below
    obtain ⟨size, hsize, vsize⟩ := size_of_ord_refines r.pacer.mtu_bytes r.pacer.total_bytes ord (by omega)
    obtain ⟨psn, hpsn, vpsn⟩ := psn_of_ord_refines r.pacer.mtu_bytes ord (by
      have := U64.le_max r.pacer.total_bytes; rw [U64.max_eq]; omega)
    have filled : 0 < size.val := by have := f.mtu; rw [vsize]; unfold sizeOfOrd; omega
    simp only [hsize, hpsn, bind_ok] at run
    replace run := ran run
    obtain ⟨⟨res, n1, s1⟩, made, run⟩ := run
    pass run as id
    have charged : freshPayload node count next sourced id n1 s1 := allocated made
    have some_repair : (!(selectiveSenderState g r s).pendingRepairs.isEmpty) =
        decide (0 < s.pending_repair_count.val) := by
      change (!(sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).isEmpty) = _
      rw [f.repairs_empty]
      by_cases z : s.pending_repair_count.val = 0 <;> simp [z]; omega
    dsimp only [Option.map_some]
    simp only [some_repair]
    simp only [show (0#u32).val = 0 from rfl, gt_iff_lt, UScalar.lt_equiv] at run
    by_cases repair : 0 < s.pending_repair_count.val
    · simp only [repair, ite_true] at run what
      have least := what.2 cursor
      have inside := what.1
      rw [mem_sliceSet _ _ _ _ f.repairRing.1] at inside
      simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
      obtain ⟨was, words, clear, _, ring, erased⟩ :=
        ring_clear_refines s.pending_repairs ord f.repairRing inside.1.1 inside.1.2
      obtain ⟨was', words', clear', len, _, bits⟩ :=
        ring_clear_spec s.pending_repairs ord f.repairRing.1 f.repairRing.2.1
      obtain ⟨rfl, rfl⟩ : was = was' ∧ words = words' := by rw [clear] at clear'; simpa using clear'
      obtain ⟨count', hcount, vcount, _⟩ := success (U32.sub_spec (x := s.pending_repair_count) (y := 1#u32) repair)
      obtain ⟨after, hafter, vafter⟩ := success (U64.add_spec (x := ord) (y := 1#u64) (by
        have := U64.le_max s.high_ord; rw [U64.max_eq]; simp; omega))
      have one : (1#u32).val = 1 := rfl
      have one' : (1#u64).val = 1 := rfl
      rw [one] at vcount
      rw [one'] at vafter
      have fewer := erase_length (sliceSet_sorted _ _ _) what.1
      rw [← f.count, ← erased] at fewer
      simp only [clear, hcount, hafter, bind_ok, uncurry_apply_pair, ← apply_ite ok] at run
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := run
      refine ⟨?_, facts_iff.mpr ?_, ?_, charged, filled, ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, rfl⟩⟩⟩
      · simp [selectiveSenderState, emission, vpsn, vsize, erased, repair, selectiveConfig, senderConfig]
      · refine {f with repairWords := len.trans f.repairWords, repairRing := ring, apart := f.apart.clear len bits, count := by dsimp only; omega, cursorLow := ?_, cursorHigh := ?_, cursorIdle := ?_, ended := ?_}
        · dsimp only; split <;> [exact Nat.le_refl _; omega]
        · dsimp only; split <;> [exact f.order; omega]
        · intro z
          dsimp only at z ⊢
          rw [ite_eq_left (UScalar.eq_of_val_eq z)]
        · intro dead; rw [live] at dead; cases dead
      · intro x hx
        dsimp only at hx ⊢
        have sorted := sliceSet_sorted s.pending_repairs s.una_ord.val s.high_ord.val
        have range := hx
        rw [mem_sliceSet _ _ _ _ ring.1] at range
        simp only [Bool.and_eq_true, decide_eq_true_eq] at range
        rw [erased, mem_eraseOrd _ _ sorted] at hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        have := least x hx.2
        split <;> omega
    · simp only [repair, ite_false] at run what
      obtain ⟨rfl, fresh⟩ := what
      have empty := f.no_repairs (by omega)
      have space : s.high_ord.val < s.una_ord.val + s.reorder_packets.val := by
        by_contra full
        have bound : freshWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) = true := by
          simp only [freshWindowBound, selectiveConfig, selectiveSenderState]
          rw [Bool.or_eq_true]
          exact .inl (decide_eq_true (Nat.not_lt.mp full))
        simp only [selectiveWindowBound, bound, Bool.and_true] at window
        have : ((selectiveSenderState g r s).pendingRepairs.isEmpty) = true := by
          change (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).isEmpty = true
          rw [empty]; rfl
        rw [this, Bool.true_and] at window
        exact of_decide_eq_false window fresh
      have one' : (1#u64).val = 1 := rfl
      obtain ⟨high, hhigh, vhigh⟩ := success (U64.add_spec (x := s.high_ord) (y := 1#u64) (by
        have := U64.le_max r.pacer.total_bytes
        have := Nat.le_mul_of_pos_right s.high_ord.val f.mtu
        rw [U64.max_eq]; simp; omega))
      rw [one'] at vhigh
      obtain ⟨edge, hedge, vedge⟩ := frontier_bytes_refines r.pacer.mtu_bytes r.pacer.total_bytes high f.mtu
      simp only [hhigh, hedge, bind_ok] at run
      sum run as packets counted
      have vpackets : packets.val = s.high_ord.val + 1 := by rw [counted, f.packets, one']
      simp only [bind_ok, ← apply_ite ok] at run
      have word : s.reorder_packets.val ≤ bitmapWords s.reorder_packets.val * 64 := f.room
      have grown : RingInv s.pending_repairs s.una_ord.val (s.high_ord.val + 1) :=
        RingInv.grow f.repairRing (.inl (Nat.le_refl _)) (by omega) (by have := f.order; omega)
          (by rw [f.repairWords]; omega)
      have none_queued : sliceSet s.pending_repairs s.una_ord.val (s.high_ord.val + 1) = [] := by
        rw [sliceSet_grow f.repairRing (by omega) (by rw [f.repairWords]; omega), empty]
      have acked : sliceSet s.acked s.una_ord.val (s.high_ord.val + 1) =
          sliceSet s.acked s.una_ord.val s.high_ord.val :=
        sliceSet_grow h.acked_ring_full (by omega) (by rw [f.ackedWords]; omega)
      have ackedRing : RingInv s.acked (s.una_ord.val + 1) (s.high_ord.val + 1) := by
        have := f.order
        refine RingInv.grow f.ackedRing ?_ (by omega) (by omega) (by rw [f.ackedWords]; omega)
        split <;> omega
      have sent : (if core.option.Option.is_none s.first_send_time_ns = true then some now
          else s.first_send_time_ns).isSome = true := by
        cases s.first_send_time_ns <;> rfl
      have idle : s.repair_cursor.val = s.una_ord.val := f.cursorIdle (by omega)
      have fits : s.high_ord.val + 1 ≤ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := fresh
      have order := f.order
      have spread : s.high_ord.val + 1 - s.una_ord.val ≤ s.reorder_packets.val := by omega
      have none_first : CursorLeMin {s with high_ord := high} := by
        intro x hx
        dsimp only at hx
        rw [vhigh, none_queued] at hx
        simp [mem] at hx
      by_cases waiting : s.una_ord.val < s.high_ord.val
      · simp only [UScalar.lt_equiv, waiting, ite_true, ok.injEq, Prod.mk.injEq,
          core.result.Result.Ok.injEq] at run
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := run
        refine ⟨?_, facts_iff.mpr ?_, none_first, charged, filled, ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, rfl⟩⟩⟩
        · cases again : s.first_send_time_ns <;>
          simp [selectiveSenderState, emission, vpsn, vsize, vhigh, acked, none_queued, empty, repair, waiting, again,
            selectiveConfig, senderConfig]
        · refine {f with order := by dsimp only; omega, high := by dsimp only; omega, span := by dsimp only; omega, next := by dsimp only; rw [vedge], bytes := rfl, packets := by dsimp only; omega, ackedRing := ?_, repairRing := by dsimp only; rw [vhigh]; exact grown, count := by dsimp only; rw [vhigh, none_queued]; simp; omega, cursorHigh := by dsimp only; omega, first := ⟨fun _ => by dsimp only; omega, fun _ => sent⟩, ended := (fun dead => by rw [live] at dead; cases dead), timer := ?_}
          · dsimp only; rw [vhigh, ite_eq_left (by omega)]; exact ackedRing
          · dsimp only; rw [f.timer]; simp only [live, true_and]; omega
      · simp only [UScalar.lt_equiv, waiting, ite_false] at run
        have together : s.una_ord.val = s.high_ord.val := by have := f.order; omega
        sum run as gen vgen
        sum run as due vdue
        rw [one'] at vgen
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := run
        refine ⟨?_, facts_iff.mpr ?_, none_first, charged, filled, ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, rfl⟩⟩⟩
        · cases again : s.first_send_time_ns <;>
          simp [selectiveSenderState, emission, vpsn, vsize, vhigh, acked, none_queued, empty, repair, waiting, again,
            vgen, vdue, selectiveConfig, senderConfig]
        · refine {f with order := by dsimp only; omega, high := by dsimp only; omega, span := by dsimp only; omega, next := by dsimp only; rw [vedge], bytes := rfl, packets := by dsimp only; omega, ackedRing := ?_, repairRing := by dsimp only; rw [vhigh]; exact grown, count := by dsimp only; rw [vhigh, none_queued]; simp; omega, cursorHigh := by dsimp only; omega, first := ⟨fun _ => by dsimp only; omega, fun _ => sent⟩, ended := (fun dead => by rw [live] at dead; cases dead), timer := ?_, generation := fun _ => rfl}
          · dsimp only; rw [vhigh, ite_eq_left (by omega)]; exact ackedRing
          · dsimp only; simp only [live, true_and]; omega

end SelectiveProof
