import Proof.Selective.Settle
import Proof.Source.Arith
import Proof.Roce.Allocate
import Proof.Roce.Timers

/-! # The packet that a tick sends

`sendStep` is the packet part of `SelectiveSpec.onTick`: the smallest queued repair, or the next
new packet; the credit of this tick; the packet if the credit pays for it. `send_refines` proves
that the shipped `send` computes it on every valid state, and that the state is valid again. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar SelectiveSpec
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status Emission packetCost tickCredit)
open RoceProof (freshPayload allocate_exhausted allocate_refines space check_add emitted)

/-- The packet part of `onTick`, word for word. -/
def sendStep (c : Config) (rateBps nowNs : Nat) (s : SelectiveSenderState) :
    SelectiveSenderState × Option Emission × Option Nat :=
  match nextOrdinal c s with
  | none => (s, none, none)
  | some ord =>
      let credited := s.creditQuanta + tickCredit c.sender rateBps
      let size := sizeOfOrd c.sender.mtuBytes c.sender.totalBytes ord
      let cost := packetCost size
      if cost ≤ credited then
        let isRepair := !s.pendingRepairs.isEmpty
        let psn := psnOfOrd c.sender.mtuBytes ord
        let emitted : Emission := { psn := psn, bytes := size, retransmission := isRepair }
        if isRepair then
          ({ s with
              creditQuanta := credited - cost
              pendingRepairs := eraseOrd ord s.pendingRepairs }, some emitted, none)
        else
          let hadOutstanding := s.unaOrd < s.highOrd
          let (gen', timer', armed) :=
            if !hadOutstanding then
              let g := s.timerGeneration + 1
              let d := nowNs + c.sender.rtoNs
              (g, some (ActiveTimer.mk d g), some d)
            else
              (s.timerGeneration, s.activeTimer, none)
          ({ s with
              creditQuanta := credited - cost
              highOrd := s.highOrd + 1
              timerGeneration := gen'
              activeTimer := timer'
              firstSendTimeNs := s.firstSendTimeNs.orElse (fun () => some nowNs) }, some emitted, armed)
      else
        ({ s with creditQuanta := credited }, none, none)

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual lift

theorem allocate_eq (node : NodeId) (count next sourced : U64) :
    scalar.selective.allocate node count next sourced = scalar.qp.allocate node count next sourced := rfl

/-- An allocation gives a fresh payload and both counters one higher, or an error. -/
theorem allocate_cases (node : NodeId) (count next sourced : U64) :
    ∃ a next' sourced', scalar.selective.allocate node count next sourced = ok (a, next', sourced') ∧
      ∀ id, a = .Ok id → freshPayload node count next sourced id next' sourced' := by
  rw [allocate_eq]
  by_cases room : space node count next sourced
  · obtain ⟨i, n, s, run, fresh⟩ := allocate_refines node count next sourced room
    exact ⟨_, _, _, run, by rintro _ ⟨⟩; exact fresh⟩
  · have no := allocate_exhausted node count next sourced room
    split at no
    · obtain ⟨n, run, _⟩ := no; exact ⟨_, _, _, run, by rintro _ ⟨⟩⟩
    · exact ⟨_, _, _, no, by rintro _ ⟨⟩⟩

/-- The payload and the two counters after a tick. -/
def Charged (node : NodeId) (count next sourced next' sourced' : U64) :
    Option RoceEmission → Prop
  | none => next' = next ∧ sourced' = sourced
  | some p => freshPayload node count next sourced p.payload next' sourced'

/-- A step of a sender changes only these fields. -/
structure Frame (g g' : FlowGeneratorState) (r r' : RoceGenerator)
    (s s' : RoceSelectiveSenderState) : Prop where
  generator : ∃ e k f n b, g' = {g with
    next_emission := e, kind := k, feedback := f, packets_emitted := n, bytes_emitted := b}
  sender : ∃ c p d a w, r' = {r with
    pacer := {r.pacer with credit_quanta := c}, next_psn := p, rto_deadline_ns := d
    pacer_armed := a, window_parked := w}
  selective : ∃ m n c h i j e, s' = {s with
    pending_repairs := m, pending_repair_count := n, repair_cursor := c, high_ord := h
    timer_generation := i, active_timer_generation := j, first_send_time_ns := e}

theorem send_refines {g r s g' r' s'} {node : NodeId} {count next sourced now next' sourced' : U64}
    {flow : FlowId} {e : Option RoceEmission} {t : Option U64} (ack : Nat)
    (h : SenderInv g r s) (cursor : CursorLeMin s)
    (window : selectiveWindowBound (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s) = false)
    (run : scalar.selective.send g r s next sourced node count now flow =
      ok (.Ok (e, t), g', r', s', next', sourced')) :
    sendStep (selectiveConfig r s ack) (rate r) now.val (selectiveSenderState g r s) =
        (selectiveSenderState g' r' s', e.map emitted, t.map UScalar.val) ∧
      SenderInv g' r' s' ∧ CursorLeMin s' ∧ Charged node count next sourced next' sourced' e ∧
      Frame g g' r r' s s' ∧ g'.next_emission = g.next_emission ∧
      r'.pacer_armed = r.pacer_armed ∧ r'.window_parked = r.window_parked := by
  have f := h.facts
  obtain ⟨o, pick, view⟩ := next_ordinal_refines (ackSize := ack) h cursor
  obtain ⟨o', pick', what⟩ := next_ordinal_spec h
  obtain rfl : o = o' := by rw [pick] at pick'; simpa using pick'
  unfold sendStep
  rw [← view]
  unfold scalar.selective.send at run
  rw [pick] at run
  simp only [bind_ok] at run
  cases o with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := run
    exact ⟨rfl, h, cursor, ⟨rfl, rfl⟩, ⟨⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
      ⟨_, _, _, _, _, _, _, rfl⟩⟩, rfl, rfl, rfl⟩
  | some ord =>
    obtain ⟨live, open', what⟩ := what
    obtain ⟨scale, hscale, vscale⟩ := SourceProof.scale_spec 1#u64
    obtain ⟨earn, hearn, vearn⟩ := SourceProof.tick_spec r.controller.current_rate_bps r.pacer.pacing_interval_ns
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
    obtain ⟨cost, hcost, vcost⟩ := SourceProof.cost_spec size scale
    have sum := U128.checked_add_bv_spec r.pacer.credit_quanta earn
    simp only [hscale, hearn, hsize, hcost, hpsn, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, lift] at run
    cases hsum : U128.checked_add r.pacer.credit_quanta earn with
    | none => simp [hsum] at run
    | some credit =>
    rw [hsum] at sum
    have vcredit := sum.2.1
    simp only [hsum, bind_ok] at run
    cases cost with
    | none => simp at run
    | some cost =>
    simp only [bind_ok] at run vcost
    have price : cost.val = packetCost (sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val ord.val) := by
      rw [vcost, vsize, vscale]
      simp [packetCost, LeanGuard.Days.Roce.creditScale]
      ring
    have earned : credit.val = (selectiveSenderState g r s).creditQuanta +
        tickCredit (selectiveConfig r s ack).sender (rate r) := by
      rw [vcredit, vearn]; rfl
    dsimp only [Option.map_some]
    rw [← earned]
    change (if packetCost (sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val ord.val) ≤ credit.val then _ else _) = _ ∧ _
    rw [← price]
    by_cases poor : credit.val < cost.val
    · simp only [UScalar.lt_equiv, poor, ite_true, ok.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq] at run
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := run
      rw [ite_eq_right (Nat.not_le.mpr poor)]
      exact ⟨rfl, h, cursor, ⟨rfl, rfl⟩, ⟨⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
        ⟨_, _, _, _, _, _, _, rfl⟩⟩, rfl, rfl, rfl⟩
    rw [ite_eq_left (Nat.not_lt.mp poor)]
    obtain ⟨left, hleft, vleft, _⟩ := success (U128.sub_spec (x := credit) (y := cost) (Nat.not_lt.mp poor))
    simp only [UScalar.lt_equiv, poor, ite_false, hleft, bind_ok] at run
    obtain ⟨a, n1, s1, made, charged⟩ := allocate_cases node count next sourced
    simp only [made, bind_ok] at run
    cases a with
    | Err _ => simp at run
    | Ok id =>
    replace charged := charged id rfl
    have some_repair : (!(selectiveSenderState g r s).pendingRepairs.isEmpty) =
        decide (0 < s.pending_repair_count.val) := by
      change (!(sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).isEmpty) = _
      rw [f.repairs_empty]
      by_cases z : s.pending_repair_count.val = 0 <;> simp [z]; omega
    simp only [bind_ok, uncurry_apply_pair, show (0#u32).val = 0 from rfl] at run
    rw [some_repair]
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
      refine ⟨?_, facts_iff.mpr ?_, ?_, charged, ⟨⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
        ⟨_, _, _, _, _, _, _, rfl⟩⟩, rfl, rfl, rfl⟩
      · simp only [selectiveSenderState, Option.map_some, Option.map_none, emitted, vpsn, vsize,
          vleft, erased, repair, decide_true, ite_true, selectiveConfig, senderConfig, price]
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
      have more := check_add g.packets_emitted 1#u64
      simp only [hhigh, hedge, bind_ok] at run
      cases hmore : U64.checked_add g.packets_emitted 1#u64 with
      | none => simp [hmore] at run
      | some packets =>
      have vpackets : packets.val = s.high_ord.val + 1 := by
        rw [hmore] at more
        split at more
        · obtain ⟨z, e, v⟩ := more; cases e; rw [v, f.packets, one']
        · cases more
      simp only [hmore, bind_ok, ← apply_ite ok] at run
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
      have first : (Option.map UScalar.val (if core.option.Option.is_none s.first_send_time_ns = true then some now
          else s.first_send_time_ns)) =
          (s.first_send_time_ns.map UScalar.val).orElse (fun () => some now.val) := by
        cases s.first_send_time_ns <;> rfl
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
        refine ⟨?_, facts_iff.mpr ?_, none_first, charged, ⟨⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
          ⟨_, _, _, _, _, _, _, rfl⟩⟩, rfl, rfl, rfl⟩
        · simp only [selectiveSenderState, Option.map_some, Option.map_none, emitted, vpsn, vsize,
            vleft, vhigh, acked, none_queued, empty, repair, decide_false, decide_true, waiting, first,
            Bool.not_true, Bool.false_eq_true, ite_false, selectiveConfig, senderConfig, price]
        · refine {f with order := by dsimp only; omega, high := by dsimp only; omega, span := by dsimp only; omega, next := by dsimp only; rw [vedge], bytes := rfl, packets := by dsimp only; omega, ackedRing := ?_, repairRing := by dsimp only; rw [vhigh]; exact grown, count := by dsimp only; rw [vhigh, none_queued]; simp; omega, cursorHigh := by dsimp only; omega, first := ⟨fun _ => by dsimp only; omega, fun _ => sent⟩, ended := (fun dead => by rw [live] at dead; cases dead), timer := ?_}
          · dsimp only; rw [vhigh, ite_eq_left (by omega)]; exact ackedRing
          · dsimp only; rw [f.timer]; simp only [live, true_and]; omega
      · simp only [UScalar.lt_equiv, waiting, ite_false] at run
        have together : s.una_ord.val = s.high_ord.val := by have := f.order; omega
        cases hgen : U64.checked_add s.timer_generation 1#u64 with
        | none => simp [hgen] at run
        | some gen =>
        simp only [hgen, bind_ok] at run
        cases hdue : U64.checked_add now r.rto_ns with
        | none => simp [hdue] at run
        | some due =>
        have vgen := check_add s.timer_generation 1#u64
        have vdue := check_add now r.rto_ns
        rw [hgen] at vgen
        rw [hdue] at vdue
        replace vgen : gen.val = s.timer_generation.val + 1 := by
          split at vgen
          · obtain ⟨z, e, v⟩ := vgen; cases e; exact v
          · cases vgen
        replace vdue : due.val = now.val + r.rto_ns.val := by
          split at vdue
          · obtain ⟨z, e, v⟩ := vdue; cases e; exact v
          · cases vdue
        simp only [hdue, bind_ok, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := run
        refine ⟨?_, facts_iff.mpr ?_, none_first, charged, ⟨⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
          ⟨_, _, _, _, _, _, _, rfl⟩⟩, rfl, rfl, rfl⟩
        · simp only [selectiveSenderState, Option.map_some, Option.map_none, emitted, vpsn, vsize,
            vleft, vhigh, acked, none_queued, empty, repair, decide_false, waiting, first, vgen, vdue,
            Bool.not_false, Bool.false_eq_true, ite_false, ite_true, selectiveConfig, senderConfig, price,
            ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true]
        · refine {f with order := by dsimp only; omega, high := by dsimp only; omega, span := by dsimp only; omega, next := by dsimp only; rw [vedge], bytes := rfl, packets := by dsimp only; omega, ackedRing := ?_, repairRing := by dsimp only; rw [vhigh]; exact grown, count := by dsimp only; rw [vhigh, none_queued]; simp; omega, cursorHigh := by dsimp only; omega, first := ⟨fun _ => by dsimp only; omega, fun _ => sent⟩, ended := (fun dead => by rw [live] at dead; cases dead), timer := ?_, generation := fun _ => rfl}
          · dsimp only; rw [vhigh, ite_eq_left (by omega)]; exact ackedRing
          · dsimp only; simp only [live, true_and]; omega

end SelectiveProof
