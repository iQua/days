import Proof.Pfc.GridStatus
import Proof.Selective.Receiver

/-!
# Selective sender refinement for R25

Proves `is_complete`, `has_send_work`, `next_ordinal`, `fresh_window_bound`,
`selective_window_bound`, `selective_armed_status`, `settled_selective_status`,
`scalar.selective.settle_selective_sender`, `exhaust_selective_sender`,
`apply_selective_ack`, `apply_selective_nack`, `live_selective_timeout`,
`apply_selective_timeout`, and `RoceSelectiveSenderView.of` in `RustTime`
against `SelectiveSpec`.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce
  RustTime.roce_selective SelectiveSpec
open PfcControl.Grid (senderConfig status pacer widen_product window_bound_all machineBound machineWindow)

/-! ## Abstraction maps and sender invariant -/

/-- Build the independent-spec `Config` from extracted sender state and ACK size. -/
def selectiveConfig (r : RoceGenerator) (s : RoceSelectiveSenderState) (ackSize : Nat) : Config where
  sender := senderConfig r
  ackSizeBytes := ackSize
  reorderPackets := s.reorder_packets.val
  retryLimit := s.retry_limit.val

/-- Pacer projection matching `RoceSelectiveSenderView.of` and `SelectiveSpec.settleSelective`. -/
def selectivePacer (armed exhausted : Bool) (st : GeneratorStatus) : LeanGuard.Days.Roce.Pacer :=
  if armed then .armed
  else if exhausted then .parked
  else if status st = .stopped then .stopped
  else .parked

/-- Abstract `SelectiveSpec.SelectiveSenderState` projected from Rust generator + selective state. -/
def selectiveSenderState (g : FlowGeneratorState) (r : RoceGenerator)
    (s : RoceSelectiveSenderState) : SelectiveSenderState where
  unaOrd := s.una_ord.val
  highOrd := s.high_ord.val
  acked := sliceSet s.acked s.una_ord.val s.high_ord.val
  pendingRepairs := sliceSet s.pending_repairs s.una_ord.val s.high_ord.val
  timerGeneration := s.timer_generation.val
  activeTimer :=
    if s.active_timer_generation.val ≠ 0 then
      some ⟨r.rto_deadline_ns.val, s.active_timer_generation.val⟩
    else none
  retryCount := s.retry_count.val
  exhausted := s.exhausted
  creditQuanta := r.pacer.credit_quanta.val
  pacer := selectivePacer r.pacer_armed s.exhausted g.next_emission.status
  nextTickNs :=
    if selectivePacer r.pacer_armed s.exhausted g.next_emission.status = .parked then none
    else some g.next_emission.departure_time_ns.val
  status := status g.next_emission.status
  gridAnchorNs := r.pacer.first_pacing_time_ns.val
  firstSendTimeNs := s.first_send_time_ns.map UScalar.val

/-- Concrete invariant maintained by `validate::selective::state`/`timeout` and every
selective sender transition. -/
def SenderInv (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) : Prop :=
  0 < r.pacer.mtu_bytes.val ∧
  0 < r.pacer.total_bytes.val ∧
  0 < r.rto_ns.val ∧
  1 ≤ s.reorder_packets.val ∧
  s.reorder_packets.val ≤ maxReorderPackets ∧
  1 ≤ s.retry_limit.val ∧
  s.acked.length = bitmapWords s.reorder_packets.val ∧
  s.pending_repairs.length = bitmapWords s.reorder_packets.val ∧
  s.una_ord.val ≤ s.high_ord.val ∧
  s.high_ord.val ≤ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ∧
  s.high_ord.val - s.una_ord.val ≤ s.reorder_packets.val ∧
  r.snd_una.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val s.una_ord.val ∧
  r.next_psn.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val s.high_ord.val ∧
  g.bytes_emitted.val = r.next_psn.val ∧
  g.packets_emitted.val = s.high_ord.val ∧
  RingInv s.acked
    (if s.una_ord.val < s.high_ord.val then s.una_ord.val + 1 else s.una_ord.val)
    s.high_ord.val ∧
  RingInv s.pending_repairs s.una_ord.val s.high_ord.val ∧
  SliceDisjoint s.acked s.pending_repairs ∧
  s.pending_repair_count.val = (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).length ∧
  s.una_ord.val ≤ s.repair_cursor.val ∧
  s.repair_cursor.val ≤ s.high_ord.val ∧
  (s.pending_repair_count.val = 0 → s.repair_cursor.val = s.una_ord.val) ∧
  s.retry_count.val ≤ s.retry_limit.val ∧
  (s.exhausted = true →
    s.pending_repair_count.val = 0 ∧
    s.active_timer_generation.val = 0 ∧
    r.rto_deadline_ns.val = 0 ∧
    s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) ∧
  (s.active_timer_generation.val ≠ 0 ↔ s.exhausted = false ∧ s.una_ord.val < s.high_ord.val) ∧
  (s.active_timer_generation.val ≠ 0 → s.active_timer_generation.val = s.timer_generation.val) ∧
  (s.first_send_time_ns.isSome = true ↔ 0 < s.high_ord.val) ∧
  (r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val)

/-- Reachable cursor invariant: `repair_cursor` never skips past the minimum queued repair,
so `next_ordinal` always picks the strictly smallest pending repair. -/
def CursorLeMin (s : RoceSelectiveSenderState) : Prop :=
  ∀ x, mem x (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true →
    s.repair_cursor.val ≤ x

/-! ## Helper lemmas -/

theorem u64_checked_add_of_add {x y z : U64} (h : x + y = ok z) :
    U64.checked_add x y = some z := by
  simp only [U64.checked_add, core.num.checked_add_UScalar, h, Option.ofResult, Result.match.ok]

/-- The early return of a refused call. -/
theorem refused_call {T U : Type} (f : core.result.Result T Unit → Result U) :
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame Unit)
      (.Err ()) >>= f) = f (.Err ()) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
    core.convert.FromSame.from]

theorem u64_checked_add_none {x y : U64} (h : ¬ x.val + y.val ≤ U64.max) : U64.checked_add x y = none := by
  cases sum : U64.checked_add x y with
  | none => rfl
  | some z =>
    exfalso
    apply h
    have := U64.checked_add_bv_spec x y
    rw [sum] at this
    exact this.1

theorem SenderInv.acked_ring_full {g r s} (h : SenderInv g r s) :
    RingInv s.acked s.una_ord.val s.high_ord.val := by
  have hbw := bitmapWords_bounds h.2.2.2.1 h.2.2.2.2.1
  have hlen := h.2.2.2.2.2.2.1
  have hspan : s.high_ord.val - s.una_ord.val ≤ s.acked.length * 64 := by
    have := h.2.2.2.2.2.2.2.2.2.2.1; omega
  apply h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.weaken_lo _ hspan
  split <;> omega

theorem SenderInv.una_not_acked {g r s} (h : SenderInv g r s) :
    mem s.una_ord.val (sliceSet s.acked s.una_ord.val s.high_ord.val) = false := by
  have hbw := bitmapWords_bounds h.2.2.2.1 h.2.2.2.2.1
  have hlen := h.2.2.2.2.2.2.1
  have hring := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hspan : s.high_ord.val - s.una_ord.val ≤ s.acked.length * 64 := by
    have := h.2.2.2.2.2.2.2.2.2.2.1; omega
  rw [sliceSet_weaken_lo hring (by split <;> omega) hspan, mem_sliceSet _ _ _ _ hring.1]
  split
  · simp
  · simp; omega

theorem selective_packet_cost_refines (n : U64) :
    ∃ q, roce_selective.packet_cost n = ok q ∧ q.val = LeanGuard.Days.Roce.packetCost n.val := by
  have hn : (UScalar.cast .U128 n).val = n.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U128_numBits_eq]
    exact Nat.mod_eq_of_lt (by have := U64.le_max n; omega)
  obtain ⟨bits, hb, vb⟩ := success (U128.mul_spec (x := UScalar.cast .U128 n) (y := 8#u128) (by
    rw [hn, U128.max_eq]; change n.val * 8 ≤ _; have := U64.le_max n; omega))
  rw [hn] at vb; change bits.val = n.val * 8 at vb
  obtain ⟨q, hq, vq⟩ := success (U128.mul_spec (x := bits) (y := 1000000000#u128) (by
    rw [vb, U128.max_eq]; change n.val * 8 * 1000000000 ≤ _; have := U64.le_max n; omega))
  refine ⟨q, by simp only [roce_selective.packet_cost, lift, bind_ok, hb, hq], ?_⟩
  rw [vq, vb, Nat.mul_assoc]; rfl

private theorem list_head_of_min {l : List Nat} {x : Nat}
    (hs : isSortedNodup l = true) (hm : mem x l = true)
    (hmin : ∀ y, mem y l = true → x ≤ y) :
    ∃ rest, l = x :: rest := by
  cases l with
  | nil => simp [mem] at hm
  | cons a rest =>
    have ha_mem : mem a (a :: rest) = true := by simp [mem]
    have hxa : x ≤ a := hmin a ha_mem
    have hxin := (mem_iff_in x (a :: rest)).mp hm
    rcases List.mem_cons.mp hxin with rfl | hxr
    · exact ⟨rest, rfl⟩
    · have hlt := sortedNodup_lt_all hs x hxr
      omega

theorem frontier_mul_lt_total {mtu total ord : Nat}
    (hmtu : 0 < mtu) (hlt : ord < totalPackets mtu total) :
    ord * mtu < total := by
  unfold totalPackets at hlt
  have h1 : (ord + 1) * mtu ≤ total + mtu - 1 :=
    Nat.le_trans (Nat.mul_le_mul_right mtu hlt) (Nat.div_mul_le_self _ _)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem frontier_le_monotone {mtu total a b : Nat} (hle : a ≤ b) :
    frontierBytes mtu total a ≤ frontierBytes mtu total b := by
  unfold frontierBytes
  have := Nat.mul_le_mul_right mtu hle
  omega

theorem ordOfFrontier_of_aligned {mtu total psn : Nat}
    (hmtu : 0 < mtu) (hle : psn ≤ total) (halign : psn = total ∨ psn % mtu = 0) :
    ordOfFrontier mtu total psn ≤ totalPackets mtu total ∧
    frontierBytes mtu total (ordOfFrontier mtu total psn) = psn := by
  unfold ordOfFrontier frontierBytes
  by_cases heq : psn = total
  · subst heq
    simp only [↓reduceIte, Nat.le_refl, true_and]
    have hge : psn ≤ totalPackets mtu psn * mtu := by
      unfold totalPackets
      have hdm := Nat.div_add_mod (psn + mtu - 1) mtu
      have hlt := Nat.mod_lt (psn + mtu - 1) hmtu
      rw [Nat.mul_comm] at hdm; omega
    exact Nat.min_eq_right hge
  · have hmod : psn % mtu = 0 := halign.resolve_left heq
    have hmul : (psn / mtu) * mtu = psn := by
      have := Nat.div_add_mod psn mtu; rw [hmod, Nat.mul_comm] at this; omega
    simp only [heq, ↓reduceIte, hmul, Nat.min_eq_left hle, and_true]
    unfold totalPackets
    have h1 : (psn / mtu) * mtu ≤ total + mtu - 1 := by omega
    exact (Nat.le_div_iff_mul_le hmtu).mpr h1

/-! ## `is_complete`, `has_send_work`, `next_ordinal` -/

theorem is_complete_refines {g r s} {ackSize : Nat} (h : SenderInv g r s) :
    is_complete r s = ok (isComplete (selectiveConfig r s ackSize) (selectiveSenderState g r s)) := by
  obtain ⟨tp, htp, vtp⟩ := total_packets_refines r.pacer.mtu_bytes r.pacer.total_bytes h.1
  simp only [is_complete, htp, bind_ok, isComplete, selectiveConfig, selectiveSenderState,
    senderConfig, ge_iff_le, UScalar.le_equiv, vtp]

theorem has_send_work_refines {g r s} {ackSize : Nat} (h : SenderInv g r s) :
    has_send_work r s = ok (hasSendWork (selectiveConfig r s ackSize) (selectiveSenderState g r s)) := by
  obtain ⟨tp, htp, vtp⟩ := total_packets_refines r.pacer.mtu_bytes r.pacer.total_bytes h.1
  have hrc := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold has_send_work hasSendWork
  rw [is_complete_refines (ackSize := ackSize) h]
  simp only [isComplete, selectiveConfig, selectiveSenderState, senderConfig, bind_ok]
  cases hexh : s.exhausted
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    by_cases hcomp : s.una_ord.val ≥ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val
    · simp [hcomp]
    · simp only [hcomp, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
        gt_iff_lt, UScalar.lt_equiv, show (0#u32).val = 0 from rfl, hrc]
      by_cases hpos : 0 < (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).length
      · have hne : (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).isEmpty = false := by
          cases hl : sliceSet s.pending_repairs s.una_ord.val s.high_ord.val
          · simp [hl] at hpos
          · rfl
        simp [hpos, hne]
      · have hemp : (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).isEmpty = true := by
          cases hl : sliceSet s.pending_repairs s.una_ord.val s.high_ord.val
          · rfl
          · simp [hl] at hpos
        by_cases hlt : s.high_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val <;>
          simp [hpos, hemp, htp, vtp, hlt]
  · simp

theorem next_ordinal_spec {g r s} (h : SenderInv g r s) :
    ∃ o, next_ordinal r s = ok o ∧
      match o with
      | none =>
          s.exhausted = true ∨
            s.una_ord.val ≥ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ∨
            (s.pending_repair_count.val = 0 ∧
              s.high_ord.val ≥ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val)
      | some ord =>
          s.exhausted = false ∧
          s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ∧
          if 0 < s.pending_repair_count.val then
            mem ord.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true ∧
            (CursorLeMin s → ∀ x, mem x (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true → ord.val ≤ x)
          else
            ord = s.high_ord ∧ s.high_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
  have hrep_ring := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcur_lo := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcur_hi := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold next_ordinal
  cases hexh : s.exhausted
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [is_complete_refines (ackSize := 32) h]
    simp only [isComplete, selectiveConfig, selectiveSenderState, senderConfig, bind_ok]
    by_cases hcomp : s.una_ord.val ≥ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val
    · simp only [hcomp, decide_true, ↓reduceIte]
      exact ⟨none, rfl, Or.inr (Or.inl trivial)⟩
    · simp only [hcomp, decide_false, Bool.false_eq_true, ↓reduceIte,
        gt_iff_lt, UScalar.lt_equiv, show (0#u32).val = 0 from rfl]
      by_cases hpos : 0 < s.pending_repair_count.val
      · simp only [hpos, ↓reduceIte]
        have hnotlt : ¬ s.repair_cursor.val < s.una_ord.val := by omega
        simp only [hnotlt, ↓reduceIte, bind_ok]
        obtain ⟨o1, ho1, hspec1⟩ := ring_find_first_set_refines s.pending_repairs s.repair_cursor s.high_ord
          hrep_ring hcur_lo (Nat.le_refl _)
        simp only [ho1, bind_ok]
        cases o1 with
        | some ord =>
          refine ⟨some ord, rfl, trivial, by omega, ?_⟩
          refine ⟨hspec1.2.2.1, fun hcm x hx => ?_⟩
          by_cases hlt : x < ord.val
          · have hge := hcm x hx
            have hf := hspec1.2.2.2 x hge hlt
            rw [hx] at hf; simp at hf
          · omega
        | none =>
          obtain ⟨o2, ho2, hspec2⟩ := ring_find_first_set_refines s.pending_repairs s.una_ord s.high_ord
            hrep_ring (Nat.le_refl _) (Nat.le_refl _)
          cases o2 with
          | none =>
            exfalso
            cases hl : sliceSet s.pending_repairs s.una_ord.val s.high_ord.val with
            | nil => rw [hl] at hrc; simp at hrc; omega
            | cons a rest =>
              have hma : mem a (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true := by
                rw [hl]; simp [mem]
              have hma2 := hma
              rw [mem_sliceSet _ _ _ _ hrep_ring.1] at hma2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hma2
              have hf := hspec2 a hma2.1.1 hma2.1.2
              rw [hma] at hf; simp at hf
          | some ord =>
            refine ⟨some ord, ho2, trivial, by omega, ?_⟩
            refine ⟨hspec2.2.2.1, fun _ x hx => ?_⟩
            by_cases hlt : x < ord.val
            · have hx2 := hx
              rw [mem_sliceSet _ _ _ _ hrep_ring.1] at hx2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hx2
              have hf := hspec2.2.2.2 x hx2.1.1 hlt
              rw [hx] at hf; simp at hf
            · omega
      · simp only [hpos, ↓reduceIte]
        obtain ⟨tp, htp, vtp⟩ := total_packets_refines r.pacer.mtu_bytes r.pacer.total_bytes h.1
        simp only [htp, bind_ok, vtp]
        by_cases hlt : s.high_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val
        · simp only [hlt, ↓reduceIte]
          exact ⟨some s.high_ord, rfl, trivial, by omega, by simp⟩
        · simp only [hlt, ↓reduceIte]
          exact ⟨none, rfl, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  · simp only [↓reduceIte]
    exact ⟨none, rfl, Or.inl trivial⟩

theorem next_ordinal_refines {g r s} {ackSize : Nat} (h : SenderInv g r s) (hcm : CursorLeMin s) :
    ∃ o, next_ordinal r s = ok o ∧
      o.map UScalar.val = nextOrdinal (selectiveConfig r s ackSize) (selectiveSenderState g r s) := by
  obtain ⟨o, ho, hspec⟩ := next_ordinal_spec h
  have hrc := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨o, ho, ?_⟩
  unfold nextOrdinal isComplete selectiveConfig selectiveSenderState senderConfig
  cases o with
  | none =>
    simp only [Option.map_none]
    rcases hspec with hexh | hcomp | ⟨hrc0, hhi⟩
    · simp [hexh]
    · simp [hcomp]
    · have hemp : sliceSet s.pending_repairs s.una_ord.val s.high_ord.val = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      split
      · rfl
      · simp [hemp, show ¬ s.high_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val by omega]
  | some ord =>
    obtain ⟨hexh, hnotcomp, hbody⟩ := hspec
    have hnot_or : ¬ (s.exhausted = true ∨ s.una_ord.val ≥ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) := by
      simp [hexh]; omega
    simp only [Option.map_some, hexh, show ¬ s.una_ord.val ≥ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val by omega,
      decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : 0 < s.pending_repair_count.val
    · simp only [hpos, ↓reduceIte] at hbody
      obtain ⟨rest, hlist⟩ := list_head_of_min (sliceSet_sorted _ _ _) hbody.1 (hbody.2 hcm)
      simp [hlist]
    · simp only [hpos, ↓reduceIte] at hbody
      have hemp : sliceSet s.pending_repairs s.una_ord.val s.high_ord.val = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      simp [hemp, hbody.1, hbody.2]

/-! ## `fresh_window_bound`, `selective_window_bound`, `selective_armed_status`, `settled_selective_status` -/

theorem fresh_window_bound_refines {g r s} {ackSize : Nat} (h : SenderInv g r s)
    (hpend : s.high_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) :
    fresh_window_bound r s =
      ok (freshWindowBound (selectiveConfig r s ackSize) r.controller.current_rate_bps.val
        (selectiveSenderState g r s)) := by
  have hw64 : (core.convert.num.FromU64U32.from s.reorder_packets).val = s.reorder_packets.val := by
    simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth,
      UScalarTy.U64_numBits_eq]
    change s.reorder_packets.val % 2 ^ 64 = s.reorder_packets.val
    have := h.2.2.2.2.1; unfold maxReorderPackets at this
    exact Nat.mod_eq_of_lt (by omega)
  have hle_uh := h.2.2.2.2.2.2.2.2.1
  obtain ⟨diff, hdiff, vdiff, _⟩ := success (U64.sub_spec (x := s.high_ord) (y := s.una_ord) hle_uh)
  unfold fresh_window_bound freshWindowBound
  simp only [lift, hdiff, bind_ok, ge_iff_le, UScalar.le_equiv, vdiff, hw64,
    selectiveConfig, selectiveSenderState, senderConfig]
  by_cases hreord : s.reorder_packets.val ≤ s.high_ord.val - s.una_ord.val
  · simp [hreord, show s.una_ord.val + s.reorder_packets.val ≤ s.high_ord.val by omega]
  · simp only [hreord, ↓reduceIte, show ¬ s.una_ord.val + s.reorder_packets.val ≤ s.high_ord.val by omega,
      decide_false, Bool.false_or]
    rw [window_bound_all]
    congr 1
    simp only [machineBound, machineWindow, LeanGuard.Days.Roce.window, senderConfig]
    have hnext_eq := h.2.2.2.2.2.2.2.2.2.2.2.2.1
    have huna_eq := h.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hnext_eq, huna_eq]
    by_cases hwin0 : r.window_bytes.val = 0
    · simp [hwin0]
    · by_cases hvar : r.variable_window = true
      · have hmax_pos := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hvar
        have hd := max_eq_left (show 1 ≤ r.controller.config.maximum_rate_bps.val by omega)
        have hlt_tot : frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val s.high_ord.val <
            r.pacer.total_bytes.val := by
          unfold frontierBytes
          have := frontier_mul_lt_total h.1 hpend
          omega
        have hlt_max : frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val s.high_ord.val <
            LeanGuard.Days.Roce.maxU64 :=
          Nat.lt_of_lt_of_le hlt_tot (U64.le_max r.pacer.total_bytes)
        simp only [hwin0, hvar, ↓reduceIte, hd, Option.any_some, LeanGuard.Days.Roce.maxU64] at hlt_max ⊢
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        omega
      · simp [hwin0, hvar]

/-- Repairs are NEVER window-blocked; fresh packets match `SelectiveSpec.selectiveWindowBound`. -/
theorem selective_window_bound_refines {g r s} {ackSize : Nat} (h : SenderInv g r s) :
    selective_window_bound r s =
      ok (selectiveWindowBound (selectiveConfig r s ackSize) r.controller.current_rate_bps.val
        (selectiveSenderState g r s)) := by
  have hrc := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold selective_window_bound selectiveWindowBound
  simp only [UScalar.eq_equiv, show (0#u32).val = 0 from rfl, hrc,
    selectiveConfig, selectiveSenderState, senderConfig]
  by_cases hemp : (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).length = 0
  · have hise : (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).isEmpty = true := by
      cases hl : sliceSet s.pending_repairs s.una_ord.val s.high_ord.val <;> simp_all
    obtain ⟨tp, htp, vtp⟩ := total_packets_refines r.pacer.mtu_bytes r.pacer.total_bytes h.1
    simp only [hemp, hise, ↓reduceIte, Bool.true_and, htp, bind_ok, UScalar.lt_equiv, vtp]
    by_cases hlt : s.high_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val
    · simp only [hlt, ↓reduceIte, decide_true, Bool.true_and]
      simpa [selectiveConfig, selectiveSenderState, senderConfig] using
        fresh_window_bound_refines (ackSize := ackSize) h hlt
    · simp [hlt]
  · have hise : (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).isEmpty = false := by
      cases hl : sliceSet s.pending_repairs s.una_ord.val s.high_ord.val <;> simp_all
    simp [hemp, hise]

theorem selective_armed_status_refines {g r s} {ackSize : Nat}
    (h : SenderInv g r s) (hcm : CursorLeMin s) :
    ∃ st, selective_armed_status r s = ok st ∧
      status st = selectiveArmedStatus (selectiveConfig r s ackSize)
        r.controller.current_rate_bps.val (selectiveSenderState g r s) := by
  obtain ⟨o, ho, hmap⟩ := next_ordinal_refines (ackSize := ackSize) h hcm
  obtain ⟨o', ho', hspec⟩ := next_ordinal_spec h
  rw [ho, Result.ok.injEq] at ho'; cases ho'
  unfold selective_armed_status selectiveArmedStatus
  rw [ho, ← hmap]
  simp only [bind_ok]
  cases o with
  | none => exact ⟨.Blocked, rfl, rfl⟩
  | some ord =>
    simp only [Option.map_some]
    rw [selective_window_bound_refines (ackSize := ackSize) h]
    simp only [bind_ok]
    by_cases hwb : selectiveWindowBound (selectiveConfig r s ackSize) r.controller.current_rate_bps.val
        (selectiveSenderState g r s) = true
    · simp only [hwb, ↓reduceIte]
      exact ⟨.Blocked, rfl, rfl⟩
    · have hwbf : selectiveWindowBound (selectiveConfig r s ackSize) r.controller.current_rate_bps.val
          (selectiveSenderState g r s) = false := Bool.eq_false_iff.mpr hwb
      simp only [hwbf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨tick, htick, vtick⟩ := widen_product r.controller.current_rate_bps r.pacer.pacing_interval_ns
      have hord_lt_tp : ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
        obtain ⟨_, _, hbody⟩ := hspec
        by_cases hpos : 0 < s.pending_repair_count.val
        · simp only [hpos, ↓reduceIte] at hbody
          have hm := hbody.1
          rw [mem_sliceSet _ _ _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1] at hm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          have := h.2.2.2.2.2.2.2.2.2.1; omega
        · simp only [hpos, ↓reduceIte] at hbody
          rw [hbody.1]; exact hbody.2
      have hfit : ord.val * r.pacer.mtu_bytes.val ≤ r.pacer.total_bytes.val :=
        Nat.le_of_lt (frontier_mul_lt_total h.1 hord_lt_tp)
      obtain ⟨sz, hsz, vsz⟩ := size_of_ord_refines r.pacer.mtu_bytes r.pacer.total_bytes ord hfit
      simp only [lift, htick, hsz, bind_ok]
      have htick_eq : tick.val = LeanGuard.Days.Roce.tickCredit (senderConfig r) r.controller.current_rate_bps.val := by
        rw [vtick]; rfl
      have hmax_eq : U128.max = LeanGuard.Days.Roce.maxU128 := by rw [U128.max_eq]; rfl
      by_cases hle : r.pacer.credit_quanta.val + tick.val ≤ U128.max
      · obtain ⟨sum, hsum, vsum⟩ := success (U128.add_spec (x := r.pacer.credit_quanta) (y := tick) hle)
        have hchk : U128.checked_add r.pacer.credit_quanta tick = some sum := by
          simp only [U128.checked_add, core.num.checked_add_UScalar, hsum, Option.ofResult, Result.match.ok]
        obtain ⟨cost, hcost, vcost⟩ := selective_packet_cost_refines sz
        simp only [hchk, hcost, bind_ok, ge_iff_le, UScalar.le_equiv, vsum, vcost, vsz]
        by_cases hcov : LeanGuard.Days.Roce.packetCost
            (sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val ord.val) ≤
            r.pacer.credit_quanta.val + tick.val
        · refine ⟨.Scheduled, by simp [hcov], ?_⟩
          simp [status, selectiveConfig, selectiveSenderState, senderConfig,
            LeanGuard.Days.Roce.tickCredit, ← vtick, ← hmax_eq, hle, hcov]
        · refine ⟨.Blocked, by simp [hcov], ?_⟩
          simp [status, selectiveConfig, selectiveSenderState, senderConfig,
            LeanGuard.Days.Roce.tickCredit, ← vtick, ← hmax_eq, hle, hcov]
      · have hfail : r.pacer.credit_quanta + tick = fail .integerOverflow := by
          simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
          have hge : ¬ Add.add r.pacer.credit_quanta.val tick.val < 340282366920938463463374607431768211456 := by
            rw [U128.max_eq] at hle; change ¬ r.pacer.credit_quanta.val + tick.val < _; omega
          simp [hge]
        have hchk : U128.checked_add r.pacer.credit_quanta tick = none := by
          simp only [U128.checked_add, core.num.checked_add_UScalar, hfail, Option.ofResult, Result.match.fail]
        simp only [hchk, bind_ok, Bool.false_eq_true, ↓reduceIte]
        refine ⟨.Blocked, rfl, ?_⟩
        simp [status, selectiveConfig, selectiveSenderState, senderConfig,
          LeanGuard.Days.Roce.tickCredit, ← vtick, ← hmax_eq, hle]

theorem settled_selective_status_refines {g r s} {ackSize : Nat}
    (h : SenderInv g r s) (hcm : CursorLeMin s) (parked : GeneratorStatus) :
    ∃ st, settled_selective_status r s parked = ok st ∧
      status st = (settleSelective (selectiveConfig r s ackSize) r.controller.current_rate_bps.val
        (selectiveSenderState g r s) (status parked)).status := by
  unfold settled_selective_status settleSelective
  rw [is_complete_refines (ackSize := ackSize) h]
  simp only [bind_ok]
  by_cases hc : isComplete (selectiveConfig r s ackSize) (selectiveSenderState g r s) = true
  · simp only [hc, ↓reduceIte]; exact ⟨.Finished, rfl, rfl⟩
  · have hcf : isComplete (selectiveConfig r s ackSize) (selectiveSenderState g r s) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    cases harm : r.pacer_armed
    · simp only [Bool.false_eq_true, ↓reduceIte, selectiveSenderState, selectivePacer, harm]
      cases hexh : s.exhausted
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : (if status g.next_emission.status = .stopped then LeanGuard.Days.Roce.Pacer.stopped else .parked) ≠ .armed := by
          split <;> simp
        exact ⟨parked, rfl, by simp [hne]⟩
      · exact ⟨.Stopped, by simp, by simp [status]⟩
    · simp only [↓reduceIte, selectiveSenderState, selectivePacer, harm]
      obtain ⟨st, hst, vst⟩ := selective_armed_status_refines (ackSize := ackSize) h hcm
      exact ⟨st, hst, by simpa [selectiveSenderState, selectivePacer, harm] using vst⟩

theorem settle_selective_sender_refines {g r s} {ackSize : Nat}
    (h : SenderInv g r s) (hcm : CursorLeMin s) (parked : GeneratorStatus) :
    ∃ g', scalar.selective.settle_selective_sender g r s parked = ok g' ∧
      status g'.next_emission.status =
        (settleSelective (selectiveConfig r s ackSize) r.controller.current_rate_bps.val
          (selectiveSenderState g r s) (status parked)).status ∧
      g'.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
      g'.feedback.unacknowledged_bytes.val = g.bytes_emitted.val - r.snd_una.val ∧
      g'.bytes_emitted = g.bytes_emitted ∧ g'.packets_emitted = g.packets_emitted := by
  obtain ⟨st, hst, vst⟩ := settled_selective_status_refines (ackSize := ackSize) h hcm parked
  have hle : r.snd_una.val ≤ g.bytes_emitted.val := by
    rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1]
    exact frontier_le_monotone h.2.2.2.2.2.2.2.2.1
  obtain ⟨out, hout, vout, _⟩ := success (U64.sub_spec (x := g.bytes_emitted) (y := r.snd_una) hle)
  exact ⟨{ g with
      next_emission := { g.next_emission with status := st }
      feedback := { g.feedback with outstanding_bytes := out, unacknowledged_bytes := out } },
    by simp only [scalar.selective.settle_selective_sender, hst, hout, bind_ok],
    vst, vout, vout, rfl, rfl⟩

/-! ## `exhaust_selective_sender` -/

theorem exhaust_loop (s : RoceSelectiveSenderState) :
    ∃ pr', exhaust_selective_sender_loop s 0#usize =
        ok (s.flow, s.reorder_packets, s.retry_limit, s.una_ord, s.high_ord, s.acked,
          pr', s.timer_generation, s.active_timer_generation, s.retry_count, s.exhausted, s.first_send_time_ns) ∧
      pr'.length = s.pending_repairs.length ∧ ∀ w < pr'.length, wordVal pr' w = 0 := by
  -- Loop zeroes `s.pending_repairs`:
  have hloop : ∀ k (st : RoceSelectiveSenderState) (i : Usize),
      st.pending_repairs.length = s.pending_repairs.length →
      st.pending_repairs.length - i.val = k → i.val ≤ st.pending_repairs.length →
      st.flow = s.flow ∧ st.reorder_packets = s.reorder_packets ∧ st.retry_limit = s.retry_limit ∧
      st.una_ord = s.una_ord ∧ st.high_ord = s.high_ord ∧ st.acked = s.acked ∧
      st.timer_generation = s.timer_generation ∧ st.active_timer_generation = s.active_timer_generation ∧
      st.retry_count = s.retry_count ∧ st.exhausted = s.exhausted ∧ st.first_send_time_ns = s.first_send_time_ns →
      (∀ w < i.val, wordVal st.pending_repairs w = 0) →
      ∃ pr', exhaust_selective_sender_loop st i =
          ok (s.flow, s.reorder_packets, s.retry_limit, s.una_ord, s.high_ord, s.acked,
            pr', s.timer_generation, s.active_timer_generation, s.retry_count, s.exhausted, s.first_send_time_ns) ∧
        pr'.length = s.pending_repairs.length ∧ ∀ w < pr'.length, wordVal pr' w = 0 := by
    intro k
    induction k with
    | zero =>
      intro st i hlen hk hi hf hz
      rw [exhaust_selective_sender_loop]
      have hnot : ¬ i < Slice.len st.pending_repairs := by rw [UScalar.lt_equiv, Slice.len_val]; omega
      simp only [hnot, ↓reduceIte, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
        hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2]
      exact ⟨st.pending_repairs, rfl, hlen, fun w hw => hz w (by omega)⟩
    | succ k ih =>
      intro st i hlen hk hi hf hz
      have hlt : i.val < st.pending_repairs.length := by omega
      have hlt' : i < Slice.len st.pending_repairs := by rw [UScalar.lt_equiv, Slice.len_val]; exact hlt
      rw [exhaust_selective_sender_loop]
      obtain ⟨pr1, hupd, hupd_eq⟩ := success (Slice.update_spec st.pending_repairs i 0#u64 hlt)
      have hlen1 : pr1.length = st.pending_repairs.length := by rw [hupd_eq, Slice.set_length]
      have hval1 : pr1.val = st.pending_repairs.val.set i.val 0#u64 := by rw [hupd_eq, Slice.set_val_eq]
      obtain ⟨i1, hi1, vi1⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
        have := (Slice.len st.pending_repairs).hBounds; rw [Slice.len_val] at this; scalar_tac))
      rw [show (1#usize).val = 1 from rfl] at vi1
      simp only [hlt', ↓reduceIte, hupd, hi1, bind_ok]
      apply ih { st with pending_repairs := pr1 } i1 (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hf
      intro w hw
      have hltw : w < pr1.val.length := by rw [← Slice.length, hlen1]; omega
      unfold wordVal; simp only [List.getElem?_eq_getElem hltw, Option.map_some, Option.getD_some]
      simp only [hval1, List.getElem_set]
      by_cases hwi : i.val = w
      · simp [hwi]
      · simp only [hwi, ↓reduceIte]
        have hltw_old : w < st.pending_repairs.val.length := by rw [← Slice.length]; omega
        have hzw := hz w (by omega)
        simp only [wordVal, List.getElem?_eq_getElem hltw_old, Option.map_some, Option.getD_some] at hzw
        exact hzw
  exact hloop s.pending_repairs.length s 0#usize rfl (by simp) (by simp)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ h => by simp [show (0#usize).val = 0 from rfl] at h)

/-- `exhaust_selective_sender`, with every field of the state that it returns. -/
theorem exhaust_selective_sender_full {g r s} (h : SenderInv g r s) (cancelActive : Bool)
    (hnotcomp : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val)
    (hgenFit : s.timer_generation.val + 1 ≤ U64.max) :
    ∃ superseded r' s',
      exhaust_selective_sender r s cancelActive = ok (.Ok superseded, r', s') ∧
      SenderInv g r' s' ∧
      CursorLeMin s' ∧
      s'.exhausted = true ∧
      s'.una_ord = s.una_ord ∧
      s'.high_ord = s.high_ord ∧
      s'.acked = s.acked ∧
      sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val = [] ∧
      s'.pending_repair_count = 0#u32 ∧
      s'.repair_cursor = s.una_ord ∧
      s'.timer_generation.val = s.timer_generation.val + 1 ∧
      s'.active_timer_generation = 0#u64 ∧
      r'.rto_deadline_ns = 0#u64 ∧
      r'.window_parked = false ∧
      r'.snd_una = r.snd_una ∧
      r'.next_psn = r.next_psn ∧
      superseded = (if cancelActive && (s.active_timer_generation != 0#u64) then some r.rto_deadline_ns else none) ∧
      r' = {r with rto_deadline_ns := 0#u64, window_parked := false} ∧
      ∃ m gen, s' = {s with
        pending_repairs := m, pending_repair_count := 0#u32, repair_cursor := s.una_ord
        timer_generation := gen, active_timer_generation := 0#u64, exhausted := true} := by
  unfold exhaust_selective_sender
  obtain ⟨pr', hloopRun, hprLen, hprZero⟩ := exhaust_loop s
  obtain ⟨gen1, hgen1, vgen1⟩ := success (U64.add_spec (x := s.timer_generation) (y := 1#u64) hgenFit)
  rw [show (1#u64).val = 1 from rfl] at vgen1
  have hchk : U64.checked_add s.timer_generation 1#u64 = some gen1 := u64_checked_add_of_add hgen1
  set sup := if cancelActive && (s.active_timer_generation != 0#u64) then some r.rto_deadline_ns else none
  have hsup_ite : (if cancelActive then if s.active_timer_generation != 0#u64 then ok (r, some r.rto_deadline_ns)
      else ok (r, none) else ok (r, none)) = ok (r, sup) := by
    dsimp only [sup]; cases cancelActive <;> cases (s.active_timer_generation != 0#u64) <;> rfl
  simp only [hloopRun, bind_ok, uncurry_apply_pair, hsup_ite, lift, hchk, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch]
  have hring_pr : RingInv pr' s.una_ord.val s.high_ord.val :=
    ⟨by rw [hprLen]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
     by rw [hprLen]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1,
     h.2.2.2.2.2.2.2.2.1, by rw [hprLen]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1,
     fun w hw b hb hset => by have := hprZero w hw; simp [sliceBit, this, bitAt] at hset⟩
  have hdisj' : SliceDisjoint s.acked pr' :=
    ⟨by rw [hprLen]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
     fun w hw b hb => by have := hprZero w (by rw [hprLen, ← h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1]; exact hw); simp [sliceBit, this, bitAt]⟩
  have hemp : sliceSet pr' s.una_ord.val s.high_ord.val = [] := by
    apply sortedNodup_ext (sliceSet_sorted _ _ _) rfl
    intro x; rw [mem_sliceSet _ _ _ _ hring_pr.1]
    have := hprZero ((x / 64) % pr'.length) (Nat.mod_lt _ hring_pr.1)
    simp [sliceBit, this, bitAt, mem]
  let r' : RoceGenerator := { r with rto_deadline_ns := 0#u64, window_parked := false }
  let s' : RoceSelectiveSenderState :=
    { flow := s.flow
      reorder_packets := s.reorder_packets
      retry_limit := s.retry_limit
      una_ord := s.una_ord
      high_ord := s.high_ord
      acked := s.acked
      pending_repairs := pr'
      pending_repair_count := 0#u32
      repair_cursor := s.una_ord
      timer_generation := gen1
      active_timer_generation := 0#u64
      retry_count := s.retry_count
      exhausted := true
      first_send_time_ns := s.first_send_time_ns }
  refine ⟨sup, r', s', rfl, ?_, fun x hx => by dsimp only [s'] at hx; rw [hemp] at hx; simp [mem] at hx,
    rfl, rfl, rfl, rfl, hemp, rfl, rfl, vgen1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, _, rfl⟩
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, by rw [hprLen]; exact h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hring_pr, hdisj',
    by rw [hemp]; rfl, Nat.le_refl _, h.2.2.2.2.2.2.2.2.1, fun _ => rfl,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun _ => ⟨rfl, rfl, rfl, hnotcomp⟩,
    by simp [s'], by simp [s'],
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem exhaust_selective_sender_refines {g r s} (h : SenderInv g r s) (cancelActive : Bool)
    (hnotcomp : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val)
    (hgenFit : s.timer_generation.val + 1 ≤ U64.max) :
    ∃ superseded r' s',
      exhaust_selective_sender r s cancelActive = ok (.Ok superseded, r', s') ∧
      SenderInv g r' s' ∧
      CursorLeMin s' ∧
      s'.exhausted = true ∧
      s'.una_ord = s.una_ord ∧
      s'.high_ord = s.high_ord ∧
      s'.acked = s.acked ∧
      sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val = [] ∧
      s'.pending_repair_count = 0#u32 ∧
      s'.repair_cursor = s.una_ord ∧
      s'.timer_generation.val = s.timer_generation.val + 1 ∧
      s'.active_timer_generation = 0#u64 ∧
      r'.rto_deadline_ns = 0#u64 ∧
      r'.window_parked = false ∧
      r'.snd_una = r.snd_una ∧
      r'.next_psn = r.next_psn ∧
      superseded = (if cancelActive && (s.active_timer_generation != 0#u64) then some r.rto_deadline_ns else none) := by
  obtain ⟨superseded, r', s', run, inv, cur, a, b, c, d, e, f, k, l, m, n, o, p, q, t, -⟩ :=
    exhaust_selective_sender_full h cancelActive hnotcomp hgenFit
  exact ⟨superseded, r', s', run, inv, cur, a, b, c, d, e, f, k, l, m, n, o, p, q, t⟩

/-! ## `apply_selective_ack` (OR-only positive evidence, repair cancellation, timer reset iff `una` advances) -/

/-- Core body of `apply_selective_ack` after validating `cack_ord`, `trigger_ord`, `sack_base_ord`,
and `legal_ack_anchor`. Factored so both the `acknowledgment = total_bytes` and
`acknowledgment % mtu_bytes = 0` branches share one proof. -/
theorem apply_selective_ack_core {g r s} (h : SenderInv g r s) (hcm : CursorLeMin s)
    (hdr : RoceSelectiveAckHeader) (cackU trigU sackBaseU nowNs : U64)
    (hleg : legalAckAnchor cackU.val trigU.val sackBaseU.val s.high_ord.val s.reorder_packets.val = true) :
    let baseUna := max s.una_ord.val cackU.val
    let rawEv := insertOrd trigU.val (decodeSackBits sackBaseU.val hdr.sack_bitmap.val)
    let inFlight := rawEv.filter (fun x => decide (baseUna ≤ x ∧ x < s.high_ord.val))
    let merged := unionOrd (filterGe baseUna (sliceSet s.acked s.una_ord.val s.high_ord.val)) inFlight
    let cp := closePrefix baseUna s.high_ord.val merged
    ∃ (res : core.result.Result (Option SelectiveAckUpdate) Unit) (r' : RoceGenerator) (s' : RoceSelectiveSenderState),
      (if s.exhausted then
        ok (core.result.Result.Ok (E := Unit) (some
          ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
             una_advanced := false, superseded_deadline_ns := none, armed_deadline_ns := none } : SelectiveAckUpdate)), r, s)
       else do
        let (i2, sA, sR, i3) ←
          if cackU > s.una_ord then do
            let (_, s2) ← ring_clear_range s.acked s.una_ord cackU
            let (cleared_repairs, s3) ← ring_clear_range s.pending_repairs s.una_ord cackU
            let i4 ← s.pending_repair_count - cleared_repairs
            ok (cackU, s2, s3, i4)
          else ok (s.una_ord, s.acked, s.pending_repairs, s.pending_repair_count)
        let (s2, s3, i4) ←
          if trigU >= i2 then
            if trigU < s.high_ord then do
              let (_, s4) ← ring_set sA trigU
              let (b1, s5) ← ring_clear sR trigU
              let i5 ← if b1 then i3 - 1#u32 else ok i3
              ok (s4, s5, i5)
            else ok (sA, sR, i3)
          else ok (sA, sR, i3)
        let (s4, s5, i5) ← ring_or_sack s2 s3 i4 sackBaseU hdr.sack_bitmap i2 s.high_ord
        let (new_una_ord, s6) ← ring_close_prefix s4 i2 s.high_ord
        let (i6, s7, i7) ←
          if new_una_ord > i2 then do
            let (cleared, s8) ← ring_clear_range s5 i2 new_una_ord
            let i8 ← i5 - cleared
            ok (new_una_ord, s8, i8)
          else ok (i2, s5, i5)
        let i8 ← frontier_bytes r.pacer.mtu_bytes r.pacer.total_bytes i6
        let i9 ← if i7 = 0#u32 then ok i6 else if s.repair_cursor < i6 then ok i6 else ok s.repair_cursor
        if i6 > s.una_ord then do
          let superseded_deadline_ns ← if s.una_ord < s.high_ord then ok (some r.rto_deadline_ns) else ok none
          let o2 ← lift (U64.checked_add s.timer_generation 1#u64)
          let r0 ← core.option.Option.ok_or o2 ()
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
          match cf with
          | .Continue val =>
            if i6 < s.high_ord then do
              let o3 ← lift (U64.checked_add nowNs r.rto_ns)
              let r1 ← core.option.Option.ok_or o3 ()
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | .Continue val1 =>
                ok (core.result.Result.Ok (E := Unit) (some
                  ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
                     una_advanced := (i6 > s.una_ord), superseded_deadline_ns, armed_deadline_ns := some val1 } : SelectiveAckUpdate)),
                  { r with snd_una := i8, rto_deadline_ns := val1 },
                  { s with
                    una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                    repair_cursor := i9, timer_generation := val, active_timer_generation := val, retry_count := 0#u32 })
              | .Break residual =>
                let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (Option SelectiveAckUpdate) (core.convert.FromSame Unit) residual
                ok (r2, { r with snd_una := i8 },
                  { s with
                    una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                    repair_cursor := i9, timer_generation := val, retry_count := 0#u32 })
            else
              ok (core.result.Result.Ok (E := Unit) (some
                ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
                   una_advanced := (i6 > s.una_ord), superseded_deadline_ns, armed_deadline_ns := none } : SelectiveAckUpdate)),
                { r with snd_una := i8, rto_deadline_ns := 0#u64 },
                { s with
                  una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                  repair_cursor := i9, timer_generation := val, active_timer_generation := 0#u64, retry_count := 0#u32 })
          | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option SelectiveAckUpdate) (core.convert.FromSame Unit) residual
            ok (r1, { r with snd_una := i8 },
              { s with
                una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                repair_cursor := i9, retry_count := 0#u32 })
        else
          ok (core.result.Result.Ok (E := Unit) (some
            ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
               una_advanced := (i6 > s.una_ord), superseded_deadline_ns := none, armed_deadline_ns := none } : SelectiveAckUpdate)),
            { r with snd_una := i8 },
            { s with
              una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
              repair_cursor := i9 })) = ok (res, r', s') ∧
      ((res = .Err () ∧ ¬(s.timer_generation.val + 1 ≤ U64.max ∧ nowNs.val + r.rto_ns.val ≤ U64.max)) ∨
      ∃ upd, res = .Ok (some upd) ∧ upd.old_snd_una = r.snd_una ∧ SenderInv g r' s' ∧
      CursorLeMin s' ∧
      (if s.exhausted then r' = r ∧ s' = s ∧ upd.una_advanced = false ∧
          upd.superseded_deadline_ns = none ∧ upd.armed_deadline_ns = none
       else
        s'.una_ord.val = cp.1 ∧
        r'.snd_una.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val cp.1 ∧
        s'.high_ord = s.high_ord ∧
        sliceSet s'.acked s'.una_ord.val s'.high_ord.val = cp.2 ∧
        sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val =
          diffOrd (filterGe cp.1 (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) cp.2 ∧
        upd.una_advanced = decide (cp.1 > s.una_ord.val) ∧
        (cp.1 > s.una_ord.val →
          s'.retry_count = 0#u32 ∧
          s'.timer_generation.val = s.timer_generation.val + 1 ∧
          (if cp.1 < s.high_ord.val then
            s'.active_timer_generation = s'.timer_generation ∧
            r'.rto_deadline_ns.val = nowNs.val + r.rto_ns.val ∧
            upd.armed_deadline_ns = some r'.rto_deadline_ns
           else
            s'.active_timer_generation = 0#u64 ∧
            r'.rto_deadline_ns = 0#u64 ∧
            upd.armed_deadline_ns = none)) ∧
        (cp.1 = s.una_ord.val →
          s'.retry_count = s.retry_count ∧
          s'.timer_generation = s.timer_generation ∧
          s'.active_timer_generation = s.active_timer_generation ∧
          r'.rto_deadline_ns = r.rto_deadline_ns ∧
          upd.superseded_deadline_ns = none ∧
          upd.armed_deadline_ns = none) ∧
        (cp.1 > s.una_ord.val → upd.superseded_deadline_ns =
          (if s.una_ord < s.high_ord then some r.rto_deadline_ns else none)) ∧
        (∃ a b, r' = {r with snd_una := a, rto_deadline_ns := b}) ∧
        ∃ a b m n c i j k, s' = {s with
          una_ord := a, acked := b, pending_repairs := m, pending_repair_count := n, repair_cursor := c
          timer_generation := i, active_timer_generation := j, retry_count := k})) := by
  cases hexh : s.exhausted
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hack_full := h.acked_ring_full
    have hrep_ring := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdisj0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hrc0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [legalAckAnchor, Bool.and_eq_true, decide_eq_true_eq] at hleg
    have hcack_le_hi : cackU.val ≤ s.high_ord.val := hleg.1.1.1.1.1
    -- Step 1: advance baseUna to `max una_ord cack_ord`, clearing `[una_ord, baseUna)` from both bitmaps.
    have hstep1 : ∃ (baseU : U64) (sA sR : Slice U64) (rc1 : U32),
        (if cackU > s.una_ord then do
           let (_, s2) ← ring_clear_range s.acked s.una_ord cackU
           let (cleared_repairs, s3) ← ring_clear_range s.pending_repairs s.una_ord cackU
           let i4 ← s.pending_repair_count - cleared_repairs
           ok (cackU, s2, s3, i4)
         else ok (s.una_ord, s.acked, s.pending_repairs, s.pending_repair_count)) = ok (baseU, sA, sR, rc1) ∧
        baseU.val = max s.una_ord.val cackU.val ∧
        sA.length = s.acked.length ∧ sR.length = s.pending_repairs.length ∧
        RingInv sA baseU.val s.high_ord.val ∧ RingInv sR baseU.val s.high_ord.val ∧
        SliceDisjoint sA sR ∧
        sliceSet sA baseU.val s.high_ord.val = filterGe baseU.val (sliceSet s.acked s.una_ord.val s.high_ord.val) ∧
        sliceSet sR baseU.val s.high_ord.val = filterGe baseU.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) ∧
        rc1.val = (sliceSet sR baseU.val s.high_ord.val).length := by
      by_cases hgt : s.una_ord.val < cackU.val
      · have hgt' : cackU > s.una_ord := hgt
        obtain ⟨_, sA, hca, hlena, hringa, hseta, _⟩ :=
          ring_clear_range_refines s.acked s.una_ord cackU hack_full rfl (Nat.le_of_lt hgt)
        obtain ⟨clR, sR, hcr, hlenr, hringr, hsetr, hcntR⟩ :=
          ring_clear_range_refines s.pending_repairs s.una_ord cackU hrep_ring rfl (Nat.le_of_lt hgt)
        have hmin : min cackU.val s.high_ord.val = cackU.val := Nat.min_eq_left hcack_le_hi
        rw [hmin] at hringa hseta hringr hsetr hcntR
        obtain ⟨rc1, hrc1, vrc1, _⟩ := success (U32.sub_spec (x := s.pending_repair_count) (y := clR) (by omega))
        have hd1 : SliceDisjoint sA sR := by
          have hd0len := hdisj0.1
          refine ⟨by omega, fun wi hwi bi hbi => ?_⟩
          cases hba : sliceBit sA wi bi
          · simp
          · cases hbr : sliceBit sR wi bi
            · simp
            · exfalso
              obtain ⟨xa, hxa1, hxa2, hxaw, hxab⟩ := hringa.2.2.2.2 wi hwi bi hbi hba
              obtain ⟨xr, hxr1, hxr2, hxrw, hxrb⟩ := hringr.2.2.2.2 wi (by omega) bi hbi hbr
              have hma : mem xa (sliceSet sA cackU.val s.high_ord.val) = true := by
                rw [mem_sliceSet _ _ _ _ hringa.1, hxaw, hxab]; simp [hxa1, hxa2, hba]
              have hmr : mem xr (sliceSet sR cackU.val s.high_ord.val) = true := by
                rw [mem_sliceSet _ _ _ _ hringr.1, hxrw, hxrb]; simp [hxr1, hxr2, hbr]
              have heq := no_alias_after_wrap hringa.1 hringa.2.2.2.1 hxa1 hxa2 hxr1 hxr2
                (by rw [hxaw, ← hxrw, hlena, hlenr, hdisj0.1]) (hxab.trans hxrb.symm)
              subst heq
              rw [hseta, mem_filterGe] at hma; rw [hsetr, mem_filterGe] at hmr
              have hf := sliceSet_disjoint_of_SliceDisjoint hack_full hdisj0 xa
                ((Bool.and_eq_true _ _ |>.mp hma).2)
              rw [(Bool.and_eq_true _ _ |>.mp hmr).2] at hf; simp at hf
        exact ⟨cackU, sA, sR, rc1, by simp [hgt', hca, hcr, hrc1], by omega, hlena, hlenr,
          hringa, hringr, hd1, hseta, hsetr, by omega⟩
      · have hnot : ¬ cackU > s.una_ord := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
        have hfg : ∀ (ws : Slice U64), RingInv ws s.una_ord.val s.high_ord.val →
            sliceSet ws s.una_ord.val s.high_ord.val = filterGe s.una_ord.val (sliceSet ws s.una_ord.val s.high_ord.val) := by
          intro ws hws
          apply sortedNodup_ext (sliceSet_sorted _ _ _) (filterGe_sorted _ (sliceSet_sorted _ _ _))
          intro x; rw [mem_filterGe, mem_sliceSet _ _ _ _ hws.1]
          by_cases hxr : s.una_ord.val ≤ x ∧ x < s.high_ord.val <;> simp [hxr]
        exact ⟨s.una_ord, s.acked, s.pending_repairs, s.pending_repair_count, by simp [hnot], by omega,
          rfl, rfl, hack_full, hrep_ring, hdisj0, hfg _ hack_full, hfg _ hrep_ring, hrc0⟩
    obtain ⟨baseU, sA1, sR1, rc1, hrun1, vbase, hlena1, hlenr1, hringa1, hringr1, hdisj1, hseta1, hsetr1, hrc1⟩ := hstep1
    -- Step 2: insert `trigU` into `sA1` and cancel from `sR1` if `baseU ≤ trigU < high_ord`.
    have hstep2 : ∃ (sA2 sR2 : Slice U64) (rc2 : U32),
        (if trigU >= baseU then
           if trigU < s.high_ord then do
             let (_, s4) ← ring_set sA1 trigU
             let (b1, s5) ← ring_clear sR1 trigU
             let i5 ← if b1 then rc1 - 1#u32 else ok rc1
             ok (s4, s5, i5)
           else ok (sA1, sR1, rc1)
         else ok (sA1, sR1, rc1)) = ok (sA2, sR2, rc2) ∧
        sA2.length = s.acked.length ∧ sR2.length = s.pending_repairs.length ∧
        RingInv sA2 baseU.val s.high_ord.val ∧ RingInv sR2 baseU.val s.high_ord.val ∧
        SliceDisjoint sA2 sR2 ∧
        (∀ x, mem x (sliceSet sA2 baseU.val s.high_ord.val) =
          (mem x (sliceSet sA1 baseU.val s.high_ord.val) ||
            decide (baseU.val ≤ trigU.val ∧ trigU.val < s.high_ord.val ∧ x = trigU.val))) ∧
        (∀ x, mem x (sliceSet sR2 baseU.val s.high_ord.val) =
          (mem x (sliceSet sR1 baseU.val s.high_ord.val) &&
            !decide (baseU.val ≤ trigU.val ∧ trigU.val < s.high_ord.val ∧ x = trigU.val))) ∧
        rc2.val = (sliceSet sR2 baseU.val s.high_ord.val).length := by
      have htr_lt : trigU.val < s.high_ord.val := hleg.1.1.1.1.2
      by_cases htr_ge : baseU.val ≤ trigU.val
      · have hge' : trigU ≥ baseU := htr_ge
        have hlt' : trigU < s.high_ord := htr_lt
        obtain ⟨_, sA2, hsetRun, _, hringa2, hseta2⟩ := ring_set_refines sA1 trigU hringa1 htr_ge htr_lt
        obtain ⟨wasSet, sR2, hclrRun, hwsEq, hringr2, hsetr2⟩ := ring_clear_refines sR1 trigU hringr1 htr_ge htr_lt
        have hlena2 : sA2.length = sA1.length := by
          obtain ⟨_, w1, h1, h1l, _⟩ := ring_set_spec sA1 trigU hringa1.1 hringa1.2.1
          rw [hsetRun, Result.ok.injEq] at h1; cases h1; exact h1l
        have hlenr2 : sR2.length = sR1.length := by
          obtain ⟨_, w1, h1, h1l, _⟩ := ring_clear_spec sR1 trigU hringr1.1 hringr1.2.1
          rw [hclrRun, Result.ok.injEq] at h1; cases h1; exact h1l
        have hd2 : SliceDisjoint sA2 sR2 := by
          obtain ⟨_, wA, h1, _, _, hba⟩ := ring_set_spec sA1 trigU hringa1.1 hringa1.2.1
          obtain ⟨_, wR, h2, _, _, hbr⟩ := ring_clear_spec sR1 trigU hringr1.1 hringr1.2.1
          rw [hsetRun, Result.ok.injEq] at h1; cases h1; rw [hclrRun, Result.ok.injEq] at h2; cases h2
          have hd1len := hdisj1.1
          refine ⟨by omega, fun wi hwi bi hbi => ?_⟩
          rw [hba wi (by omega) bi hbi, hbr wi (by omega) bi hbi, ← hdisj1.1]
          by_cases hc : wi = (trigU.val / 64) % sA1.length ∧ bi = trigU.val % 64
          · simp [hc]
          · simp only [hc, ↓reduceIte]; exact hdisj1.2 wi (by omega) bi hbi
        have hlen_erase : ∀ (x : Nat) (l : List Nat), isSortedNodup l = true →
            (eraseOrd x l).length = l.length - if mem x l then 1 else 0 := by
          intro x l; induction l with
          | nil => intro _; simp [eraseOrd, mem]
          | cons a rest ih =>
            intro hs
            have ha := sortedNodup_lt_all hs; have hrest := sortedNodup_tail hs
            unfold eraseOrd
            split
            · rename_i hlt
              have hf : mem x (a :: rest) = false := by
                cases hm : mem x (a :: rest)
                · rfl
                · rcases List.mem_cons.mp ((mem_iff_in x _).mp hm) with rfl | hr
                  · omega
                  · have := ha x hr; omega
              simp [hf]
            · split
              · rename_i _ heq; subst heq; simp [mem]
              · rename_i _ hne
                have hmeq : mem x (a :: rest) = mem x rest := by simp [mem, Ne.symm hne]
                have hrec := ih hrest
                have hle1 : (if mem x rest then 1 else 0) ≤ rest.length := by
                  cases hm : mem x rest
                  · simp
                  · cases rest with | nil => simp [mem] at hm | cons _ _ => simp
                simp [hmeq, hrec]; omega
        have hrc2_res : ∃ rc2 : U32, (if wasSet then rc1 - 1#u32 else ok rc1) = ok rc2 ∧
            rc2.val = (sliceSet sR2 baseU.val s.high_ord.val).length := by
          have her := hlen_erase trigU.val (sliceSet sR1 baseU.val s.high_ord.val) (sliceSet_sorted _ _ _)
          rw [← hsetr2, ← hwsEq] at her
          cases wasSet with
          | true =>
            have hpos : 1 ≤ rc1.val := by
              rw [hrc1]
              cases hl : sliceSet sR1 baseU.val s.high_ord.val
              · rw [hl] at hwsEq; simp [mem] at hwsEq
              · simp
            obtain ⟨rc2, hrc2, vrc2, _⟩ := success (U32.sub_spec (x := rc1) (y := 1#u32) hpos)
            exact ⟨rc2, by simp [hrc2], by rw [vrc2, her, hrc1]; rfl⟩
          | false =>
            exact ⟨rc1, rfl, by rw [her, hrc1]; simp⟩
        obtain ⟨rc2, hrc2_run, vrc2⟩ := hrc2_res
        refine ⟨sA2, sR2, rc2, by simp [hge', hlt', hsetRun, hclrRun, hrc2_run],
          by omega, by omega, hringa2, hringr2, hd2, ?_, ?_, vrc2⟩
        · intro x; rw [hseta2, mem_insertOrd]; by_cases hx : x = trigU.val <;> simp [htr_ge, htr_lt, hx, Bool.or_comm]
        · intro x; rw [hsetr2, mem_eraseOrd _ _ (sliceSet_sorted _ _ _)]; by_cases hx : x = trigU.val <;> simp [htr_ge, htr_lt, hx, Bool.and_comm]
      · have hnot : ¬ trigU ≥ baseU := by rw [ge_iff_le, UScalar.le_equiv]; omega
        exact ⟨sA1, sR1, rc1, by simp [hnot], hlena1, hlenr1, hringa1, hringr1, hdisj1,
          fun x => by simp [htr_ge], fun x => by simp [htr_ge], hrc1⟩
    obtain ⟨sA2, sR2, rc2, hrun2, hlena2, hlenr2, hringa2, hringr2, hdisj2, hseta2, hsetr2, hrc2⟩ := hstep2
    -- Step 3: `ring_or_sack` ORs SACK bitmap into `sA2` and cancels from `sR2`.
    obtain ⟨sA3, sR3, rc3, hrun3, hlena3, hlenr3, hringa3, hringr3, hdisj3, hseta3, hsetr3, hrc3⟩ :=
      ring_or_sack_refines sA2 sR2 rc2 sackBaseU hdr.sack_bitmap baseU s.high_ord hringa2 hringr2 hdisj2 hrc2
    -- Show `sliceSet sA3 baseU high_ord = merged`!
    set baseUna := max s.una_ord.val cackU.val
    set rawEv := insertOrd trigU.val (decodeSackBits sackBaseU.val hdr.sack_bitmap.val)
    set inFlight := rawEv.filter (fun x => decide (baseUna ≤ x ∧ x < s.high_ord.val))
    set merged := unionOrd (filterGe baseUna (sliceSet s.acked s.una_ord.val s.high_ord.val)) inFlight
    have hrawS := insertOrd_sorted trigU.val (decodeSackBits_sorted sackBaseU.val hdr.sack_bitmap.val)
    have hinfS : isSortedNodup inFlight = true := by
      rw [isSortedNodup_iff_pairwise]; exact ((isSortedNodup_iff_pairwise _).mp hrawS).filter _
    have hmergS := unionOrd_sorted (filterGe_sorted baseUna (sliceSet_sorted s.acked s.una_ord.val s.high_ord.val)) hinfS
    have hA3_eq_merged : sliceSet sA3 baseU.val s.high_ord.val = merged := by
      apply sortedNodup_ext (sliceSet_sorted _ _ _) hmergS
      intro x
      rw [hseta3, mem_unionOrd, hseta2 x, hseta1, mem_unionOrd, vbase]
      have hmem_inf : mem x inFlight =
          (decide (baseUna ≤ x ∧ x < s.high_ord.val) &&
            (decide (x = trigU.val) || decide (sackBaseU.val ≤ x ∧ x < sackBaseU.val + 64 ∧ (hdr.sack_bitmap.val / 2 ^ (x - sackBaseU.val)) % 2 = 1))) := by
        rw [Bool.eq_iff_iff, mem_iff_in]
        simp only [inFlight, rawEv, List.mem_filter, ← mem_iff_in, mem_insertOrd,
          mem_decodeSackBits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        tauto
      rw [hmem_inf]
      have hmem_sb : mem x ((decodeSackBits sackBaseU.val hdr.sack_bitmap.val).filter
          (fun y => decide (baseUna ≤ y ∧ y < s.high_ord.val))) =
          (decide (baseUna ≤ x ∧ x < s.high_ord.val) &&
            decide (sackBaseU.val ≤ x ∧ x < sackBaseU.val + 64 ∧ (hdr.sack_bitmap.val / 2 ^ (x - sackBaseU.val)) % 2 = 1)) := by
        rw [Bool.eq_iff_iff, mem_iff_in]
        simp only [List.mem_filter, ← mem_iff_in, mem_decodeSackBits, Bool.and_eq_true, decide_eq_true_eq]
        tauto
      -- Simplify `mem x ...`:
      by_cases hxr : baseUna ≤ x ∧ x < s.high_ord.val
      · by_cases hxt : x = trigU.val
        · subst hxt; simp [hxr]
        · simp only [hxr, hxt, decide_false, Bool.false_or, Bool.or_false, and_false]
          have := hmem_sb; simp only [hxr] at this
          rw [this]
      · have hmf : mem x ((decodeSackBits sackBaseU.val hdr.sack_bitmap.val).filter
            (fun y => decide (baseUna ≤ y ∧ y < s.high_ord.val))) = false := by
          rw [hmem_sb]; simp [hxr]
        have hnot_t : ¬ (baseUna ≤ trigU.val ∧ trigU.val < s.high_ord.val ∧ x = trigU.val) := by
          rintro ⟨a, b, rfl⟩; exact hxr ⟨a, b⟩
        rw [hmf]
        simp [hxr, hnot_t]
    -- Step 4: `ring_close_prefix` closes contiguous prefix from `baseU` up to `high_ord`!
    obtain ⟨newUnaU, sA4, hrun4, hlena4, hcp4, hringa4⟩ := ring_close_prefix_refines sA3 baseU s.high_ord hringa3
    rw [hA3_eq_merged, vbase] at hcp4
    set cp := closePrefix baseUna s.high_ord.val merged
    have vnewUna : newUnaU.val = cp.1 := congrArg Prod.fst hcp4
    have hA4_set : sliceSet sA4 newUnaU.val s.high_ord.val = cp.2 := by
      rw [← vnewUna] at *; exact congrArg Prod.snd hcp4
    have hcp_spec := closePrefix_spec baseUna s.high_ord.val merged hmergS (by have := h.2.2.2.2.2.2.2.2.1; omega)
    have hcp1 : baseUna ≤ cp.1 := hcp_spec.1
    have hcp2 : cp.1 ≤ s.high_ord.val := hcp_spec.2.1
    have hcp4_false : cp.1 < s.high_ord.val → mem cp.1 merged = false := hcp_spec.2.2.2.1
    have hcp5_sorted : isSortedNodup cp.2 = true := hcp_spec.2.2.2.2.1
    have hcp6_mem : ∀ x, mem x cp.2 = (decide (cp.1 ≤ x) && mem x merged) := hcp_spec.2.2.2.2.2
    -- Step 5: clear `[baseU, newUnaU)` from `sR3` if `newUnaU > baseU`.
    have hstep5 : ∃ (unaOut : U64) (sR4 : Slice U64) (rc4 : U32),
        (if newUnaU > baseU then do
           let (cleared, s8) ← ring_clear_range sR3 baseU newUnaU
           let i8 ← rc3 - cleared
           ok (newUnaU, s8, i8)
         else ok (baseU, sR3, rc3)) = ok (unaOut, sR4, rc4) ∧
        unaOut.val = cp.1 ∧
        sR4.length = s.pending_repairs.length ∧
        RingInv sR4 cp.1 s.high_ord.val ∧
        SliceDisjoint sA4 sR4 ∧
        sliceSet sR4 cp.1 s.high_ord.val =
          diffOrd (filterGe cp.1 (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) cp.2 ∧
        rc4.val = (sliceSet sR4 cp.1 s.high_ord.val).length := by
      have hset_eq : ∀ (sR4 : Slice U64), RingInv sR4 cp.1 s.high_ord.val →
          sliceSet sR4 cp.1 s.high_ord.val = filterGe cp.1 (sliceSet sR3 baseU.val s.high_ord.val) →
          sliceSet sR4 cp.1 s.high_ord.val =
            diffOrd (filterGe cp.1 (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) cp.2 := by
        intro sR4 hrr4 hfg
        apply sortedNodup_ext (sliceSet_sorted _ _ _)
          (diffOrd_sorted (filterGe_sorted _ (sliceSet_sorted _ _ _)) hcp5_sorted)
        intro x
        rw [hfg, mem_filterGe, hsetr3, mem_diffOrd x (sliceSet_sorted _ _ _) (by
          rw [isSortedNodup_iff_pairwise]; exact ((isSortedNodup_iff_pairwise _).mp (decodeSackBits_sorted _ _)).filter _),
          hsetr2 x, hsetr1, mem_filterGe,
          mem_diffOrd x (filterGe_sorted _ (sliceSet_sorted _ _ _)) hcp5_sorted,
          mem_filterGe, hcp6_mem x, mem_unionOrd, mem_filterGe]
        by_cases hxr : cp.1 ≤ x ∧ x < s.high_ord.val
        · have hx_base : baseU.val ≤ x := by rw [vbase]; exact Nat.le_trans hcp1 hxr.1
          have hmem_sb : mem x ((decodeSackBits sackBaseU.val hdr.sack_bitmap.val).filter
              (fun y => decide (baseU.val ≤ y ∧ y < s.high_ord.val))) =
              decide (sackBaseU.val ≤ x ∧ x < sackBaseU.val + 64 ∧ (hdr.sack_bitmap.val / 2 ^ (x - sackBaseU.val)) % 2 = 1) := by
            rw [Bool.eq_iff_iff, mem_iff_in, List.mem_filter]
            simp only [← mem_iff_in, mem_decodeSackBits, decide_eq_true_eq]
            exact ⟨fun h => h.1, fun h => ⟨h, hx_base, hxr.2⟩⟩
          have hmem_inf : mem x inFlight =
              (decide (x = trigU.val) || decide (sackBaseU.val ≤ x ∧ x < sackBaseU.val + 64 ∧ (hdr.sack_bitmap.val / 2 ^ (x - sackBaseU.val)) % 2 = 1)) := by
            rw [Bool.eq_iff_iff, mem_iff_in]
            simp only [inFlight, rawEv, List.mem_filter, ← mem_iff_in, mem_insertOrd,
              mem_decodeSackBits, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨fun h => h.1, fun h => ⟨h, by rw [← vbase]; exact hx_base, hxr.2⟩⟩
          rw [hmem_sb, hmem_inf]
          cases hmr : mem x (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)
          · simp [hxr]
          · -- Since `x ∈ old pendingRepairs` and `SliceDisjoint old acked old repairs`, `x ∉ old acked`!
            have hna : mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) = false := by
              cases hma : mem x (sliceSet s.acked s.una_ord.val s.high_ord.val)
              · rfl
              · have := sliceSet_disjoint_of_SliceDisjoint hack_full hdisj0 x hma
                rw [hmr] at this; simp at this
            by_cases hxt : x = trigU.val
            · subst hxt; simp [hxr, hx_base, hna]
            · simp [hxr, hx_base, hna, hxt]
        · have hnotr : mem x (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = false ∨ ¬ cp.1 ≤ x := by
            by_cases h1 : cp.1 ≤ x
            · left; rw [mem_sliceSet _ _ _ _ hrep_ring.1]; simp [show ¬ x < s.high_ord.val by omega]
            · exact Or.inr h1
          rcases hnotr with hmf | hnotc
          · simp [hmf]
          · simp [hnotc]
      -- Disjointness helper: since `sA4` only clears bits from `sA3` and `sR4` only clears bits from `sR3`:
      have hdisj_of : ∀ (sR4 : Slice U64), sR4.length = sR3.length →
          RingInv sR4 cp.1 s.high_ord.val →
          sliceSet sR4 cp.1 s.high_ord.val = diffOrd (filterGe cp.1 (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) cp.2 →
          SliceDisjoint sA4 sR4 := by
        intro sR4 hlr4 hrr4 hsr4
        have hd3len := hdisj3.1
        refine ⟨by omega, fun wi hwi bi hbi => ?_⟩
        cases hba : sliceBit sA4 wi bi
        · simp
        · cases hbr : sliceBit sR4 wi bi
          · simp
          · exfalso
            obtain ⟨xa, hxa1, hxa2, hxaw, hxab⟩ := hringa4.2.2.2.2 wi hwi bi hbi hba
            obtain ⟨xr, hxr1, hxr2, hxrw, hxrb⟩ := hrr4.2.2.2.2 wi (by omega) bi hbi hbr
            have heq := no_alias_after_wrap hringa4.1 hringa4.2.2.2.1 hxa1 hxa2 (by rw [vnewUna]; exact hxr1) hxr2
              (by rw [hxaw, ← hxrw, show sR4.length = sA4.length by omega]) (hxab.trans hxrb.symm)
            subst heq
            have hma : mem xa cp.2 = true := by
              rw [← hA4_set, mem_sliceSet _ _ _ _ hringa4.1, hxaw, hxab]; simp [hxa1, hxa2, hba]
            have hmr : mem xa (sliceSet sR4 cp.1 s.high_ord.val) = true := by
              rw [mem_sliceSet _ _ _ _ hrr4.1, hxrw, hxrb]; simp [hxr1, hxr2, hbr]
            rw [hsr4, mem_diffOrd xa (filterGe_sorted _ (sliceSet_sorted _ _ _)) hcp5_sorted, hma] at hmr
            simp at hmr
      by_cases hgt : baseU.val < newUnaU.val
      · have hgt' : newUnaU > baseU := hgt
        obtain ⟨cl, sR4, hcr, hlenr4, hringr4, hsetr4, hcnt4⟩ :=
          ring_clear_range_refines sR3 baseU newUnaU hringr3 rfl (Nat.le_of_lt hgt)
        have hmin : min newUnaU.val s.high_ord.val = cp.1 := by rw [vnewUna]; exact Nat.min_eq_left hcp2
        rw [hmin] at hringr4 hsetr4 hcnt4
        rw [vnewUna] at hsetr4
        obtain ⟨rc4, hrc4, vrc4, _⟩ := success (U32.sub_spec (x := rc3) (y := cl) (by omega))
        have hsr4 := hset_eq sR4 hringr4 hsetr4
        refine ⟨newUnaU, sR4, rc4, by simp [hgt', hcr, hrc4], vnewUna, by omega, hringr4,
          hdisj_of sR4 hlenr4 hringr4 hsr4, hsr4, by omega⟩
      · have hnot : ¬ newUnaU > baseU := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
        have heq_cp : baseU.val = cp.1 := by omega
        have hfg : sliceSet sR3 cp.1 s.high_ord.val = filterGe cp.1 (sliceSet sR3 baseU.val s.high_ord.val) := by
          rw [← heq_cp]
          apply sortedNodup_ext (sliceSet_sorted _ _ _) (filterGe_sorted _ (sliceSet_sorted _ _ _))
          intro x; rw [mem_filterGe, mem_sliceSet _ _ _ _ hringr3.1]
          by_cases hxr : baseU.val ≤ x ∧ x < s.high_ord.val <;> simp [hxr]
        have hrr4 : RingInv sR3 cp.1 s.high_ord.val := by rw [← heq_cp]; exact hringr3
        have hsr4 := hset_eq sR3 hrr4 hfg
        refine ⟨baseU, sR3, rc3, by simp [hnot], heq_cp, by omega, hrr4,
          hdisj_of sR3 rfl hrr4 hsr4, hsr4, by rw [← heq_cp]; exact hrc3⟩
    obtain ⟨unaOut, sR4, rc4, hrun5, vunaOut, hlenr4, hringr4, hdisj4, hsetr4, hrc4⟩ := hstep5
    -- Strict `RingInv sA4` on `(cp.1, high_ord)`:
    have hringa4_strict : RingInv sA4
        (if unaOut.val < s.high_ord.val then unaOut.val + 1 else unaOut.val) s.high_ord.val := by
      rw [vnewUna] at hringa4
      rw [vunaOut]
      refine ⟨hringa4.1, hringa4.2.1, by split <;> omega, by have := hringa4.2.2.2.1; split <;> omega,
        fun wi hwi bi hbi hset => ?_⟩
      obtain ⟨x, hx1, hx2, hxw, hxb⟩ := hringa4.2.2.2.2 wi hwi bi hbi hset
      split
      · rename_i hlt_ch
        have hne : x ≠ cp.1 := by
          intro heq; subst heq
          have hm : mem cp.1 cp.2 = true := by
            rw [← hA4_set, vnewUna, mem_sliceSet _ _ _ _ hringa4.1, hxw, hxb]; simp [hlt_ch, hset]
          rw [hcp6_mem, hcp4_false hlt_ch] at hm; simp at hm
        exact ⟨x, by omega, hx2, hxw, hxb⟩
      · exact ⟨x, hx1, hx2, hxw, hxb⟩
    obtain ⟨sndUnaU, hsndUna, vsndUna⟩ := frontier_bytes_refines r.pacer.mtu_bytes r.pacer.total_bytes unaOut h.1
    set curOut := if rc4 = 0#u32 then unaOut else if s.repair_cursor < unaOut then unaOut else s.repair_cursor
    have hcur_ite : (if rc4 = 0#u32 then ok unaOut else if s.repair_cursor < unaOut then ok unaOut else ok s.repair_cursor) = ok curOut := by
      dsimp only [curOut]; split
      · rfl
      · split <;> rfl
    have hcur_bounds : unaOut.val ≤ curOut.val ∧ curOut.val ≤ s.high_ord.val ∧
        (rc4.val = 0 → curOut.val = unaOut.val) := by
      dsimp only [curOut]
      split
      · rename_i h0; exact ⟨Nat.le_refl _, by omega, fun _ => rfl⟩
      · rename_i hnz
        have hrc_nz : rc4.val ≠ 0 := fun h0 => hnz ((UScalar.eq_equiv rc4 0#u32).mpr h0)
        split
        · exact ⟨Nat.le_refl _, by omega, fun h0 => absurd h0 hrc_nz⟩
        · rename_i hge; rw [UScalar.lt_equiv] at hge
          exact ⟨by omega, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun h0 => absurd h0 hrc_nz⟩
    have hcm_next : ∀ x, mem x (sliceSet sR4 unaOut.val s.high_ord.val) = true → curOut.val ≤ x := by
      intro x hx
      rw [vunaOut, hsetr4, mem_diffOrd x (filterGe_sorted _ (sliceSet_sorted _ _ _)) hcp5_sorted,
        mem_filterGe] at hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      have hle_old := hcm x hx.1.2
      dsimp only [curOut]
      split
      · omega
      · split <;> omega
    have hlena_out : sA4.length = bitmapWords s.reorder_packets.val := by
      have := h.2.2.2.2.2.2.1; omega
    have hlenr_out : sR4.length = bitmapWords s.reorder_packets.val := by
      have := h.2.2.2.2.2.2.2.1; omega
    have hspan_out : s.high_ord.val - unaOut.val ≤ s.reorder_packets.val := by
      have := h.2.2.2.2.2.2.2.2.2.2.1; omega
    have hrl_pos : 1 ≤ s.retry_limit.val := h.2.2.2.2.2.1
    simp only [hrun1, bind_ok, uncurry_apply_pair, hrun2, hrun3, hrun4, hrun5, hsndUna, hcur_ite]
    -- Split on whether `unaOut > s.una_ord`:
    by_cases hadv : s.una_ord.val < cp.1
    · have hadv' : unaOut > s.una_ord := by rw [gt_iff_lt, UScalar.lt_equiv, vunaOut]; exact hadv
      set sup := if s.una_ord < s.high_ord then some r.rto_deadline_ns else none
      have hsup_ite : (if s.una_ord < s.high_ord then ok (some r.rto_deadline_ns) else ok none) = ok sup := by
        dsimp only [sup]; split <;> rfl
      by_cases hgenFit : s.timer_generation.val + 1 ≤ U64.max
      case neg =>
        have hchk_g : U64.checked_add s.timer_generation 1#u64 = none := u64_checked_add_none hgenFit
        simp only [hadv', ↓reduceIte, hsup_ite, lift, hchk_g, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        exact ⟨.Err (), _, _, refused_call _, .inl ⟨rfl, fun fit => hgenFit fit.1⟩⟩
      obtain ⟨gen1, hgen1, vgen1⟩ := success (U64.add_spec (x := s.timer_generation) (y := 1#u64) hgenFit)
      rw [show (1#u64).val = 1 from rfl] at vgen1
      have hchk_g : U64.checked_add s.timer_generation 1#u64 = some gen1 := u64_checked_add_of_add hgen1
      simp only [hadv', ↓reduceIte, hsup_ite, lift, hchk_g, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      by_cases hrem : cp.1 < s.high_ord.val
      · have hrem' : unaOut < s.high_ord := by rw [UScalar.lt_equiv, vunaOut]; exact hrem
        by_cases hnowFit : nowNs.val + r.rto_ns.val ≤ U64.max
        case neg =>
          have hchk_d : U64.checked_add nowNs r.rto_ns = none := u64_checked_add_none hnowFit
          simp only [hrem', ↓reduceIte, hchk_d, bind_ok]
          exact ⟨.Err (), _, _, refused_call _, .inl ⟨rfl, fun fit => hnowFit fit.2⟩⟩
        obtain ⟨dl1, hdl1, vdl1⟩ := success (U64.add_spec (x := nowNs) (y := r.rto_ns) hnowFit)
        have hchk_d : U64.checked_add nowNs r.rto_ns = some dl1 := u64_checked_add_of_add hdl1
        simp only [hrem', ↓reduceIte, hchk_d, bind_ok]
        refine ⟨_, _, _, rfl, .inr ⟨_, rfl, rfl, ?_, hcm_next, ?_⟩⟩
        · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
            hlena_out, hlenr_out, by dsimp only; omega, h.2.2.2.2.2.2.2.2.2.1, hspan_out,
            vsndUna, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hringa4_strict, by rw [vunaOut]; exact hringr4, hdisj4, by rw [vunaOut]; exact hrc4,
            hcur_bounds.1, hcur_bounds.2.1, hcur_bounds.2.2, by dsimp only; exact Nat.zero_le _, by simp,
            by simp [vgen1, vunaOut, hrem], by simp,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · refine ⟨vunaOut, by rw [vsndUna, vunaOut], rfl, by rw [vunaOut, ← vnewUna, hA4_set],
            by rw [vunaOut, hsetr4], by simp [hadv],
            fun _ => ⟨rfl, vgen1, by simp [hrem, vdl1]⟩, fun heq => by omega, fun _ => rfl, ⟨_, _, rfl⟩, _, _, _, _, _, _, _, _, rfl⟩
      · have hnotrem : ¬ unaOut < s.high_ord := by rw [UScalar.lt_equiv, vunaOut]; omega
        simp only [hnotrem, ↓reduceIte]
        refine ⟨_, _, _, rfl, .inr ⟨_, rfl, rfl, ?_, hcm_next, ?_⟩⟩
        · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
            hlena_out, hlenr_out, by dsimp only; omega, h.2.2.2.2.2.2.2.2.2.1, hspan_out,
            vsndUna, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hringa4_strict, by rw [vunaOut]; exact hringr4, hdisj4, by rw [vunaOut]; exact hrc4,
            hcur_bounds.1, hcur_bounds.2.1, hcur_bounds.2.2, by dsimp only; exact Nat.zero_le _, by simp,
            by simp [vunaOut, hrem], by simp,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · refine ⟨vunaOut, by rw [vsndUna, vunaOut], rfl, by rw [vunaOut, ← vnewUna, hA4_set],
            by rw [vunaOut, hsetr4], by simp [hadv],
            fun _ => ⟨rfl, vgen1, by simp [hrem]⟩, fun heq => by omega, fun _ => rfl, ⟨_, _, rfl⟩, _, _, _, _, _, _, _, _, rfl⟩
    · have hnotadv : ¬ unaOut > s.una_ord := by rw [gt_iff_lt, UScalar.lt_equiv, vunaOut]; omega
      have hcp_eq : cp.1 = s.una_ord.val := by omega
      simp only [hnotadv, ↓reduceIte]
      refine ⟨_, _, _, rfl, .inr ⟨_, rfl, rfl, ?_, hcm_next, ?_⟩⟩
      · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
          hlena_out, hlenr_out, by dsimp only; omega, h.2.2.2.2.2.2.2.2.2.1, hspan_out,
          vsndUna, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hringa4_strict, by rw [vunaOut]; exact hringr4, hdisj4, by rw [vunaOut]; exact hrc4,
          hcur_bounds.1, hcur_bounds.2.1, hcur_bounds.2.2, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by simp, by dsimp only; rw [vunaOut, hcp_eq]; simpa [hexh] using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · refine ⟨vunaOut, by rw [vsndUna, vunaOut], rfl, by rw [vunaOut, ← vnewUna, hA4_set],
          by rw [vunaOut, hsetr4], by simp [hadv], fun hlt => by omega,
          fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun hlt => by omega, ⟨_, _, rfl⟩, _, _, _, _, _, _, _, _, rfl⟩
  · simp only [↓reduceIte]
    exact ⟨_, r, s, rfl, .inr ⟨_, rfl, rfl, h, hcm, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Shipped `apply_selective_ack` refines `SelectiveSpec.onAck`:
- rejects malformed / unaligned / illegal-anchor ACKs with zero state change,
- preserves `SenderInv` and `CursorLeMin` on every valid ACK,
- is strictly OR-only on `acked`, cancels covered repairs without adding any new repair,
- and resets `retry_count` / timer generation iff `una_ord` strictly advances. -/
theorem apply_selective_ack_refines {g r s} (h : SenderInv g r s) (hcm : CursorLeMin s)
    (hdr : RoceSelectiveAckHeader) (nowNs : U64)
    (hgenFit : s.timer_generation.val + 1 ≤ U64.max)
    (hnowFit : nowNs.val + r.rto_ns.val ≤ U64.max) :
    ∃ res r' s', apply_selective_ack r s hdr nowNs = ok (.Ok res, r', s') ∧
      SenderInv g r' s' ∧
      CursorLeMin s' ∧
      match res with
      | none => r' = r ∧ s' = s
      | some upd =>
          s.una_ord.val ≤ s'.una_ord.val ∧
          s'.high_ord = s.high_ord ∧
          (∀ x, (x < s.una_ord.val ∨ mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) = true) →
            x < s'.una_ord.val ∨ mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = true) ∧
          (∀ x, mem x (sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val) = true →
            mem x (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true ∧
            s'.una_ord.val ≤ x ∧
            mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = false) ∧
          (s'.una_ord = s.una_ord →
            s'.retry_count = s.retry_count ∧
            s'.active_timer_generation = s.active_timer_generation ∧
            r'.rto_deadline_ns = r.rto_deadline_ns ∧
            upd.una_advanced = false ∧
            upd.superseded_deadline_ns = none ∧
            upd.armed_deadline_ns = none) := by
  have htp_lt : totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val < 2 ^ UScalarTy.U64.numBits := by
    have := totalPackets_le_total r.pacer.mtu_bytes.val r.pacer.total_bytes.val h.1
    have := u64_lt r.pacer.total_bytes
    rw [UScalarTy.U64_numBits_eq]; omega
  -- Shared post-alignment handler:
  have hafter : ∀ (cackU : U64),
      ∃ (res : Option SelectiveAckUpdate) (r' : RoceGenerator) (s' : RoceSelectiveSenderState),
        (if cackU > (UScalar.ofNatCore (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) htp_lt)
         then ok (core.result.Result.Ok (E := Unit) none, r, s)
         else do
           let o ← decode_trigger_ord cackU hdr.trigger_offset s.reorder_packets
           match o with
           | none => ok (core.result.Result.Ok (E := Unit) none, r, s)
           | some trigU =>
             let i1 ← lift (core.convert.num.FromU64U16.from hdr.sack_offset)
             let o1 ← lift (U64.checked_add cackU i1)
             match o1 with
             | none => ok (core.result.Result.Ok (E := Unit) none, r, s)
             | some sackBaseU =>
               let b ← legal_ack_anchor cackU trigU sackBaseU s.high_ord s.reorder_packets
               if b then
                 if s.exhausted then
                   ok (core.result.Result.Ok (E := Unit) (some
                     ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
                        una_advanced := false, superseded_deadline_ns := none, armed_deadline_ns := none } : SelectiveAckUpdate)), r, s)
                 else do
                   let (i2, sA, sR, i3) ←
                     if cackU > s.una_ord then do
                       let (_, s2) ← ring_clear_range s.acked s.una_ord cackU
                       let (cleared_repairs, s3) ← ring_clear_range s.pending_repairs s.una_ord cackU
                       let i4 ← s.pending_repair_count - cleared_repairs
                       ok (cackU, s2, s3, i4)
                     else ok (s.una_ord, s.acked, s.pending_repairs, s.pending_repair_count)
                   let (s2, s3, i4) ←
                     if trigU >= i2 then
                       if trigU < s.high_ord then do
                         let (_, s4) ← ring_set sA trigU
                         let (b1, s5) ← ring_clear sR trigU
                         let i5 ← if b1 then i3 - 1#u32 else ok i3
                         ok (s4, s5, i5)
                       else ok (sA, sR, i3)
                     else ok (sA, sR, i3)
                   let (s4, s5, i5) ← ring_or_sack s2 s3 i4 sackBaseU hdr.sack_bitmap i2 s.high_ord
                   let (new_una_ord, s6) ← ring_close_prefix s4 i2 s.high_ord
                   let (i6, s7, i7) ←
                     if new_una_ord > i2 then do
                       let (cleared, s8) ← ring_clear_range s5 i2 new_una_ord
                       let i8 ← i5 - cleared
                       ok (new_una_ord, s8, i8)
                     else ok (i2, s5, i5)
                   let i8 ← frontier_bytes r.pacer.mtu_bytes r.pacer.total_bytes i6
                   let i9 ← if i7 = 0#u32 then ok i6 else if s.repair_cursor < i6 then ok i6 else ok s.repair_cursor
                   if i6 > s.una_ord then do
                     let superseded_deadline_ns ← if s.una_ord < s.high_ord then ok (some r.rto_deadline_ns) else ok none
                     let o2 ← lift (U64.checked_add s.timer_generation 1#u64)
                     let r0 ← core.option.Option.ok_or o2 ()
                     let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
                     match cf with
                     | .Continue val =>
                       if i6 < s.high_ord then do
                         let o3 ← lift (U64.checked_add nowNs r.rto_ns)
                         let r1 ← core.option.Option.ok_or o3 ()
                         let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                         match cf1 with
                         | .Continue val1 =>
                           ok (core.result.Result.Ok (E := Unit) (some
                             ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
                                una_advanced := (i6 > s.una_ord), superseded_deadline_ns, armed_deadline_ns := some val1 } : SelectiveAckUpdate)),
                             { r with snd_una := i8, rto_deadline_ns := val1 },
                             { s with
                               una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                               repair_cursor := i9, timer_generation := val, active_timer_generation := val, retry_count := 0#u32 })
                         | .Break residual =>
                           let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                             (Option SelectiveAckUpdate) (core.convert.FromSame Unit) residual
                           ok (r2, { r with snd_una := i8 },
                             { s with
                               una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                               repair_cursor := i9, timer_generation := val, retry_count := 0#u32 })
                       else
                         ok (core.result.Result.Ok (E := Unit) (some
                           ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
                              una_advanced := (i6 > s.una_ord), superseded_deadline_ns, armed_deadline_ns := none } : SelectiveAckUpdate)),
                           { r with snd_una := i8, rto_deadline_ns := 0#u64 },
                           { s with
                             una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                             repair_cursor := i9, timer_generation := val, active_timer_generation := 0#u64, retry_count := 0#u32 })
                     | .Break residual =>
                       let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                         (Option SelectiveAckUpdate) (core.convert.FromSame Unit) residual
                       ok (r1, { r with snd_una := i8 },
                         { s with
                           una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                           repair_cursor := i9, retry_count := 0#u32 })
                   else
                     ok (core.result.Result.Ok (E := Unit) (some
                       ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
                          una_advanced := (i6 > s.una_ord), superseded_deadline_ns := none, armed_deadline_ns := none } : SelectiveAckUpdate)),
                       { r with snd_una := i8 },
                       { s with
                         una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                         repair_cursor := i9 })
               else ok (core.result.Result.Ok (E := Unit) none, r, s)) = ok (.Ok res, r', s') ∧
        SenderInv g r' s' ∧ CursorLeMin s' ∧
        match res with
        | none => r' = r ∧ s' = s
        | some upd =>
            s.una_ord.val ≤ s'.una_ord.val ∧ s'.high_ord = s.high_ord ∧
            (∀ x, (x < s.una_ord.val ∨ mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) = true) →
              x < s'.una_ord.val ∨ mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = true) ∧
            (∀ x, mem x (sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val) = true →
              mem x (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true ∧
              s'.una_ord.val ≤ x ∧
              mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = false) ∧
            (s'.una_ord = s.una_ord →
              s'.retry_count = s.retry_count ∧ s'.active_timer_generation = s.active_timer_generation ∧
              r'.rto_deadline_ns = r.rto_deadline_ns ∧ upd.una_advanced = false ∧
              upd.superseded_deadline_ns = none ∧ upd.armed_deadline_ns = none) := by
    intro cackU
    by_cases hgt : cackU.val > totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val
    · have hgt' : cackU > UScalar.ofNatCore (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) htp_lt := hgt
      exact ⟨none, r, s, by simp [hgt'], h, hcm, rfl, rfl⟩
    · have hnotgt : ¬ cackU > UScalar.ofNatCore (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) htp_lt := by
        rw [gt_iff_lt, UScalar.lt_equiv]; exact hgt
      obtain ⟨dec, hdec, _⟩ := decode_trigger_ord_refines cackU hdr.trigger_offset s.reorder_packets h.2.2.2.2.1
      simp only [hnotgt, ↓reduceIte, hdec, bind_ok]
      cases dec with
      | none => exact ⟨none, r, s, rfl, h, hcm, rfl, rfl⟩
      | some trigU =>
        simp only [lift, bind_ok]
        cases hadd : U64.checked_add cackU (core.convert.num.FromU64U16.from hdr.sack_offset) with
        | none => exact ⟨none, r, s, rfl, h, hcm, rfl, rfl⟩
        | some sackBaseU =>
          dsimp only
          rw [legal_ack_anchor_refines]
          simp only [bind_ok]
          by_cases hleg : legalAckAnchor cackU.val trigU.val sackBaseU.val s.high_ord.val s.reorder_packets.val = true
          · simp only [hleg, ↓reduceIte]
            obtain ⟨_, r', s', hcore, hpost⟩ :=
              apply_selective_ack_core h hcm hdr cackU trigU sackBaseU nowNs hleg
            obtain ⟨upd, rfl, -, hinv', hcm', hpost⟩ := hpost.resolve_left fun bad => bad.2 ⟨hgenFit, hnowFit⟩
            simp only [lift, bind_ok] at hcore
            refine ⟨some upd, r', s', hcore, hinv', hcm', ?_⟩
            cases hexh : s.exhausted
            · simp only [hexh, Bool.false_eq_true, ↓reduceIte] at hpost
              obtain ⟨huna', _, hhi', hack', hrep', hadv', _, heq_una, _⟩ := hpost
              set baseUna := max s.una_ord.val cackU.val
              set rawEv := insertOrd trigU.val (decodeSackBits sackBaseU.val hdr.sack_bitmap.val)
              set inFlight := rawEv.filter (fun x => decide (baseUna ≤ x ∧ x < s.high_ord.val))
              set merged := unionOrd (filterGe baseUna (sliceSet s.acked s.una_ord.val s.high_ord.val)) inFlight
              have hrawS := insertOrd_sorted trigU.val (decodeSackBits_sorted sackBaseU.val hdr.sack_bitmap.val)
              have hinfS : isSortedNodup inFlight = true := by
                rw [isSortedNodup_iff_pairwise]; exact ((isSortedNodup_iff_pairwise _).mp hrawS).filter _
              have hmergS := unionOrd_sorted (filterGe_sorted baseUna (sliceSet_sorted s.acked s.una_ord.val s.high_ord.val)) hinfS
              simp only [legalAckAnchor, Bool.and_eq_true, decide_eq_true_eq] at hleg
              have hcp := closePrefix_spec baseUna s.high_ord.val merged hmergS (by have := h.2.2.2.2.2.2.2.2.1; omega)
              refine ⟨by omega, hhi', ?_, ?_, ?_⟩
              · intro x hx
                by_cases hlt : x < s'.una_ord.val
                · exact Or.inl hlt
                · refine Or.inr ?_
                  rcases hx with hxlt | hxm
                  · omega
                  · rw [hack', hcp.2.2.2.2.2 x, mem_unionOrd, mem_filterGe]
                    have hx1 : (closePrefix baseUna s.high_ord.val merged).1 ≤ x := by omega
                    have hx2 : baseUna ≤ x := Nat.le_trans hcp.1 hx1
                    simp [hx1, hx2, hxm]
              · intro x hx
                rw [hrep', mem_diffOrd x (filterGe_sorted _ (sliceSet_sorted _ _ _)) hcp.2.2.2.2.1, mem_filterGe] at hx
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx
                exact ⟨hx.1.2, by omega, by rw [hack']; exact hx.2⟩
              · intro heq
                have hv : (closePrefix baseUna s.high_ord.val merged).1 = s.una_ord.val := by rw [← huna', heq]
                obtain ⟨h1, _, h2, h3, h4, h5⟩ := heq_una hv
                exact ⟨h1, h2, h3, by rw [hadv', hv]; simp, h4, h5⟩
            · simp only [hexh, ↓reduceIte] at hpost
              obtain ⟨rfl, rfl, hadvF, hsupN, harmN⟩ := hpost
              refine ⟨Nat.le_refl _, rfl, fun _ hx => hx, fun x hx => ?_, fun _ => ⟨rfl, rfl, rfl, hadvF, hsupN, harmN⟩⟩
              have hxr := hx
              rw [mem_sliceSet _ _ _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1] at hxr
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hxr
              have hna : mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = false := by
                cases hma : mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val)
                · rfl
                · have := sliceSet_disjoint_of_SliceDisjoint h.acked_ring_full h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hma
                  rw [hx] at this; simp at this
              exact ⟨hx, hxr.1.1, hna⟩
          · have hlegf : legalAckAnchor cackU.val trigU.val sackBaseU.val s.high_ord.val s.reorder_packets.val = false :=
              Bool.eq_false_iff.mpr hleg
            simp only [hlegf, Bool.false_eq_true, ↓reduceIte]
            exact ⟨none, r, s, rfl, h, hcm, rfl, rfl⟩
  unfold apply_selective_ack
  obtain ⟨tp, htp, vtp⟩ := total_packets_refines r.pacer.mtu_bytes r.pacer.total_bytes h.1
  have htp_eq : tp = UScalar.ofNatCore (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) htp_lt :=
    (UScalar.eq_equiv _ _).mpr vtp
  simp only [htp, htp_eq, bind_ok, gt_iff_lt, UScalar.lt_equiv]
  by_cases hgt : r.pacer.total_bytes.val < hdr.acknowledgment.val
  · simp only [hgt, ↓reduceIte]; exact ⟨none, r, s, rfl, h, hcm, rfl, rfl⟩
  · simp only [hgt, ↓reduceIte]
    by_cases hne : hdr.acknowledgment != r.pacer.total_bytes
    · simp only [hne, ↓reduceIte]
      obtain ⟨rem, hrem, vrem⟩ := success (U64.rem_spec (x := hdr.acknowledgment) (y := r.pacer.mtu_bytes) (by have := h.1; omega))
      simp only [hrem, bind_ok]
      by_cases hrem_nz : rem != 0#u64
      · simp only [hrem_nz, ↓reduceIte]; exact ⟨none, r, s, rfl, h, hcm, rfl, rfl⟩
      · simp only [hrem_nz, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨cackU, hcack, _⟩ := ord_of_frontier_refines r.pacer.mtu_bytes r.pacer.total_bytes hdr.acknowledgment h.1
        simp only [hcack, bind_ok]
        exact hafter cackU
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨cackU, hcack, _⟩ := ord_of_frontier_refines r.pacer.mtu_bytes r.pacer.total_bytes hdr.acknowledgment h.1
      simp only [hcack, bind_ok]
      exact hafter cackU

/-! ## `apply_selective_nack` (targeted single-ordinal repair, no rewind, no `acked` clearing) -/

/-- Shared scheduling path in `apply_selective_nack` after confirming `target_ord` is unacked
and not already queued (and not exhausting at `retry_limit`). -/
theorem apply_selective_nack_schedule {g r s} (h : SenderInv g r s) (hcm : CursorLeMin s)
    (targetU nowNs : U64)
    (hexh : s.exhausted = false)
    (huna_le : s.una_ord.val ≤ targetU.val) (hlt_hi : targetU.val < s.high_ord.val)
    (hnot_ack : mem targetU.val (sliceSet s.acked s.una_ord.val s.high_ord.val) = false)
    (hnot_rep : mem targetU.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = false)
    (hretry_ok : targetU = s.una_ord → s.retry_count.val < s.retry_limit.val)
    (hgenFit : s.timer_generation.val + 1 ≤ U64.max)
    (hnowFit : nowNs.val + r.rto_ns.val ≤ U64.max) :
    ∃ (upd : SelectiveNackUpdate) (r' : RoceGenerator) (s' : RoceSelectiveSenderState),
      (do
        let i1 ← if targetU = s.una_ord then s.retry_count + 1#u32 else ok s.retry_count
        let (_, s0) ← ring_set s.pending_repairs targetU
        let i2 ← s.pending_repair_count + 1#u32
        let (s1, i3) ←
          if i2 = 1#u32 then ok (s0, targetU)
          else do
            let i4 ← if targetU < s.repair_cursor then ok targetU else ok s.repair_cursor
            ok (s0, i4)
        let superseded ← if s.active_timer_generation != 0#u64 then ok (some r.rto_deadline_ns) else ok none
        let o ← lift (U64.checked_add s.timer_generation 1#u64)
        let r0 ← core.option.Option.ok_or o ()
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
        match cf with
        | .Continue val =>
          let o1 ← lift (U64.checked_add nowNs r.rto_ns)
          let r1 ← core.option.Option.ok_or o1 ()
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue val1 =>
            ok (core.result.Result.Ok (E := Unit) (some
              ({ target_ord := targetU, scheduled_repair := true, exhausted_now := false,
                 superseded_deadline_ns := superseded, armed_deadline_ns := some val1 } : SelectiveNackUpdate)),
              { r with rto_deadline_ns := val1 },
              { s with
                pending_repairs := s1, pending_repair_count := i2, repair_cursor := i3,
                timer_generation := val, active_timer_generation := val, retry_count := i1 })
          | .Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option SelectiveNackUpdate) (core.convert.FromSame Unit) residual
            ok (r2, r,
              { s with
                pending_repairs := s1, pending_repair_count := i2, repair_cursor := i3,
                timer_generation := val, retry_count := i1 })
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option SelectiveNackUpdate) (core.convert.FromSame Unit) residual
          ok (r1, r,
            { s with
              pending_repairs := s1, pending_repair_count := i2, repair_cursor := i3,
              retry_count := i1 })) = ok (.Ok (some upd), r', s') ∧
      SenderInv g r' s' ∧ CursorLeMin s' ∧
      s'.una_ord = s.una_ord ∧ s'.high_ord = s.high_ord ∧ s'.acked = s.acked ∧
      sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val =
        insertOrd targetU.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) ∧
      (upd.target_ord = targetU ∧ upd.scheduled_repair = true ∧ upd.exhausted_now = false) ∧
      upd.superseded_deadline_ns =
        (if s.active_timer_generation != 0#u64 then some r.rto_deadline_ns else none) ∧
      ∃ d m n c i k, upd.armed_deadline_ns = some d ∧ d.val = nowNs.val + r.rto_ns.val ∧
        r' = {r with rto_deadline_ns := d} ∧
        s' = {s with
          pending_repairs := m, pending_repair_count := n, repair_cursor := c, timer_generation := i
          active_timer_generation := i, retry_count := k} ∧
        i.val = s.timer_generation.val + 1 ∧
        k.val = if targetU = s.una_ord then s.retry_count.val + 1 else s.retry_count.val := by
  have hrep_ring := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdisj0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hret_res : ∃ ret1 : U32,
      (if targetU = s.una_ord then s.retry_count + 1#u32 else ok s.retry_count) = ok ret1 ∧
      ret1.val ≤ s.retry_limit.val ∧
      ret1.val = if targetU = s.una_ord then s.retry_count.val + 1 else s.retry_count.val := by
    by_cases heq : targetU = s.una_ord
    · have hlt := hretry_ok heq
      obtain ⟨ret1, hret1, vret1⟩ := success (U32.add_spec (x := s.retry_count) (y := 1#u32) (by
        rw [show (1#u32).val = 1 from rfl, U32.max_eq]; have := U32.le_max s.retry_limit; omega))
      exact ⟨ret1, by simp [heq, hret1], by rw [vret1]; change s.retry_count.val + 1 ≤ _; omega,
        by rw [ite_eq_left heq, vret1]; rfl⟩
    · exact ⟨s.retry_count, by simp [heq], h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by rw [ite_eq_right heq]⟩
  obtain ⟨ret1, hret_run, hret_le, hret_val⟩ := hret_res
  obtain ⟨_, sR1, hsetRun, _, hringr1, hsetr1⟩ := ring_set_refines s.pending_repairs targetU hrep_ring huna_le hlt_hi
  have hlenr1 : sR1.length = s.pending_repairs.length := by
    obtain ⟨_, w1, h1, h1l, _⟩ := ring_set_spec s.pending_repairs targetU hrep_ring.1 hrep_ring.2.1
    rw [hsetRun, Result.ok.injEq] at h1; cases h1; exact h1l
  have hlen_ins : (insertOrd targetU.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)).length =
      (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).length + 1 := by
    have haux : ∀ (x : Nat) (l : List Nat), isSortedNodup l = true → mem x l = false →
        (insertOrd x l).length = l.length + 1 := by
      intro x l; induction l with
      | nil => intro _ _; rfl
      | cons a rest ih =>
        intro hs hm
        have hne : a ≠ x := by intro he; subst he; simp [mem] at hm
        have hmr : mem x rest = false := by
          cases h1 : mem x rest
          · rfl
          · have : mem x (a :: rest) = true := by simp [mem, (mem_iff_in x rest).mp h1]
            rw [this] at hm; simp at hm
        unfold insertOrd
        split
        · simp
        · split
          · rename_i _ heq; exact absurd heq.symm hne
          · simp [ih (sortedNodup_tail hs) hmr]
    exact haux targetU.val _ (sliceSet_sorted _ _ _) hnot_rep
  have hrc1_le : s.pending_repair_count.val + 1 ≤ U32.max := by
    have hle1 := slicePopcount_le sR1
    rw [slicePopcount_eq_card sR1 s.una_ord.val s.high_ord.val hringr1, hsetr1, hlen_ins] at hle1
    have := hringr1.2.1; rw [U32.max_eq]; omega
  obtain ⟨rc1, hrc1, vrc1⟩ := success (U32.add_spec (x := s.pending_repair_count) (y := 1#u32) hrc1_le)
  rw [show (1#u32).val = 1 from rfl] at vrc1
  have hdisj1 : SliceDisjoint s.acked sR1 := by
    obtain ⟨_, w1, h1, _, _, hbr⟩ := ring_set_spec s.pending_repairs targetU hrep_ring.1 hrep_ring.2.1
    rw [hsetRun, Result.ok.injEq] at h1; cases h1
    have hd0len := hdisj0.1
    refine ⟨by omega, fun wi hwi bi hbi => ?_⟩
    rw [hbr wi (by omega) bi hbi, ← hdisj0.1]
    by_cases hc : wi = (targetU.val / 64) % s.acked.length ∧ bi = targetU.val % 64
    · rcases hc with ⟨rfl, rfl⟩
      have hba : sliceBit s.acked ((targetU.val / 64) % s.acked.length) (targetU.val % 64) = false := by
        rw [mem_sliceSet _ _ _ _ h.acked_ring_full.1] at hnot_ack
        simp [huna_le, hlt_hi] at hnot_ack; exact hnot_ack
      simp [hba]
    · simp only [hc, ↓reduceIte]; exact hdisj0.2 wi hwi bi hbi
  set cur1 := if rc1 = 1#u32 then targetU else if targetU < s.repair_cursor then targetU else s.repair_cursor
  have hcur_ite : (if rc1 = 1#u32 then ok (sR1, targetU)
      else do
        let i4 ← if targetU < s.repair_cursor then ok targetU else ok s.repair_cursor
        ok (sR1, i4)) = ok (sR1, cur1) := by
    dsimp only [cur1]; split
    · rfl
    · split <;> simp [bind_ok]
  have hcur1_b : s.una_ord.val ≤ cur1.val ∧ cur1.val ≤ s.high_ord.val := by
    dsimp only [cur1]; split
    · omega
    · split
      · omega
      · exact ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hcm1 : ∀ x, mem x (sliceSet sR1 s.una_ord.val s.high_ord.val) = true → cur1.val ≤ x := by
    intro x hx
    rw [hsetr1, mem_insertOrd] at hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    dsimp only [cur1]
    split
    · rename_i h1
      have hrc_z : (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).length = 0 := by
        have hv1 : rc1.val = 1 := by rw [h1]; rfl
        omega
      have hemp : sliceSet s.pending_repairs s.una_ord.val s.high_ord.val = [] :=
        List.eq_nil_of_length_eq_zero hrc_z
      rcases hx with rfl | hm
      · exact Nat.le_refl _
      · rw [hemp] at hm; simp [mem] at hm
    · split
      · rename_i _ hlt; rw [UScalar.lt_equiv] at hlt
        rcases hx with rfl | hm
        · exact Nat.le_refl _
        · have := hcm x hm; omega
      · rename_i _ hge; rw [UScalar.lt_equiv] at hge
        rcases hx with rfl | hm
        · omega
        · exact hcm x hm
  obtain ⟨gen1, hgen1, vgen1⟩ := success (U64.add_spec (x := s.timer_generation) (y := 1#u64) hgenFit)
  rw [show (1#u64).val = 1 from rfl] at vgen1
  have hchk_g : U64.checked_add s.timer_generation 1#u64 = some gen1 := u64_checked_add_of_add hgen1
  obtain ⟨dl1, hdl1, vdl1⟩ := success (U64.add_spec (x := nowNs) (y := r.rto_ns) hnowFit)
  have hchk_d : U64.checked_add nowNs r.rto_ns = some dl1 := u64_checked_add_of_add hdl1
  set sup := if s.active_timer_generation != 0#u64 then some r.rto_deadline_ns else none
  have hsup_ite : (if s.active_timer_generation != 0#u64 then ok (some r.rto_deadline_ns) else ok none) = ok sup := by
    dsimp only [sup]; split <;> rfl
  simp only [hret_run, hsetRun, bind_ok, uncurry_apply_pair, hrc1, hcur_ite, hsup_ite, lift,
    hchk_g, hchk_d, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  let s1 : RoceSelectiveSenderState :=
    { s with
      pending_repairs := sR1
      pending_repair_count := rc1
      repair_cursor := cur1
      timer_generation := gen1
      active_timer_generation := gen1
      retry_count := ret1 }
  refine ⟨{ target_ord := targetU, scheduled_repair := true, exhausted_now := false,
            superseded_deadline_ns := sup, armed_deadline_ns := some dl1 },
    { r with rto_deadline_ns := dl1 }, s1, rfl, ?_,
    fun x hx => hcm1 x hx, rfl, rfl, rfl, hsetr1, ⟨rfl, rfl, rfl⟩, rfl,
    _, _, _, _, _, _, rfl, vdl1, rfl, rfl, vgen1, hret_val⟩
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, by dsimp only [s1]; rw [hlenr1]; exact h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hringr1, hdisj1,
    by dsimp only [s1]; rw [hsetr1, hlen_ins, vrc1, hrc0], hcur1_b.1, hcur1_b.2,
    fun h0 => by dsimp only [s1] at h0; omega, hret_le, by simp [s1, hexh],
    by simp [s1, hexh, vgen1, show s.una_ord.val < s.high_ord.val by omega], by simp [s1],
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Shipped `apply_selective_nack` schedules ONLY its named unacknowledged ordinal, never
rewinds `high_ord`, never clears `acked`, ignores already-acknowledged ordinals, and exhausts
cleanly when retrying `una_ord` exceeds `retry_limit`. -/
theorem apply_selective_nack_refines {g r s} (h : SenderInv g r s) (hcm : CursorLeMin s)
    (targetPsn nowNs : U64)
    (hgenFit : s.timer_generation.val + 1 ≤ U64.max)
    (hnowFit : nowNs.val + r.rto_ns.val ≤ U64.max) :
    ∃ res r' s', apply_selective_nack r s targetPsn nowNs = ok (.Ok res, r', s') ∧
      SenderInv g r' s' ∧ CursorLeMin s' ∧
      s'.una_ord = s.una_ord ∧ s'.high_ord = s.high_ord ∧ s'.acked = s.acked ∧
      match res with
      | none => r' = r ∧ s' = s
      | some upd =>
          (upd.target_ord.val < s.una_ord.val ∨
            mem upd.target_ord.val (sliceSet s.acked s.una_ord.val s.high_ord.val) = true →
            s' = s ∧ upd.scheduled_repair = false ∧ upd.exhausted_now = false) ∧
          (∀ x, mem x (sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val) = true →
            x = upd.target_ord.val ∨
            mem x (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true) := by
  unfold apply_selective_nack
  simp only [ge_iff_le, UScalar.le_equiv]
  by_cases hge : r.pacer.total_bytes.val ≤ targetPsn.val
  · simp only [hge, ↓reduceIte]; exact ⟨none, r, s, rfl, h, hcm, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hge, ↓reduceIte]
    obtain ⟨rem, hrem, vrem⟩ := success (U64.rem_spec (x := targetPsn) (y := r.pacer.mtu_bytes) (by have := h.1; omega))
    simp only [hrem, bind_ok]
    by_cases hrem_nz : rem != 0#u64
    · simp only [hrem_nz, ↓reduceIte]; exact ⟨none, r, s, rfl, h, hcm, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hrem_nz, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨targetU, hdiv, vdiv⟩ := success (U64.div_spec (x := targetPsn) (y := r.pacer.mtu_bytes) (by have := h.1; omega))
      simp only [hdiv, bind_ok]
      by_cases hge_hi : s.high_ord.val ≤ targetU.val
      · simp only [hge_hi, ↓reduceIte]; exact ⟨none, r, s, rfl, h, hcm, rfl, rfl, rfl, rfl, rfl⟩
      · have hlt_hi : targetU.val < s.high_ord.val := by omega
        simp only [hge_hi, ↓reduceIte]
        cases hexh : s.exhausted
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [is_complete_refines (ackSize := 32) h]
          simp only [isComplete, selectiveConfig, selectiveSenderState, senderConfig, bind_ok]
          by_cases hcomp : s.una_ord.val ≥ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val
          · simp only [hcomp, decide_true, ↓reduceIte]
            exact ⟨some _, r, s, rfl, h, hcm, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ hx => Or.inr hx⟩
          · simp only [hcomp, decide_false, Bool.false_eq_true, ↓reduceIte, UScalar.lt_equiv]
            by_cases hlt_una : targetU.val < s.una_ord.val
            · simp only [hlt_una, ↓reduceIte]
              exact ⟨some _, r, s, rfl, h, hcm, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ hx => Or.inr hx⟩
            · have huna_le : s.una_ord.val ≤ targetU.val := by omega
              simp only [hlt_una, ↓reduceIte,
                ring_test_in_set s.acked targetU h.acked_ring_full huna_le hlt_hi, bind_ok]
              by_cases hack : mem targetU.val (sliceSet s.acked s.una_ord.val s.high_ord.val) = true
              · simp only [hack, ↓reduceIte]
                exact ⟨some _, r, s, rfl, h, hcm, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ hx => Or.inr hx⟩
              · have hackf : mem targetU.val (sliceSet s.acked s.una_ord.val s.high_ord.val) = false :=
                  Bool.eq_false_iff.mpr hack
                simp only [hackf, Bool.false_eq_true, ↓reduceIte,
                  ring_test_in_set s.pending_repairs targetU h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 huna_le hlt_hi, bind_ok]
                by_cases hrep : mem targetU.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true
                · simp only [hrep, ↓reduceIte]
                  exact ⟨some _, r, s, rfl, h, hcm, rfl, rfl, rfl, fun hbad => by rcases hbad with h1 | h2 <;> simp_all,
                    fun _ hx => Or.inr hx⟩
                · have hrepf : mem targetU.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = false :=
                    Bool.eq_false_iff.mpr hrep
                  simp only [hrepf, Bool.false_eq_true, ↓reduceIte]
                  by_cases heq_una : targetU = s.una_ord
                  · simp only [heq_una, ↓reduceIte]
                    by_cases hlim : s.retry_limit.val ≤ s.retry_count.val
                    · simp only [hlim, ↓reduceIte]
                      obtain ⟨sup, r', s', hexRun, hinv', hcm', _, huna', hhi', hack', hemp', _⟩ :=
                        exhaust_selective_sender_refines h true (by omega) hgenFit
                      simp only [hexRun, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
                      refine ⟨some _, r', s', rfl, hinv', hcm', huna', hhi', hack', ?_, ?_⟩
                      · intro hbad; exfalso; rcases hbad with h1 | h2
                        · dsimp only at h1; omega
                        · dsimp only at h2; rw [heq_una] at hackf; rw [hackf] at h2; simp at h2
                      · intro x hx; rw [hemp'] at hx; simp [mem] at hx
                    · simp only [hlim, ↓reduceIte]
                      obtain ⟨upd, r', s', hrun, hinv', hcm', huna', hhi', hack', hset', ⟨hto, _, _⟩, _⟩ :=
                        apply_selective_nack_schedule h hcm s.una_ord nowNs hexh (by omega) (by rw [← heq_una]; exact hlt_hi)
                          (by rw [heq_una] at hackf; exact hackf) (by rw [heq_una] at hrepf; exact hrepf) (fun _ => by omega) hgenFit hnowFit
                      simp only [↓reduceIte, UScalar.lt_equiv, hexh] at hrun
                      refine ⟨some upd, r', s', hrun, hinv', hcm', huna', hhi', hack', ?_, ?_⟩
                      · intro hbad; exfalso
                        rcases hbad with h1 | h2
                        · rw [hto] at h1; omega
                        · rw [heq_una] at hackf; rw [hto, hackf] at h2; simp at h2
                      · intro x hx
                        rw [hset', mem_insertOrd] at hx
                        simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
                        rcases hx with rfl | hm
                        · exact Or.inl (congrArg UScalar.val hto.symm)
                        · exact Or.inr hm
                  · simp only [heq_una, ↓reduceIte]
                    obtain ⟨upd, r', s', hrun, hinv', hcm', huna', hhi', hack', hset', ⟨hto, _, _⟩, _⟩ :=
                      apply_selective_nack_schedule h hcm targetU nowNs hexh huna_le hlt_hi hackf hrepf
                        (fun heq => absurd heq heq_una) hgenFit hnowFit
                    simp only [heq_una, ↓reduceIte, UScalar.lt_equiv, hexh] at hrun
                    refine ⟨some upd, r', s', hrun, hinv', hcm', huna', hhi', hack', ?_, ?_⟩
                    · intro hbad; exfalso
                      rcases hbad with h1 | h2
                      · rw [hto] at h1; omega
                      · rw [hto, hackf] at h2; simp at h2
                    · intro x hx
                      rw [hset', mem_insertOrd] at hx
                      simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
                      rcases hx with rfl | hm
                      · exact Or.inl (congrArg UScalar.val hto.symm)
                      · exact Or.inr hm
        · simp only [↓reduceIte]
          exact ⟨some _, r, s, rfl, h, hcm, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ hx => Or.inr hx⟩

/-! ## `live_selective_timeout` and `apply_selective_timeout` -/

theorem live_selective_timeout_refines {g r s} (token : event.PayloadId) (nowNs : U64) :
    live_selective_timeout r s token nowNs =
      ok (liveTimeout (selectiveSenderState g r s) nowNs.val s.timer_generation.val &&
        decide (r.pacing_timer_payload = token)) := by
  unfold live_selective_timeout liveTimeout selectiveSenderState
  cases hexh : s.exhausted
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, UScalar.lt_equiv]
    by_cases hlt : s.una_ord.val < s.high_ord.val
    · simp only [hlt, ↓reduceIte, decide_true, Bool.true_and]
      by_cases hnz : s.active_timer_generation.val ≠ 0
      · have hne : (s.active_timer_generation != 0#u64) = true := by
          simp [bne_iff_ne, hnz]
        simp only [hne, ↓reduceIte, UScalar.eq_equiv]
        by_cases hgen : s.active_timer_generation.val = s.timer_generation.val
        · by_cases hdl : r.rto_deadline_ns.val = nowNs.val
          · simp [hgen, hdl, show s.timer_generation.val ≠ 0 by omega]
          · simp [hgen, hdl]
        · simp [hgen]
      · have hne : (s.active_timer_generation != 0#u64) = false := by
          simp [UScalar.eq_equiv]; omega
        simp [hne, hnz]
    · simp [hlt]
  · simp

/-- Shipped `apply_selective_timeout`:
- exhausts cleanly when `retry_count ≥ retry_limit`,
- otherwise schedules exactly `[una_ord, high_ord) \ acked` in strictly increasing order
  (`repair_cursor = una_ord`, restoring `CursorLeMin`), increments `retry_count`, and re-arms
  the generation-tagged timer at `now_ns + rto_ns`. -/
theorem apply_selective_timeout_full {g r s} (h : SenderInv g r s)
    (hexh : s.exhausted = false) (huna_lt : s.una_ord.val < s.high_ord.val)
    (nowNs : U64)
    (hgenFit : s.timer_generation.val + 1 ≤ U64.max)
    (hnowFit : nowNs.val + r.rto_ns.val ≤ U64.max) :
    ∃ upd r' s', apply_selective_timeout r s nowNs = ok (.Ok upd, r', s') ∧
      SenderInv g r' s' ∧ CursorLeMin s' ∧
      s'.una_ord = s.una_ord ∧ s'.high_ord = s.high_ord ∧ s'.acked = s.acked ∧
      (if s.retry_count.val ≥ s.retry_limit.val then
        upd.exhausted_now = true ∧ upd.armed_deadline_ns = none ∧
        s'.exhausted = true ∧ s'.active_timer_generation = 0#u64 ∧ r'.rto_deadline_ns = 0#u64 ∧
        sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val = []
      else
        upd.exhausted_now = false ∧
        s'.exhausted = false ∧
        s'.retry_count.val = s.retry_count.val + 1 ∧
        s'.repair_cursor = s.una_ord ∧
        s'.timer_generation.val = s.timer_generation.val + 1 ∧
        s'.active_timer_generation = s'.timer_generation ∧
        r'.rto_deadline_ns.val = nowNs.val + r.rto_ns.val ∧
        upd.armed_deadline_ns = some r'.rto_deadline_ns ∧
        sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val =
          diffOrd (rangeOrd s.una_ord.val s.high_ord.val) (sliceSet s.acked s.una_ord.val s.high_ord.val)) ∧
      (∃ d w, r' = {r with rto_deadline_ns := d, window_parked := w} ∧ (upd.exhausted_now = false → w = r.window_parked)) ∧
      ∃ m n c i j k e, s' = {s with
        pending_repairs := m, pending_repair_count := n, repair_cursor := c, timer_generation := i
        active_timer_generation := j, retry_count := k, exhausted := e} ∧
        (upd.exhausted_now = true → i.val = s.timer_generation.val + 1 ∧ k = s.retry_count) := by
  unfold apply_selective_timeout
  simp only [ge_iff_le, UScalar.le_equiv]
  have hnotcomp : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    have := h.2.2.2.2.2.2.2.2.2.1; omega
  by_cases hlim : s.retry_limit.val ≤ s.retry_count.val
  · simp only [hlim, ↓reduceIte]
    obtain ⟨sup, r', s', hexRun, hinv', hcm', hex', huna', hhi', hack', hemp', _, _, hgen', hact', hdl', _, _, _, _,
        rfl, m, gen, rfl⟩ := exhaust_selective_sender_full h false hnotcomp hgenFit
    simp only [hexRun, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_, _, _, rfl, hinv', hcm', huna', hhi', hack', ⟨rfl, rfl, hex', hact', hdl', hemp'⟩,
      ⟨_, _, rfl, fun no => by cases no⟩, _, _, _, _, _, _, _, rfl, fun _ => ⟨hgen', rfl⟩⟩
  · simp only [hlim, ↓reduceIte]
    obtain ⟨ret1, hret1, vret1⟩ := success (U32.add_spec (x := s.retry_count) (y := 1#u32) (by
      rw [show (1#u32).val = 1 from rfl, U32.max_eq]; have := U32.le_max s.retry_limit; omega))
    rw [show (1#u32).val = 1 from rfl] at vret1
    obtain ⟨cnt, sR1, hfill, hlenr1, hringr1, hdisj1, hsetr1, hcnt1⟩ :=
      ring_fill_unacked_refines s.acked s.pending_repairs s.una_ord s.high_ord
        h.acked_ring_full h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    obtain ⟨gen1, hgen1, vgen1⟩ := success (U64.add_spec (x := s.timer_generation) (y := 1#u64) hgenFit)
    rw [show (1#u64).val = 1 from rfl] at vgen1
    have hchk_g : U64.checked_add s.timer_generation 1#u64 = some gen1 := u64_checked_add_of_add hgen1
    obtain ⟨dl1, hdl1, vdl1⟩ := success (U64.add_spec (x := nowNs) (y := r.rto_ns) hnowFit)
    have hchk_d : U64.checked_add nowNs r.rto_ns = some dl1 := u64_checked_add_of_add hdl1
    simp only [hret1, hfill, bind_ok, uncurry_apply_pair, lift, hchk_g, hchk_d,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    let s1 : RoceSelectiveSenderState :=
      { s with
        pending_repairs := sR1
        pending_repair_count := cnt
        repair_cursor := s.una_ord
        timer_generation := gen1
        active_timer_generation := gen1
        retry_count := ret1 }
    have hcm1 : CursorLeMin s1 := by
      intro x hx
      dsimp only [s1] at hx ⊢
      rw [mem_sliceSet _ _ _ _ hringr1.1] at hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      exact hx.1.1
    refine ⟨_, { r with rto_deadline_ns := dl1 }, s1, rfl, ?_, hcm1, rfl, rfl, rfl,
      ⟨rfl, hexh, vret1, rfl, vgen1, rfl, vdl1, rfl, hsetr1⟩, ⟨_, _, rfl, fun _ => rfl⟩,
      _, _, _, _, _, _, _, rfl, fun no => by cases no⟩
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, by dsimp only [s1]; rw [hlenr1]; exact h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hringr1, hdisj1, hcnt1,
      Nat.le_refl _, h.2.2.2.2.2.2.2.2.1, fun _ => rfl, by dsimp only [s1]; omega, by simp [s1, hexh],
      by simp [s1, hexh, vgen1, huna_lt], by simp [s1],
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem apply_selective_timeout_refines {g r s} (h : SenderInv g r s)
    (hexh : s.exhausted = false) (huna_lt : s.una_ord.val < s.high_ord.val)
    (nowNs : U64)
    (hgenFit : s.timer_generation.val + 1 ≤ U64.max)
    (hnowFit : nowNs.val + r.rto_ns.val ≤ U64.max) :
    ∃ upd r' s', apply_selective_timeout r s nowNs = ok (.Ok upd, r', s') ∧
      SenderInv g r' s' ∧ CursorLeMin s' ∧
      s'.una_ord = s.una_ord ∧ s'.high_ord = s.high_ord ∧ s'.acked = s.acked ∧
      if s.retry_count.val ≥ s.retry_limit.val then
        upd.exhausted_now = true ∧ upd.armed_deadline_ns = none ∧
        s'.exhausted = true ∧ s'.active_timer_generation = 0#u64 ∧ r'.rto_deadline_ns = 0#u64 ∧
        sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val = []
      else
        upd.exhausted_now = false ∧
        s'.exhausted = false ∧
        s'.retry_count.val = s.retry_count.val + 1 ∧
        s'.repair_cursor = s.una_ord ∧
        s'.timer_generation.val = s.timer_generation.val + 1 ∧
        s'.active_timer_generation = s'.timer_generation ∧
        r'.rto_deadline_ns.val = nowNs.val + r.rto_ns.val ∧
        upd.armed_deadline_ns = some r'.rto_deadline_ns ∧
        sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val =
          diffOrd (rangeOrd s.una_ord.val s.high_ord.val) (sliceSet s.acked s.una_ord.val s.high_ord.val) := by
  obtain ⟨upd, r', s', run, inv, cur, a, b, c, spec, -⟩ :=
    apply_selective_timeout_full h hexh huna_lt nowNs hgenFit hnowFit
  exact ⟨upd, r', s', run, inv, cur, a, b, c, spec⟩

/-! ## `RoceSelectiveSenderView.of` -/

theorem sender_view_refines {g r s} (h : SenderInv g r s) :
    ∃ v, RoceSelectiveSenderView.of g r s = ok v ∧
      let st := selectiveSenderState g r s
      v.una_ord.val = st.unaOrd ∧
      v.snd_una.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val st.unaOrd ∧
      v.high_ord.val = st.highOrd ∧
      v.acked_count.val = st.acked.length ∧
      v.pending_repair_count.val = st.pendingRepairs.length ∧
      v.timer_generation.val = st.timerGeneration ∧
      v.rto_deadline_ns.map UScalar.val = st.activeTimer.map (·.deadlineNs) ∧
      v.retry_count.val = st.retryCount ∧
      v.exhausted = st.exhausted ∧
      v.credit_quanta.val = st.creditQuanta ∧
      pacer v.pacer = st.pacer ∧
      v.next_tick_ns.map UScalar.val = st.nextTickNs ∧
      status v.status = st.status ∧
      v.grid_anchor_ns.val = st.gridAnchorNs := by
  obtain ⟨ac, hac, vac⟩ := bitmap_popcount_refines s.acked h.acked_ring_full
  have hrc := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have huna := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hstopped : image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq
      g.next_emission.status .Stopped = ok (decide (status g.next_emission.status = .stopped)) := by
    cases g.next_emission.status <;> rfl
  have hunparked : ∀ p : RocePacerState,
      core.cmp.PartialEq.ne.trait_default RocePacerState.Insts.CoreCmpPartialEqRocePacerState p .Parked =
        ok (decide (pacer p ≠ .parked)) := by
    intro p; cases p <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      RocePacerState.Insts.CoreCmpPartialEqRocePacerState.eq, pacer] <;> decide
  set pU : RocePacerState :=
    if r.pacer_armed then .Armed
    else if s.exhausted then .Parked
    else if decide (status g.next_emission.status = .stopped) then .Stopped
    else .Parked
  have hp_ite :
      (if r.pacer_armed then ok (g, s, RocePacerState.Armed)
       else do
         let (fgs, rps) ←
           if s.exhausted then ok (g, RocePacerState.Parked)
           else do
             let b ← image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq g.next_emission.status .Stopped
             let rps1 ← if b then ok RocePacerState.Stopped else ok RocePacerState.Parked
             ok (g, rps1)
         ok (fgs, s, rps)) = ok (g, s, pU) := by
    dsimp only [pU]
    cases r.pacer_armed <;> cases s.exhausted
    · simp [hstopped, bind_ok]; split <;> simp [bind_ok]
    · simp [bind_ok]
    · simp
    · simp
  have hp_eq : pacer pU = selectivePacer r.pacer_armed s.exhausted g.next_emission.status := by
    dsimp only [pU, selectivePacer]
    by_cases hs : status g.next_emission.status = .stopped <;>
      cases r.pacer_armed <;> cases s.exhausted <;> simp [pacer, hs]
  unfold RoceSelectiveSenderView.of
  simp only [hp_ite, bind_ok, uncurry_apply_pair, hac, hunparked, core.bool.Bool.then_some]
  refine ⟨{
      una_ord := s.una_ord
      snd_una := r.snd_una
      high_ord := s.high_ord
      bytes_emitted := g.bytes_emitted
      packets_emitted := g.packets_emitted
      acked_count := ac
      pending_repair_count := s.pending_repair_count
      timer_generation := s.timer_generation
      active_timer_generation := s.active_timer_generation
      rto_deadline_ns := if (s.active_timer_generation != 0#u64) then some r.rto_deadline_ns else none
      retry_count := s.retry_count
      exhausted := s.exhausted
      credit_quanta := r.pacer.credit_quanta
      pacer := pU
      next_tick_ns := if decide (pacer pU ≠ .parked) then some g.next_emission.departure_time_ns else none
      status := g.next_emission.status
      grid_anchor_ns := r.pacer.first_pacing_time_ns },
    by split <;> split <;> simp [bind_ok], rfl, huna, rfl, vac, hrc, rfl, ?_, rfl, rfl, rfl, hp_eq, ?_, rfl, rfl⟩
  · dsimp only [selectiveSenderState]
    by_cases hnz : s.active_timer_generation.val ≠ 0
    · have hne : (s.active_timer_generation != 0#u64) = true := by simp [bne_iff_ne, hnz]
      simp [hne, hnz]
    · have hne : (s.active_timer_generation != 0#u64) = false := by simp [UScalar.eq_equiv]; omega
      simp [hne, hnz]
  · dsimp only [selectiveSenderState]
    rw [hp_eq]
    by_cases hp : selectivePacer r.pacer_armed s.exhausted g.next_emission.status = .parked <;> simp [hp]

end SelectiveProof
