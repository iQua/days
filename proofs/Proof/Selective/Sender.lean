import Proof.Roce.Window
import Proof.Selective.Receiver

/-!
# A Rust sender with selective recovery, seen as a sender of the specification

`selectiveConfig` and `selectiveSenderState` read the Rust sender. `SenderInv` is what every step keeps. The file also has the
functions that only look at the sender: whether it is complete, its next packet and its window, and the row that a trace shows.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce
  RustTime.roce_selective SelectiveSpec
open RoceProof (senderConfig widen_product window_bound_all machineBound machineWindow)

/-! ## The state -/

/-- The configuration of the specification. The size of an ACK is not in the state of the sender, so it is a parameter. -/
def selectiveConfig (r : RoceGenerator) (s : RoceSelectiveSenderState) (ackSize : Nat) : Config where
  sender := senderConfig r
  ackSizeBytes := ackSize
  reorderPackets := s.reorder_packets.val
  retryLimit := s.retry_limit.val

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
  lastFrameNs := r.pacer.first_pacing_time_ns.val
  pacer := CardProof.pacerOf s.exhausted g.next_emission r.pacer_armed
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
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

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

/-! ## The end, and the next packet -/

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

/-! ## The window -/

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

end SelectiveProof
