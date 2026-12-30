import Proof.Nscc.Config
import Proof.Nscc.Pack
import Proof.Nscc.Lists
import Proof.Card.Decide
import Proof.Selective.Apply
import Proof.Selective.Send
import Proof.Selective.Settle

/-!
# The controller beside selective recovery

Selective recovery stays as it is. This file is about what NSCC adds to its steps: the packets that a step has newly taken for lost
or has taken off the list, and how often a packet was sent again. `Stands` relates the Rust sender to `NsccSpec.Sender`. Each
theorem takes the step of recovery as given, as the group Selective proves it.
-/

namespace NsccProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce_selective
open SelectiveSpec (mem isSortedNodup sizeOfOrd totalPackets SelectiveSenderState)
open SelectiveProof (SenderInv sliceSet sliceBit selectiveConfig selectiveSenderState SliceDisjoint RingInv)

/-! ## A Rust sender is valid in the sense of the specification -/

theorem valid_of_inv {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState} (ack : Nat)
    (h : SenderInv g r s) : SelectiveSpec.validSenderState (selectiveConfig r s ack) (selectiveSenderState g r s) = true := by
  have f := h.facts
  have full := h.acked_ring_full
  have una := h.una_not_acked
  have t1 := u64_lt s.timer_generation
  have t2 := u64_lt r.rto_deadline_ns
  have t3 := u64_lt r.pacer.first_pacing_time_ns
  have top : LeanGuard.Days.Roce.maxU64 = 18446744073709551615 := rfl
  simp only [SelectiveSpec.validSenderState, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f.order, f.high⟩, f.span⟩, SelectiveProof.sliceSet_sorted _ _ _⟩, ?_⟩, SelectiveProof.sliceSet_sorted _ _ _⟩, ?_⟩,
    f.retries⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    have hx' : mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) = true := (SelectiveProof.mem_iff_in _ _).mpr hx
    have range := hx'
    rw [SelectiveProof.mem_sliceSet _ _ _ _ full.1] at range
    simp only [Bool.and_eq_true, decide_eq_true_eq] at range ⊢
    have : x ≠ s.una_ord.val := by
      rintro rfl
      exact absurd (una.symm.trans hx') (by simp)
    exact ⟨by show s.una_ord.val < x; omega, range.1.2⟩
  · rw [List.all_eq_true]
    intro x hx
    have hx' : mem x (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true := (SelectiveProof.mem_iff_in _ _).mpr hx
    have range := hx'
    rw [SelectiveProof.mem_sliceSet _ _ _ _ f.repairRing.1] at range
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at range ⊢
    refine ⟨range.1, ?_⟩
    show mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) = false
    cases both : mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) with
    | false => rfl
    | true => exact absurd hx' (by rw [SelectiveProof.sliceSet_disjoint_of_SliceDisjoint full f.apart x both]; simp)
  · show (!s.exhausted || _) = true
    cases on : s.exhausted with
    | false => rfl
    | true =>
      obtain ⟨none, off, -, more⟩ := f.ended on
      simp only [selectiveSenderState, f.no_repairs none, off]
      simp [selectiveConfig, RoceProof.senderConfig, more]
  · have timer := f.timer
    simp only [selectiveSenderState]
    by_cases on : s.active_timer_generation.val ≠ 0
    · have := timer.mp on
      simp [on, this]
    · have := fun x => on (timer.mpr x)
      simp only [on, ite_false, Option.isSome_none, beq_iff_eq]
      cases ex : s.exhausted with
      | true => simp
      | false =>
        have : ¬ s.una_ord.val < s.high_ord.val := fun z => this ⟨ex, z⟩
        simp [this]
  · simp only [selectiveSenderState]
    by_cases on : s.active_timer_generation.val ≠ 0
    · have := f.generation on
      simp only [on, ne_eq, not_false_eq_true, ite_true, Option.all_some, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, decide_eq_true this⟩
    · simp [on]
  · show s.timer_generation.val ≤ _; omega
  · show r.pacer.first_pacing_time_ns.val ≤ _; omega
  · have := f.first
    simp only [selectiveSenderState, Option.isSome_map, beq_iff_eq]
    rw [Bool.eq_iff_iff, this]
    simp

/-! ## How often a packet was sent again -/

/-- The bit of a packet in a ring. -/
def bitOf (words : Slice U64) (ord : Nat) : Bool := sliceBit words ((ord / 64) % words.length) (ord % 64)

/-- What the two rings say of a packet. -/
def resendsOf (n : nscc.NsccSender) (ord : Nat) : Nat :=
  if bitOf n.resent ord then (if bitOf n.resent_often ord then 2 else 1) else 0

/-- The size of the rings. -/
structure Rings (n : nscc.NsccSender) (words : Nat) : Prop where
  some : 0 < words
  most : words ≤ 510
  resent : n.resent.length = words
  often : n.resent_often.length = words
  /-- Who was sent again more than once was sent again. -/
  nested : ∀ ord, bitOf n.resent_often ord = true → bitOf n.resent ord = true

theorem resends_refines {n : nscc.NsccSender} {words : Nat} (h : Rings n words) (ord : U64) :
    ∃ k, nscc.NsccSender.resends n ord = ok k ∧ k.val = resendsOf n ord.val := by
  have e1 := SelectiveProof.ring_test_refines n.resent ord (by rw [h.resent]; exact h.some) (by rw [h.resent]; exact h.most)
  have e2 := SelectiveProof.ring_test_refines n.resent_often ord (by rw [h.often]; exact h.some) (by rw [h.often]; exact h.most)
  unfold nscc.NsccSender.resends resendsOf bitOf
  simp only [e1, e2, bind_ok]
  cases sliceBit n.resent ((ord.val / 64) % n.resent.length) (ord.val % 64) with
  | false => exact ⟨0#u8, by simp, by simp⟩
  | true =>
    cases sliceBit n.resent_often ((ord.val / 64) % n.resent_often.length) (ord.val % 64) with
    | false => exact ⟨1#u8, by simp, by simp⟩
    | true => exact ⟨2#u8, by simp, by simp⟩

/-- The records of the specification say the same as the rings, for each packet on its way, and there is no other record. -/
def Known (n : nscc.NsccSender) (una high : Nat) (acked : List Nat) (q : NsccSpec.Sender) : Prop :=
  ∀ ord, (q.record ord).map (·.resends) =
    if una ≤ ord ∧ ord < high ∧ mem ord acked = false then some (resendsOf n ord) else none

/-! ## The sender -/

/-- The Rust sender stands for the sender of the specification. `budget` is the sum of the bytes of all events so far. -/
structure Stands (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (n : nscc.NsccSender)
    (bytes budget : Nat) (q : NsccSpec.Sender) : Prop where
  recovered : SenderInv g r s
  good : Good n.config bytes
  mtu : n.config.mtu_bytes = r.pacer.mtu_bytes
  recovery : q.recovery = selectiveSenderState g r s
  control : q.control = stateOf n.state
  room : Room (configOf n.config) bytes budget 0 (stateOf n.state)
  rings : Rings n s.acked.length
  known : Known n s.una_ord.val s.high_ord.val q.recovery.acked q

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState} {n : nscc.NsccSender}
  {bytes budget : Nat} {q : NsccSpec.Sender}

/-! ## The bytes that wait -/

/-- The bytes of all packets that wait to be sent again. -/
def waiting (r : RoceGenerator) (q : SelectiveSenderState) : Nat :=
  (q.pendingRepairs.map (sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val)).sum

theorem waiting_bytes_refines (h : SenderInv g r s) (mtuTop : r.pacer.mtu_bytes.val ≤ 4294967295) :
    ∃ w, nscc.waiting_bytes r.pacer.mtu_bytes r.pacer.total_bytes s = ok w ∧ w.val = waiting r (selectiveSenderState g r s) := by
  have f := h.facts
  have n0 : (0#u64).val = 0 := by simp
  have n1 : (1#u64).val = 1 := by simp
  obtain ⟨packets, e1, v1⟩ := SelectiveProof.total_packets_refines r.pacer.mtu_bytes r.pacer.total_bytes f.mtu
  have countTop := u32_lt s.pending_repair_count
  have sum := sum_sizes (total := r.pacer.total_bytes.val) f.mtu
    (SelectiveProof.sliceSet_sorted s.pending_repairs s.una_ord.val s.high_ord.val) (fun x hx => by
      have := (SelectiveProof.mem_iff_in _ _).mpr hx
      rw [SelectiveProof.mem_sliceSet _ _ _ _ f.repairRing.1] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have := f.high
      omega)
  rw [← f.count, ← v1] at sum
  have product : s.pending_repair_count.val * r.pacer.mtu_bytes.val ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) mtuTop
  obtain ⟨all, e2, v2⟩ := mul64 (x := UScalar.cast .U64 s.pending_repair_count) (y := r.pacer.mtu_bytes) (by rw [wide32]; omega)
  rw [wide32] at v2
  unfold nscc.waiting_bytes waiting
  rw [show (selectiveSenderState g r s).pendingRepairs = sliceSet s.pending_repairs s.una_ord.val s.high_ord.val from rfl, sum]
  simp only [lift, bind_ok, e1, e2]
  by_cases none : UScalar.cast .U64 s.pending_repair_count = 0#u64
  · have zero : s.pending_repair_count.val = 0 := by rw [← wide32, none, n0]
    rw [ite_eq_left none, f.no_repairs zero, zero]
    exact ⟨_, rfl, by simp [mem]⟩
  · have some : 0 < s.pending_repair_count.val := by
      have : ¬ (UScalar.cast .U64 s.pending_repair_count).val = 0 := fun z => none (UScalar.eq_of_val_eq (by rw [z, n0]))
      rw [wide32] at this
      omega
    have packetsPos : 0 < packets.val := by
      have h1 := f.high
      have h2 : s.una_ord.val < s.high_ord.val := by
        by_contra no
        have empty : sliceSet s.pending_repairs s.una_ord.val s.high_ord.val = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro x hx
          have := (SelectiveProof.mem_iff_in _ _).mpr hx
          rw [SelectiveProof.mem_sliceSet _ _ _ _ f.repairRing.1] at this
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          omega
        have := f.count
        rw [empty] at this
        simp at this
        omega
      omega
    rw [ite_eq_right none]
    obtain ⟨last, e3, v3⟩ := sub64 (x := packets) (y := 1#u64) (by rw [n1]; omega)
    rw [n1] at v3
    by_cases top : s.high_ord = packets
    · rw [ite_eq_left top]
      -- The ring said whether the last packet waits.
      have test : ring_test s.pending_repairs last =
          ok (mem (packets.val - 1) (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) := by
        rw [SelectiveProof.ring_test_refines _ _ f.repairRing.1 f.repairRing.2.1,
          SelectiveProof.mem_sliceSet _ _ _ _ f.repairRing.1, v3]
        by_cases low : s.una_ord.val ≤ packets.val - 1
        · simp [low, show packets.val - 1 < s.high_ord.val by rw [top]; omega]
        · exfalso
          have := f.order
          have empty : s.una_ord.val = s.high_ord.val := by rw [top] at this ⊢; omega
          have count := f.count
          rw [empty] at count
          have none : sliceSet s.pending_repairs s.high_ord.val s.high_ord.val = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro x hx
            have := (SelectiveProof.mem_iff_in _ _).mpr hx
            rw [SelectiveProof.mem_sliceSet _ _ _ _ f.repairRing.1] at this
            simp only [Bool.and_eq_true, decide_eq_true_eq] at this
            omega
          rw [none] at count
          simp at count
          omega
      simp only [e3, bind_ok, test]
      split
      · have start := SelectiveProof.packet_start (total := r.pacer.total_bytes.val) (ord := last.val) f.mtu (by omega)
        obtain ⟨size, e4, v4⟩ := SelectiveProof.size_of_ord_refines r.pacer.mtu_bytes r.pacer.total_bytes last (by omega)
        obtain ⟨less, e5, v5⟩ := sub64 (x := UScalar.cast .U64 s.pending_repair_count) (y := 1#u64) (by rw [wide32, n1]; omega)
        rw [wide32, n1] at v5
        have product' : less.val * r.pacer.mtu_bytes.val ≤ 4294967294 * 4294967295 := Nat.mul_le_mul (by omega) mtuTop
        obtain ⟨some', e6, v6⟩ := mul64 (x := less) (y := r.pacer.mtu_bytes) (by omega)
        have sizeTop : size.val ≤ r.pacer.mtu_bytes.val := by rw [v4]; exact Nat.min_le_left _ _
        obtain ⟨w, e7, v7⟩ := add64 (x := some') (y := size) (by omega)
        exact ⟨w, by simp only [e5, e6, e4, e7, bind_ok], by rw [v7, v6, v5, v4, v3]⟩
      · exact ⟨all, rfl, v2⟩
    · rw [ite_eq_right top]
      have notLast : ¬ mem (packets.val - 1) (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true := by
        intro h
        rw [SelectiveProof.mem_sliceSet _ _ _ _ f.repairRing.1] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have h1 := f.high
        exact top (UScalar.eq_of_val_eq (by omega))
      rw [ite_eq_right notLast]
      exact ⟨all, rfl, v2⟩

/-! ## What the sender could do if it were its turn -/

/-- **`need` is `need`.** -/
theorem need_refines (ack : Nat) (h : Stands g r s n bytes budget q) (few : budget < mostEvents) :
    ∃ k, nscc.need r s n = ok k ∧
      CardProof.needOf k = NsccSpec.need (selectiveConfig r s ack) (configOf n.config) q := by
  have f := h.recovered.facts
  have can := can_send_refines h.good h.room few
  have order := f.order
  obtain ⟨way, e1, v1⟩ := sub64 (x := s.high_ord) (y := s.una_ord) order
  have full : (way >= UScalar.cast .U64 s.reorder_packets) ↔ s.una_ord.val + s.reorder_packets.val ≤ s.high_ord.val := by
    simp only [ge_iff_le, UScalar.le_equiv, wide32, v1]; omega
  have n0 : (0#u32).val = 0 := by simp
  have empty : (s.pending_repair_count = 0#u32) ↔
      (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).isEmpty = true := by
    rw [f.repairs_empty]
    exact ⟨fun h => decide_eq_true ((congrArg UScalar.val h).trans n0),
      fun h => UScalar.eq_of_val_eq ((of_decide_eq_true h).trans n0.symm)⟩
  unfold nscc.need NsccSpec.need
  rw [SelectiveProof.is_complete_refines (ackSize := ack) h.recovered, SelectiveProof.has_send_work_refines (ackSize := ack) h.recovered,
    can, ← h.control]
  have ended : q.recovery.exhausted = s.exhausted := by rw [h.recovery]; rfl
  have una : q.recovery.unaOrd = s.una_ord.val := by rw [h.recovery]; rfl
  have high : q.recovery.highOrd = s.high_ord.val := by rw [h.recovery]; rfl
  have pending : q.recovery.pendingRepairs = sliceSet s.pending_repairs s.una_ord.val s.high_ord.val := by rw [h.recovery]; rfl
  dsimp only
  rw [ended, una, high, pending, show (selectiveConfig r s ack).reorderPackets = s.reorder_packets.val from rfl, h.recovery]
  simp only [bind_ok, e1, lift]
  cases SelectiveSpec.isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) with
  | true => exact ⟨.Finished, by simp, by simp [CardProof.needOf]⟩
  | false =>
    cases s.exhausted with
    | true => exact ⟨.Exhausted, by simp, by simp [CardProof.needOf]⟩
    | false =>
      cases SelectiveSpec.hasSendWork (selectiveConfig r s ack) (selectiveSenderState g r s) with
      | false => exact ⟨.Rest, by simp, by simp [CardProof.needOf]⟩
      | true =>
        cases NsccSpec.canSend (configOf n.config) q.control with
        | false => exact ⟨.Rest, by simp, by simp [CardProof.needOf]⟩
        | true =>
          by_cases c1 : s.pending_repair_count = 0#u32
          · by_cases c2 : way >= UScalar.cast .U64 s.reorder_packets
            · exact ⟨.Rest, by simp [c1, c2], by simp [CardProof.needOf, empty.mp c1, full.mp c2]⟩
            · exact ⟨.Send, by simp [c1, c2], by
                simp [CardProof.needOf, empty.mp c1, show ¬ s.una_ord.val + s.reorder_packets.val ≤ s.high_ord.val from
                  fun x => c2 (full.mpr x)]⟩
          · have c1' : (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).isEmpty = false := by
              simpa using fun x => c1 (empty.mpr x)
            exact ⟨.Send, by simp [c1], by simp [CardProof.needOf, c1']⟩

/-! ## The records after a step -/

theorem record_kept (q : NsccSpec.Sender) (keep : Nat → Bool) (recovery : SelectiveSenderState) (control : NsccSpec.State) (ord : Nat) :
    NsccSpec.Sender.record ⟨recovery, control, q.records.filter fun p => keep p.1⟩ ord =
      if keep ord = true then q.record ord else none := by
  unfold NsccSpec.Sender.record
  dsimp only
  rw [find_kept]
  split <;> rfl

/-- The place of a packet in a ring. -/
theorem places {words lo hi x y : Nat} (some : 0 < words) (span : hi - lo ≤ words * 64) (hx : lo ≤ x ∧ x < hi) (hy : lo ≤ y ∧ y < hi)
    (ne : x ≠ y) : ¬ ((x / 64) % words = (y / 64) % words ∧ x % 64 = y % 64) :=
  fun h => ne (SelectiveProof.no_alias_after_wrap some span hx.1 hx.2 hy.1 hy.2 h.1 h.2)

theorem bit_after {words words' : Slice U64} {ord : Nat} {new : Bool} (len : words'.length = words.length) (some : 0 < words.length)
    (after : ∀ w < words.length, ∀ b < 64, sliceBit words' w b =
      if w = (ord / 64) % words.length ∧ b = ord % 64 then new else sliceBit words w b) (x : Nat) :
    bitOf words' x = if (x / 64) % words.length = (ord / 64) % words.length ∧ x % 64 = ord % 64 then new else bitOf words x := by
  unfold bitOf
  rw [len]
  exact after _ (Nat.mod_lt _ some) _ (Nat.mod_lt _ (by decide))

/-! ## A packet leaves -/

/-- **`frame` is `OnSend` with the new record.** `ord` and `bytes` are the packet that selective recovery sends. -/
theorem frame_refines (h : Stands g r s n bytes budget q) (ack : Nat) (now ord size : U64) (inv : SenderInv g' r' s')
    (sent : SelectiveProof.Sent g r s now g' r' s') {emitted : LeanGuard.Days.Roce.Emission} {timer : Option Nat}
    (next : SelectiveSpec.nextOrdinal (selectiveConfig r s ack) (selectiveSenderState g r s) = some ord.val)
    (step : SelectiveSpec.send (selectiveConfig r s ack) now.val (selectiveSenderState g r s) =
      some ({ selectiveSenderState g' r' s' with pacer := .resting }, emitted, timer))
    (is : size.val = emitted.bytes) (few : budget + size.val < mostEvents) :
    ∃ n', nscc.NsccSender.frame n ord size emitted.retransmission = ok n' ∧
      Stands g' r' s' n' bytes (budget + size.val) ⟨selectiveSenderState g' r' s', NsccSpec.onSend emitted.bytes q.control,
        (ord.val, NsccSpec.SendRecord.sentAgain (q.record ord.val) now.val) :: q.records.filter (·.1 ≠ ord.val)⟩ := by
  have f := h.recovered.facts
  have f' := inv.facts
  have rings := h.rings
  have valid := valid_of_inv ack h.recovered
  obtain ⟨-, -, sortedR, repairs⟩ := SelectiveProof.valid_parts valid
  have mtu : r'.pacer.mtu_bytes = r.pacer.mtu_bytes := by obtain ⟨_, _, e⟩ := sent.sender; rw [e]
  obtain ⟨ring, una⟩ : s'.acked = s.acked ∧ s'.una_ord = s.una_ord := by
    obtain ⟨_, _, _, _, _, _, _, e⟩ := sent.selective; rw [e]; exact ⟨rfl, rfl⟩
  generalize top : s'.high_ord = hi at *
  obtain ⟨c, e1, v1, room⟩ := on_send_refines h.room size few
  have words : s.acked.length * 64 ≥ s.reorder_packets.val := by
    have := SelectiveProof.bitmapWords_bounds f.reorder f.reorderMax
    rw [f.ackedWords]; omega
  have span' : hi.val - s.una_ord.val ≤ s.acked.length * 64 := by
    have := f'.span
    have more : s'.reorder_packets = s.reorder_packets := by obtain ⟨_, _, _, _, _, _, _, e⟩ := sent.selective; rw [e]
    rw [una, top, more] at this; omega
  -- The other packets keep what the sender knows of them.
  have others : ∀ (n' : nscc.NsccSender), n'.config = n.config → n'.state = c → Rings n' s.acked.length →
      mem ord.val (sliceSet s.acked s.una_ord.val hi.val) = false → s.una_ord.val ≤ ord.val → ord.val < hi.val →
      sliceSet s.acked s.una_ord.val hi.val = sliceSet s.acked s.una_ord.val s.high_ord.val →
      (∀ x, x ≠ ord.val → x < hi.val → x < s.high_ord.val) → s.high_ord.val ≤ hi.val →
      resendsOf n' ord.val = (NsccSpec.SendRecord.sentAgain (q.record ord.val) now.val).resends →
      (∀ x, s.una_ord.val ≤ x → x < hi.val → x ≠ ord.val → resendsOf n' x = resendsOf n x) →
      Stands g' r' s' n' bytes (budget + size.val) ⟨selectiveSenderState g' r' s', NsccSpec.onSend emitted.bytes q.control,
          (ord.val, NsccSpec.SendRecord.sentAgain (q.record ord.val) now.val) :: q.records.filter (·.1 ≠ ord.val)⟩ := by
    intro n' config state rings' free low high same below up here there
    refine ⟨inv, config ▸ h.good, by rw [config, mtu]; exact h.mtu, rfl, by rw [state, v1, h.control, is], by rw [config, state]; exact room,
      by rw [ring]; exact rings', ?_⟩
    intro x
    show Option.map _ (Option.map _ (List.find? _ (_ :: _))) = if s'.una_ord.val ≤ x ∧ x < s'.high_ord.val ∧
      mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = false then _ else _
    rw [ring, una, top]
    by_cases eq : x = ord.val
    · subst eq
      rw [ite_eq_left ⟨low, high, free⟩, List.find?_cons_of_pos (by simp), here]
      rfl
    · rw [List.find?_cons_of_neg (by simpa using fun e => eq e.symm)]
      have old := h.known x
      have kept := record_kept q (fun y => decide (y ≠ ord.val)) q.recovery q.control x
      rw [ite_eq_left (by simpa using eq)] at kept
      unfold NsccSpec.Sender.record at kept old
      dsimp only at kept
      rw [kept, old, h.recovery, same]
      show (if s.una_ord.val ≤ x ∧ x < s.high_ord.val ∧ mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) = false then _ else _) = _
      by_cases inside : s.una_ord.val ≤ x ∧ x < hi.val
      · rw [there x inside.1 inside.2 eq]
        have := below x eq inside.2
        simp [inside, this]
      · rw [ite_eq_right (fun z => inside ⟨z.1, by omega⟩), ite_eq_right (fun z => inside ⟨z.1, z.2.1⟩)]
  unfold nscc.NsccSender.frame
  unfold SelectiveSpec.send at step
  rw [next] at step
  simp only [Option.map_some, Option.some.injEq] at step
  cases again : (!(selectiveSenderState g r s).pendingRepairs.isEmpty) with
  | true =>
    simp only [again, ite_true, Prod.mk.injEq] at step
    obtain ⟨state, em, -⟩ := step
    have high : s.high_ord.val = hi.val := by rw [← top]; exact congrArg (·.highOrd) state
    have waits : mem ord.val (selectiveSenderState g r s).pendingRepairs = true :=
      (SelectiveProof.nextOrdinal_min_repair valid next (by intro z; rw [z] at again; simp at again)).1
    obtain ⟨low, up, free⟩ := repairs _ waits
    replace low : s.una_ord.val ≤ ord.val := low
    replace up : ord.val < s.high_ord.val := up
    have retx : emitted.retransmission = true := by rw [← em]
    have old := h.known ord.val
    rw [h.recovery, ite_eq_left ⟨low, up, free⟩] at old
    obtain ⟨record, isRecord, count⟩ := Option.map_eq_some_iff.mp old
    have again' : (NsccSpec.SendRecord.sentAgain (q.record ord.val) now.val).resends = min 2 (resendsOf n ord.val + 1) := by
      rw [isRecord, ← count]; rfl
    obtain ⟨clear, w1, e2, l2, v2, b2⟩ := SelectiveProof.ring_set_spec n.resent ord (by rw [rings.resent]; exact rings.some)
      (by rw [rings.resent]; exact rings.most)
    have bits := bit_after (new := true) l2 (by rw [rings.resent]; exact rings.some) b2
    have v2' : clear = !bitOf n.resent ord.val := v2
    simp only [retx, e2, bind_ok]
    cases was : bitOf n.resent ord.val with
    | false =>
      rw [was] at v2'
      simp only [v2', Bool.not_false, ite_true, bind_ok, e1]
      have never : bitOf n.resent_often ord.val = false := by
        cases o : bitOf n.resent_often ord.val with
        | false => rfl
        | true => exact absurd (rings.nested _ o) (by rw [was]; simp)
      refine ⟨{ n with resent := w1, state := c }, by simp, others _ rfl rfl ⟨rings.some, rings.most, l2.trans rings.resent, rings.often, fun x o => ?_⟩ (by rw [← high]; exact free)
        low (by omega) (by rw [← high]) (fun x _ hx => by omega) (by omega) ?_ ?_⟩
      · show bitOf w1 x = true
        rw [bits]; split
        · rfl
        · exact rings.nested x o
      · rw [again']
        simp [resendsOf, bits, never, was]
      · intro x lx hx ne
        have := places rings.some span' ⟨lx, hx⟩ ⟨low, by omega⟩ ne
        have b1 : bitOf w1 x = bitOf n.resent x := by rw [bits, ite_eq_right (by rw [rings.resent]; exact this)]
        simp only [resendsOf, b1]
    | true =>
      rw [was] at v2'
      obtain ⟨clear', w2, e3, l3, -, b3⟩ := SelectiveProof.ring_set_spec n.resent_often ord (by rw [rings.often]; exact rings.some)
        (by rw [rings.often]; exact rings.most)
      have bits' := bit_after (new := true) l3 (by rw [rings.often]; exact rings.some) b3
      simp only [v2', Bool.not_true, bind_ok, e3, e1]
      refine ⟨{ n with resent := w1, resent_often := w2, state := c }, by simp,
        others _ rfl rfl ⟨rings.some, rings.most, l2.trans rings.resent, l3.trans rings.often, fun x o => ?_⟩
        (by rw [← high]; exact free) low (by omega) (by rw [← high]) (fun x _ hx => by omega) (by omega) ?_ ?_⟩
      · show bitOf w1 x = true
        have o' : bitOf w2 x = true := o
        rw [bits'] at o'
        rw [bits]
        split
        · rfl
        · rename_i no
          rw [ite_eq_right (by rw [rings.often, ← rings.resent]; exact no)] at o'
          exact rings.nested x o'
      · rw [again']
        simp only [resendsOf, bits, bits', was]
        cases bitOf n.resent_often ord.val <;> simp
      · intro x lx hx ne
        have := places rings.some span' ⟨lx, hx⟩ ⟨low, by omega⟩ ne
        have b1 : bitOf w1 x = bitOf n.resent x := by rw [bits, ite_eq_right (by rw [rings.resent]; exact this)]
        have b2 : bitOf w2 x = bitOf n.resent_often x := by rw [bits', ite_eq_right (by rw [rings.often]; exact this)]
        simp only [resendsOf, b1, b2]
  | false =>
    simp only [again, Bool.false_eq_true, ite_false] at step
    have none' : (selectiveSenderState g r s).pendingRepairs = [] := by simpa using again
    have ordIs : ord.val = s.high_ord.val := by
      unfold SelectiveSpec.nextOrdinal at next
      split at next
      · simp at next
      · rw [none'] at next
        dsimp only at next
        split at next
        · exact (Option.some.inj next).symm
        · simp at next
    have facts : emitted.retransmission = false ∧ hi.val = s.high_ord.val + 1 ∧
        sliceSet s.acked s.una_ord.val hi.val = sliceSet s.acked s.una_ord.val s.high_ord.val := by
      split at step
      · simp only [Prod.mk.injEq] at step
        obtain ⟨state, em, -⟩ := step
        refine ⟨by rw [← em], by rw [← top]; exact (congrArg (·.highOrd) state).symm, ?_⟩
        rw [← ring, ← una, ← top]
        exact (congrArg (·.acked) state).symm.trans
          (show sliceSet s.acked s.una_ord.val s.high_ord.val = sliceSet s'.acked s'.una_ord.val s.high_ord.val by rw [ring, una])
      · simp only [Prod.mk.injEq] at step
        obtain ⟨state, em, -⟩ := step
        refine ⟨by rw [← em], by rw [← top]; exact (congrArg (·.highOrd) state).symm, ?_⟩
        rw [← ring, ← una, ← top]
        exact (congrArg (·.acked) state).symm.trans
          (show sliceSet s.acked s.una_ord.val s.high_ord.val = sliceSet s'.acked s'.una_ord.val s.high_ord.val by rw [ring, una])
    obtain ⟨retx, high, same⟩ := facts
    have order := f.order
    have free : mem ord.val (sliceSet s.acked s.una_ord.val hi.val) = false := by
      rw [same, SelectiveProof.mem_sliceSet _ _ _ _ h.recovered.acked_ring_full.1]
      simp [ordIs]
    have old := h.known ord.val
    rw [ite_eq_right (by omega)] at old
    have noRecord : q.record ord.val = none := by simpa using old
    obtain ⟨b1, w1, e2, l2, -, bs2⟩ := SelectiveProof.ring_clear_spec n.resent ord (by rw [rings.resent]; exact rings.some)
      (by rw [rings.resent]; exact rings.most)
    obtain ⟨b2, w2, e3, l3, -, bs3⟩ := SelectiveProof.ring_clear_spec n.resent_often ord (by rw [rings.often]; exact rings.some)
      (by rw [rings.often]; exact rings.most)
    have bits := bit_after (new := false) l2 (by rw [rings.resent]; exact rings.some) bs2
    have bits' := bit_after (new := false) l3 (by rw [rings.often]; exact rings.some) bs3
    simp only [retx, e2, e3, bind_ok, e1]
    refine ⟨{ n with resent := w1, resent_often := w2, state := c }, by simp,
        others _ rfl rfl ⟨rings.some, rings.most, l2.trans rings.resent, l3.trans rings.often, fun x o => ?_⟩ free
      (by omega) (by omega) same (fun x _ hx => by omega) (by omega) ?_ ?_⟩
    · show bitOf w1 x = true
      have o' : bitOf w2 x = true := o
      rw [bits'] at o'
      rw [bits]
      split at o'
      · simp at o'
      · rename_i no
        rw [ite_eq_right (by rw [rings.resent, ← rings.often]; exact no)]
        exact rings.nested x o'
    · rw [noRecord]
      simp [resendsOf, bits, NsccSpec.SendRecord.sentAgain]
    · intro x lx hx ne
      have := places rings.some span' ⟨lx, hx⟩ ⟨by omega, by omega⟩ ne
      have b1 : bitOf w1 x = bitOf n.resent x := by rw [bits, ite_eq_right (by rw [rings.resent]; exact this)]
      have b2 : bitOf w2 x = bitOf n.resent_often x := by rw [bits', ite_eq_right (by rw [rings.often]; exact this)]
      simp only [resendsOf, b1, b2]

/-! ## An acknowledgment -/

theorem answered_refines (h : Stands g r s n bytes budget q) (ord : U64) :
    ∃ k, nscc.NsccSender.answered n s ord = ok k ∧ (q.record ord.val).map (·.resends) = k.map (·.val) := by
  have full := h.recovered.acked_ring_full
  obtain ⟨k, e, v⟩ := resends_refines h.rings ord
  have known := h.known ord.val
  rw [h.recovery] at known
  unfold nscc.NsccSender.answered
  simp only [ge_iff_le, UScalar.lt_equiv, UScalar.le_equiv]
  by_cases low : ord.val < s.una_ord.val
  · exact ⟨none, by simp [low], by rw [known, ite_eq_right (by omega)]; rfl⟩
  by_cases high : s.high_ord.val ≤ ord.val
  · exact ⟨none, by simp [low, high], by rw [known, ite_eq_right (by omega)]; rfl⟩
  have test := SelectiveProof.ring_test_in_set s.acked ord full (by omega) (by omega)
  simp only [low, high, ite_false, test, bind_ok]
  have acked : (selectiveSenderState g r s).acked = sliceSet s.acked s.una_ord.val s.high_ord.val := rfl
  rw [acked] at known
  cases got : mem ord.val (sliceSet s.acked s.una_ord.val s.high_ord.val) with
  | true => exact ⟨none, by simp, by rw [known, ite_eq_right (by simp [got])]; rfl⟩
  | false => exact ⟨some k, by simp [e], by rw [known, ite_eq_left ⟨by omega, by omega, got⟩, ← v]; rfl⟩

/-- What the ACK said, read from its 24 bytes: see `ack_carries`. -/
structure Says (header : nscc.RoceNsccAckHeader) (a : NsccSpec.AckPacket) (time trigger : U64) : Prop where
  units : header.rcvd_units.val = a.rcvdUnits
  marked : nscc.RoceNsccAckHeader.ce_echo header = ok a.sack.ceEcho
  retx : nscc.RoceNsccAckHeader.retransmission header = ok a.retx
  time : nscc.RoceNsccAckHeader.time_ns header = ok time
  packet : nscc.RoceNsccAckHeader.trigger_ord header = ok trigger
  same : trigger.val = a.sack.triggerOrd

theorem exhausted_kept {c : SelectiveSpec.Config} {now : Nat} {a : SelectiveSpec.SelectiveAck} {x y : SelectiveSenderState}
    {timers : SelectiveSpec.TimerChange} (step : SelectiveSpec.applyAck c now a x = some (y, timers)) :
    y.exhausted = x.exhausted ∧ (x.exhausted = true → y = x) := by
  unfold SelectiveSpec.applyAck at step
  dsimp only at step
  split at step
  · simp at step
  split at step
  · simp only [Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, -⟩ := step
    exact ⟨rfl, fun _ => rfl⟩
  · rename_i live
    simp only [Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, -⟩ := step
    exact ⟨rfl, fun on => absurd on live⟩

/-- An ACK gives back only the repairs it cancels and counts only the increase in received units.
An exhausted sender ignores both. -/
def ackCharge (exhausted : Bool) (before after units prev : Nat) : Nat :=
  if exhausted then 0 else (before - after) + NsccSpec.newlyRcvd units prev

/-- **An ACK is `controlAck`.** `before_ack` runs before selective recovery applies the ACK, and `ack` after it. `meant`: if the
round trip counts, the time in the ACK is that of the last copy, which `last_copy` proves. -/
theorem ack_refines (h : Stands g r s n bytes budget q) (ackSize : Nat) (now : U64) (header : nscc.RoceNsccAckHeader)
    (a : NsccSpec.AckPacket) {time trigger : U64} (said : Says header a time trigger) (inv : SenderInv g r' s')
    (same : SelectiveProof.Applied r r' s s') {timers : SelectiveSpec.TimerChange}
    (step : SelectiveSpec.applyAck (selectiveConfig r s ackSize) now.val a.sack (selectiveSenderState g r s) =
      some (SelectiveProof.applied g r s r' s', timers))
    (meant : ∀ x ∈ q.record a.sack.triggerOrd, x.resends = a.retx.toNat → time.val = x.sentNs + a.serviceNs)
    (early : now.val ≤ maxTimeNs) (known : 256 * a.rcvdUnits ≤ bytes)
    (few : budget + ackCharge s.exhausted (waiting r (selectiveSenderState g r s))
      (waiting r' (selectiveSenderState g r' s')) a.rcvdUnits n.state.prev_rcvd_units.val < mostEvents) :
    ∃ before n', nscc.NsccSender.before_ack n r.pacer.total_bytes s header = ok before ∧
      nscc.NsccSender.ack n r'.pacer.total_bytes s' before header now = ok n' ∧
      Stands g r' s' n' bytes (budget + ackCharge s.exhausted (waiting r (selectiveSenderState g r s))
        (waiting r' (selectiveSenderState g r' s')) a.rcvdUnits n.state.prev_rcvd_units.val) ⟨selectiveSenderState g r' s',
        NsccSpec.controlAck (selectiveConfig r s ackSize) (configOf n.config) now.val a (SelectiveProof.applied g r s r' s') q,
        q.records.filter fun p => decide (s'.una_ord.val ≤ p.1) && !mem p.1 (sliceSet s'.acked s'.una_ord.val s'.high_ord.val)⟩ := by
  have f := h.recovered.facts
  have f' := inv.facts
  have valid := valid_of_inv ackSize h.recovered
  have mtuTop : r.pacer.mtu_bytes.val ≤ 4294967295 := by rw [← h.mtu]; exact h.good.small.mtuTop
  obtain ⟨rise, high, kept, fewer, -⟩ := SelectiveProof.applyAck_adds valid step
  have ended := (exhausted_kept step).1
  replace rise : s.una_ord.val ≤ s'.una_ord.val := rise
  replace high : s'.high_ord.val = s.high_ord.val := high
  replace ended : s'.exhausted = s.exhausted := ended
  have pacer : r'.pacer = r.pacer := by obtain ⟨_, _, e⟩ := same.sender; rw [e]
  obtain ⟨w1, e1, v1⟩ := waiting_bytes_refines h.recovered mtuTop
  obtain ⟨w2, e2, v2⟩ := waiting_bytes_refines inv (by rw [pacer]; exact mtuTop)
  rw [← v1, ← v2] at few ⊢
  unfold waiting at v2
  rw [pacer] at e2 v2
  obtain ⟨k, e3, v3⟩ := answered_refines h trigger
  have reorder : s'.reorder_packets = s.reorder_packets := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := same.selective; rfl
  have words : s'.acked.length = s.acked.length := by rw [f'.ackedWords, f.ackedWords, reorder]
  have sum := sum_less (sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val)
    (SelectiveProof.sliceSet_sorted s.pending_repairs s.una_ord.val s.high_ord.val)
    (SelectiveProof.sliceSet_sorted s'.pending_repairs s'.una_ord.val s'.high_ord.val) (fun x hx => (fewer x hx).1)
  -- The records that are left are those of the packets that are still on their way.
  have records : ∀ (n' : nscc.NsccSender) (control : NsccSpec.State), n'.resent = n.resent → n'.resent_often = n.resent_often →
      Known n' s'.una_ord.val s'.high_ord.val (sliceSet s'.acked s'.una_ord.val s'.high_ord.val)
        ⟨selectiveSenderState g r' s', control, q.records.filter fun p => decide (s'.una_ord.val ≤ p.1) &&
          !mem p.1 (sliceSet s'.acked s'.una_ord.val s'.high_ord.val)⟩ := by
    intro n' control r1 r2 x
    rw [record_kept q (fun y => decide (s'.una_ord.val ≤ y) && !mem y (sliceSet s'.acked s'.una_ord.val s'.high_ord.val))]
    have old := h.known x
    rw [h.recovery] at old
    have bits : resendsOf n' x = resendsOf n x := by unfold resendsOf; rw [r1, r2]
    by_cases keep : s'.una_ord.val ≤ x ∧ mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = false
    · rw [ite_eq_left (by simp [keep]), old, bits]
      have free : mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) = false := by
        cases got : mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) with
        | false => rfl
        | true =>
          rcases kept x (Or.inr got) with less | more
          · have less' : x < s'.una_ord.val := less
            omega
          · exact absurd (more.symm.trans keep.2) (by simp)
      show (if s.una_ord.val ≤ x ∧ x < s.high_ord.val ∧ mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) = false then _ else _) = _
      have low : s.una_ord.val ≤ x := by omega
      by_cases inside : x < s.high_ord.val
      · rw [ite_eq_left ⟨low, inside, free⟩, ite_eq_left ⟨keep.1, by omega, keep.2⟩]
      · rw [ite_eq_right (fun z => inside z.2.1), ite_eq_right (fun z => inside (high ▸ z.2.1))]
    · rw [ite_eq_right (by simpa using keep), ite_eq_right (fun z => keep ⟨z.1, z.2.2⟩)]
      rfl
  have rings : ∀ n' : nscc.NsccSender, n'.resent = n.resent → n'.resent_often = n.resent_often → Rings n' s'.acked.length := by
    intro n' r1 r2
    exact ⟨by rw [words]; exact h.rings.some, by rw [words]; exact h.rings.most, by rw [r1, words]; exact h.rings.resent,
      by rw [r2, words]; exact h.rings.often, by rw [r1, r2]; exact h.rings.nested⟩
  have first : nscc.NsccSender.before_ack n r.pacer.total_bytes s header = ok ⟨w1, k⟩ := by
    unfold nscc.NsccSender.before_ack
    simp only [h.mtu, e1, said.packet, e3, bind_ok]
  unfold nscc.NsccSender.ack NsccSpec.controlAck
  rw [h.recovery, pacer]
  cases over : s.exhausted with
  | true =>
    refine ⟨_, n, first, by simp [ended, over], inv, h.good, by rw [pacer]; exact h.mtu, rfl, ?_, h.room, rings n rfl rfl, records n _ rfl rfl⟩
    rw [ite_eq_left (show (selectiveSenderState g r s).exhausted = true from over)]
    exact h.control
  | false =>
    rw [ite_eq_right (show ¬ (selectiveSenderState g r s).exhausted = true by simp [selectiveSenderState, over])]
    have less : w2.val ≤ w1.val := by rw [v1, v2]; unfold waiting; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq sum)
    obtain ⟨d, e4, v4⟩ := sub64 less
    simp only [ackCharge, over, Bool.false_eq_true, ite_false, ← v4, ← Nat.add_assoc] at few ⊢
    have back : (NsccSpec.sizesOf (selectiveConfig r s ackSize)
        (NsccSpec.unmarked (selectiveSenderState g r s) (SelectiveProof.applied g r s r' s'))).sum = d.val := by
      rw [v4, v1, v2]
      unfold waiting
      exact (Nat.eq_sub_of_add_eq sum)
    obtain ⟨x, e5, v5, room⟩ := on_unmark_refines h.room d (by omega)
    obtain ⟨t, e6, v6⟩ := round_trip_refines (q.record a.sack.triggerOrd) k a.retx now time a.serviceNs
      (by rw [← said.same]; exact v3) meant
    have short : ∀ z ∈ t, z.val ≤ maxTimeNs := by
      intro z hz
      rw [Option.mem_def.mp hz] at v6
      obtain ⟨rec, -, sampled⟩ := Option.bind_eq_some_iff.mp v6
      unfold NsccSpec.calculateRtt at sampled
      split at sampled
      · have : now.val - (rec.sentNs + a.serviceNs) = z.val := Option.some.inj sampled; omega
      · simp at sampled
    have unitsIs : (UScalar.cast .U64 header.rcvd_units).val = a.rcvdUnits := by rw [wide32, said.units]
    have prev : x.prev_rcvd_units.val = n.state.prev_rcvd_units.val := congrArg NsccSpec.State.prevRcvdUnits v5
    obtain ⟨y, e7, v7, room'⟩ := on_ack_refines h.good room now (UScalar.cast .U64 header.rcvd_units) a.sack.ceEcho t
      ⟨a.rcvdUnits, a.sack.ceEcho, a.retx, a.serviceNs, q.record a.sack.triggerOrd⟩ (by rwa [unitsIs, prev]) early
      (by rw [unitsIs]; exact known) short unitsIs.symm rfl v6
    rw [unitsIs, prev] at room'
    refine ⟨_, { n with state := y }, first, ?_, inv, h.good, by rw [pacer]; exact h.mtu, rfl, ?_, room', rings _ rfl rfl, records _ _ rfl rfl⟩
    · simp only [ended, over, Bool.false_eq_true, ite_false, h.mtu, e2, e4, e5, said.retx, said.time, e6, said.marked, e7, lift, bind_ok]
    · rw [v7, v5, h.control, back]

/-! ## A trimmed packet -/

theorem marked_one {before after : SelectiveSenderState} {target : Nat} (sorted : isSortedNodup after.pendingRepairs = true)
    (sole : ∀ x, mem x after.pendingRepairs = true → x = target ∨ mem x before.pendingRepairs = true) :
    NsccSpec.marked before after =
      if mem target after.pendingRepairs = true ∧ mem target before.pendingRepairs = false then [target] else [] := by
  apply SelectiveProof.sortedNodup_ext (filter_sorted _ sorted)
  · split <;> rfl
  intro x
  rw [Bool.eq_iff_iff]
  rw [SelectiveProof.mem_iff_in, List.mem_filter, ← SelectiveProof.mem_iff_in]
  simp only [Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    rcases sole x h1 with rfl | old
    · rw [ite_eq_left ⟨h1, h2⟩]; simp [mem]
    · exact absurd (old.symm.trans h2) (by simp)
  · intro hx
    split at hx
    · rename_i new
      have : x = target := by simpa [SelectiveProof.mem_iff_in] using hx
      subst this
      exact new
    · simp [mem] at hx

open SelectiveProof (onClock) in
/-- A deadline beyond the clock is the only thing that the stored state changes. -/
theorem clocked_nack {c : SelectiveSpec.Config} {now : Nat} {a : SelectiveSpec.SelectiveNack} {x y : SelectiveSenderState}
    {timers : SelectiveSpec.TimerChange} (step : (SelectiveSpec.applyNack c now a x).map onClock = some (y, timers)) :
    y.unaOrd = x.unaOrd ∧ y.highOrd = x.highOrd ∧ y.acked = x.acked ∧
      ∀ z, mem z y.pendingRepairs = true → z = a.targetOrd ∨ mem z x.pendingRepairs = true := by
  obtain ⟨⟨t, k⟩, exact_, clock⟩ := Option.map_eq_some_iff.mp step
  obtain ⟨una, high, acked, -, sole⟩ := SelectiveProof.applyNack_one exact_
  cases clock
  exact ⟨una, high, acked, sole⟩

/-- **A NACK that queues its packet is `OnNACK`** with the record of that packet. -/
theorem nack_refines (h : Stands g r s n bytes budget q) (ackSize : Nat) (now target sent : U64) (reason : NsccSpec.TrimReason) (retx : Bool)
    (a : SelectiveSpec.SelectiveNack) (is : target.val = a.targetOrd) (inv : SenderInv g r' s')
    (same : SelectiveProof.Applied r r' s s') {timers : SelectiveSpec.TimerChange}
    (step : (SelectiveSpec.applyNack (selectiveConfig r s ackSize) now.val a (selectiveSenderState g r s)).map SelectiveProof.onClock =
      some (SelectiveProof.applied g r s r' s', timers))
    (queued : mem a.targetOrd (selectiveSenderState g r' s').pendingRepairs = true ∧
      mem a.targetOrd (selectiveSenderState g r s).pendingRepairs = false)
    (meant : ∀ x ∈ q.record a.targetOrd, x.resends = retx.toNat → sent.val = x.sentNs)
    (early : now.val ≤ maxTimeNs)
    (few : budget + sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val a.targetOrd < mostEvents) :
    ∃ n', nscc.NsccSender.nack n r.pacer.total_bytes target sent retx now = ok n' ∧
      Stands g r' s' n' bytes (budget + sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val a.targetOrd)
        ⟨selectiveSenderState g r' s',
        NsccSpec.controlNack (selectiveConfig r s ackSize) (configOf n.config) now.val reason retx a.targetOrd
          (SelectiveProof.applied g r s r' s') q, q.records⟩ := by
  have f := h.recovered.facts
  have f' := inv.facts
  obtain ⟨una, high, acked, sole⟩ := clocked_nack step
  replace una : s'.una_ord.val = s.una_ord.val := una
  replace high : s'.high_ord.val = s.high_ord.val := high
  replace acked : sliceSet s'.acked s'.una_ord.val s'.high_ord.val = sliceSet s.acked s.una_ord.val s.high_ord.val := acked
  obtain ⟨low, up, free⟩ := (SelectiveProof.valid_parts (valid_of_inv ackSize inv)).2.2.2 _ queued.1
  replace low : s'.una_ord.val ≤ a.targetOrd := low
  replace up : a.targetOrd < s'.high_ord.val := up
  replace free : mem a.targetOrd (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = false := free
  have news := marked_one (before := selectiveSenderState g r s) (after := SelectiveProof.applied g r s r' s')
    (SelectiveProof.sliceSet_sorted s'.pending_repairs s'.una_ord.val s'.high_ord.val) sole
  rw [ite_eq_left (show mem a.targetOrd (SelectiveProof.applied g r s r' s').pendingRepairs = true ∧ _ from queued)] at news
  have reorder : s'.reorder_packets = s.reorder_packets := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := same.selective; rfl
  have words : s'.acked.length = s.acked.length := by rw [f'.ackedWords, f.ackedWords, reorder]
  have pacer : r'.pacer = r.pacer := by obtain ⟨_, _, e⟩ := same.sender; rw [e]
  have old := h.known a.targetOrd
  rw [h.recovery, ite_eq_left ⟨by omega, by omega, (congrArg (mem _) acked).symm.trans free⟩] at old
  obtain ⟨record, isRecord, count⟩ := Option.map_eq_some_iff.mp old
  obtain ⟨k, e1, v1⟩ := resends_refines h.rings target
  obtain ⟨t, e2, v2⟩ := round_trip_refines (some record) (some k) retx now sent 0 (by simp [count, v1, is]) (by
    intro x hx z; cases hx; exact meant record isRecord z)
  have start := SelectiveProof.packet_start (total := r.pacer.total_bytes.val) (ord := target.val) f.mtu (by have := f.high; omega)
  obtain ⟨size, e3, v3⟩ := SelectiveProof.size_of_ord_refines r.pacer.mtu_bytes r.pacer.total_bytes target (by omega)
  obtain ⟨y, e4, v4, room⟩ := on_nack_refines h.good h.room now size t ⟨reason, size.val, retx, record⟩
    (by rwa [v3, is]) early rfl v2
  rw [v3, is] at room
  refine ⟨{ n with state := y }, ?_, inv, h.good, by rw [pacer]; exact h.mtu, rfl, ?_, room,
    ⟨by rw [words]; exact h.rings.some, by rw [words]; exact h.rings.most, by rw [words]; exact h.rings.resent,
      by rw [words]; exact h.rings.often, h.rings.nested⟩, ?_⟩
  · unfold nscc.NsccSender.nack
    simp only [e1, bind_ok, e2, h.mtu, e3, e4]
  · rw [v4]
    unfold NsccSpec.controlNack
    rw [h.recovery, news, isRecord, h.control, v3, is]
    rfl
  · intro x
    have old := h.known x
    rw [h.recovery] at old
    show Option.map _ (q.record x) = if s'.una_ord.val ≤ x ∧ x < s'.high_ord.val ∧
      mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = false then _ else _
    rw [acked, una, high]
    exact old

/-- A NACK that queues nothing leaves the controller alone. -/
theorem nack_idle (h : Stands g r s n bytes budget q) (ackSize : Nat) (now : Nat) (reason : NsccSpec.TrimReason) (retx : Bool)
    (a : SelectiveSpec.SelectiveNack) {timers : SelectiveSpec.TimerChange}
    (step : (SelectiveSpec.applyNack (selectiveConfig r s ackSize) now a (selectiveSenderState g r s)).map SelectiveProof.onClock =
      some (SelectiveProof.applied g r s r' s', timers))
    (idle : ¬ (mem a.targetOrd (selectiveSenderState g r' s').pendingRepairs = true ∧
      mem a.targetOrd (selectiveSenderState g r s).pendingRepairs = false)) :
    NsccSpec.controlNack (selectiveConfig r s ackSize) (configOf n.config) now reason retx a.targetOrd
      (SelectiveProof.applied g r s r' s') q = q.control := by
  have sole := (clocked_nack step).2.2.2
  have news := marked_one (before := selectiveSenderState g r s) (after := SelectiveProof.applied g r s r' s')
    (SelectiveProof.sliceSet_sorted s'.pending_repairs s'.una_ord.val s'.high_ord.val) sole
  rw [ite_eq_right (show ¬ (mem a.targetOrd (SelectiveProof.applied g r s r' s').pendingRepairs = true ∧ _) from idle)] at news
  unfold NsccSpec.controlNack
  rw [h.recovery, news]

/-! ## The timeout -/

/-- **A live timeout is `OnInferredLoss` for each packet that it has newly queued.** -/
theorem timeout_refines (h : Stands g r s n bytes budget q) (ackSize : Nat) (now : U64) (inv : SenderInv g r' s')
    (same : SelectiveProof.Applied r r' s s') {timers : SelectiveSpec.TimerChange}
    (step : (SelectiveProof.applied g r s r' s', timers) =
      SelectiveProof.onClock (SelectiveSpec.applyTimeout (selectiveConfig r s ackSize) now.val (selectiveSenderState g r s)))
    (few : budget + (waiting r' (selectiveSenderState g r' s') - waiting r (selectiveSenderState g r s)) < mostEvents) :
    ∃ w n', nscc.waiting_bytes r.pacer.mtu_bytes r.pacer.total_bytes s = ok w ∧
      nscc.NsccSender.timeout n r'.pacer.total_bytes s' w = ok n' ∧
      Stands g r' s' n' bytes (budget + (waiting r' (selectiveSenderState g r' s') - waiting r (selectiveSenderState g r s)))
        ⟨selectiveSenderState g r' s',
        NsccSpec.controlTimeout (selectiveConfig r s ackSize) (configOf n.config) (SelectiveProof.applied g r s r' s') q, q.records⟩ := by
  have f := h.recovered.facts
  have f' := inv.facts
  have valid := valid_of_inv ackSize h.recovered
  have mtuTop : r.pacer.mtu_bytes.val ≤ 4294967295 := by rw [← h.mtu]; exact h.good.small.mtuTop
  have state : SelectiveProof.applied g r s r' s' =
      (SelectiveProof.onClock (SelectiveSpec.applyTimeout (selectiveConfig r s ackSize) now.val (selectiveSenderState g r s))).1 :=
    congrArg Prod.fst step
  have repairs : (SelectiveProof.applied g r s r' s').pendingRepairs =
      (SelectiveSpec.applyTimeout (selectiveConfig r s ackSize) now.val (selectiveSenderState g r s)).1.pendingRepairs := by
    rw [state]; rfl
  have frame : (SelectiveProof.applied g r s r' s').unaOrd = s.una_ord.val ∧ (SelectiveProof.applied g r s r' s').highOrd = s.high_ord.val ∧
      (SelectiveProof.applied g r s r' s').acked = sliceSet s.acked s.una_ord.val s.high_ord.val := by
    rw [state]
    unfold SelectiveSpec.applyTimeout
    split <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨una, high, acked⟩ := frame
  replace una : s'.una_ord.val = s.una_ord.val := una
  replace high : s'.high_ord.val = s.high_ord.val := high
  replace acked : sliceSet s'.acked s'.una_ord.val s'.high_ord.val = sliceSet s.acked s.una_ord.val s.high_ord.val := acked
  have reorder : s'.reorder_packets = s.reorder_packets := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := same.selective; rfl
  have words : s'.acked.length = s.acked.length := by rw [f'.ackedWords, f.ackedWords, reorder]
  have pacer : r'.pacer = r.pacer := by obtain ⟨_, _, e⟩ := same.sender; rw [e]
  obtain ⟨w1, e1, v1⟩ := waiting_bytes_refines h.recovered mtuTop
  obtain ⟨w2, e2, v2⟩ := waiting_bytes_refines inv (by rw [pacer]; exact mtuTop)
  rw [← v1, ← v2] at few ⊢
  unfold waiting at v2
  rw [pacer] at e2 v2
  -- The bytes that are newly lost.
  have lost : (NsccSpec.sizesOf (selectiveConfig r s ackSize)
      (NsccSpec.marked (selectiveSenderState g r s) (SelectiveProof.applied g r s r' s'))).sum = w2.val - w1.val := by
    rw [v1, v2]
    by_cases last : (selectiveConfig r s ackSize).retryLimit ≤ (selectiveSenderState g r s).retryCount
    · have none := (SelectiveProof.applyTimeout_exhausts _ now.val _ last).2.1
      rw [← repairs] at none
      unfold NsccSpec.marked waiting
      rw [none, show (selectiveSenderState g r' s').pendingRepairs = [] from none]
      simp [NsccSpec.sizesOf]
    · have all := (SelectiveProof.applyTimeout_repairs _ now.val _ valid (Nat.lt_of_not_le last)).2.2.2
      rw [← repairs] at all
      have sum := sum_less (sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val)
        (SelectiveProof.sliceSet_sorted s'.pending_repairs s'.una_ord.val s'.high_ord.val)
        (SelectiveProof.sliceSet_sorted s.pending_repairs s.una_ord.val s.high_ord.val) (fun x hx => by
          obtain ⟨low, up, free⟩ := (SelectiveProof.valid_parts valid).2.2.2 x hx
          exact (all x).trans (by simp [low, up, free]))
      unfold waiting
      exact Nat.eq_sub_of_add_eq sum
  have dv := sat64 w2 w1
  generalize ds : core.num.U64.saturating_sub w2 w1 = d at dv
  rw [← dv] at few ⊢
  obtain ⟨y, e3, v3, room⟩ := on_inferred_loss_refines (c := n.config) h.room d few
  refine ⟨w1, { n with state := y }, e1, ?_, inv, h.good, by rw [pacer]; exact h.mtu, rfl, ?_, room,
    ⟨by rw [words]; exact h.rings.some, by rw [words]; exact h.rings.most, by rw [words]; exact h.rings.resent,
      by rw [words]; exact h.rings.often, h.rings.nested⟩, ?_⟩
  · rw [pacer]
    unfold nscc.NsccSender.timeout
    simp only [h.mtu, e2, bind_ok, lift, ds, e3]
  · rw [v3]
    unfold NsccSpec.controlTimeout
    rw [NsccSpec.losses_eq_sum _ _ _ (by rw [h.control]; exact h.room.roomy), h.recovery, lost, h.control, dv]
  · intro x
    have old := h.known x
    rw [h.recovery] at old
    show Option.map _ (q.record x) = if s'.una_ord.val ≤ x ∧ x < s'.high_ord.val ∧
      mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = false then _ else _
    rw [acked, una, high]
    exact old

/-! ## The start -/

theorem bit_zero {words : Slice U64} (zero : ∀ w ∈ words.val, w = 0#u64) (ord : Nat) : bitOf words ord = false := by
  have : SelectiveProof.wordVal words ((ord / 64) % words.length) = 0 := by
    unfold SelectiveProof.wordVal
    cases at_ : words.val[(ord / 64) % words.length]? with
    | none => rfl
    | some w => rw [zero w (List.mem_of_getElem? at_)]; rfl
  unfold bitOf SelectiveProof.sliceBit
  rw [this]
  simp [SelectiveProof.bitAt]

/-- **A new sender stands for `initSender`.** `NsccSender::new` takes the state from `NsccState::new` and two rings of zeros as
large as those of selective recovery. -/
theorem start_refines (start : U64) (good : Good n.config bytes) (inv : SenderInv g r s)
    (new : nscc.NsccState.new n.config start = ok n.state) (mtu : n.config.mtu_bytes = r.pacer.mtu_bytes)
    (una : s.una_ord.val = 0) (high : s.high_ord.val = 0)
    (l1 : n.resent.length = s.acked.length) (l2 : n.resent_often.length = s.acked.length)
    (z2 : ∀ w ∈ n.resent_often.val, w = 0#u64) :
    Stands g r s n bytes 0 ⟨selectiveSenderState g r s, NsccSpec.init (configOf n.config) start.val, []⟩ := by
  have full := inv.acked_ring_full
  obtain ⟨x, e, v⟩ := state_new_refines good.admitted.valid start
  obtain rfl := CardProof.same (new.symm.trans e)
  refine ⟨inv, good, mtu, rfl, v.symm, v ▸ room_init _ _ _, ⟨full.1, full.2.1, l1, l2, fun ord h => ?_⟩, fun ord => ?_⟩
  · rw [bit_zero z2] at h; simp at h
  · rw [ite_eq_right (by omega)]; rfl

/-! ## The charges of a run -/

/-- `sent` includes retransmissions. Of the outstanding bytes, `live` are still on their way
and `pending` wait for repair. A loss moves bytes from live to pending, at most once per copy.
Giving up can discard both. Ignore steps that change none of these counts. -/
inductive Charges : (sent live pending units budget : Nat) → Prop where
  | start : Charges 0 0 0 0 0
  | frame {sent live pending units budget size rest : Nat} (run : Charges sent live pending units budget)
      (fewer : rest ≤ pending) :
      Charges (sent + size) (live + size) rest units (budget + size)
  | loss {sent live pending units budget left after : Nat} (run : Charges sent live pending units budget)
      (once : left + (after - pending) ≤ live) :
      Charges sent left after units (budget + (after - pending))
  | ack {sent live pending units budget left after report : Nat} (run : Charges sent live pending units budget)
      (fewer : left ≤ live) (cancelled : after ≤ pending) :
      Charges sent left after (max units report) (budget + ackCharge false pending after report units)

/-- A live byte can still be lost and given back. A waiting byte can only be given back.
The increases of the receiver count telescope, so rounding costs at most 255 bytes in all. -/
theorem charges_bound {sent live pending units budget : Nat} (run : Charges sent live pending units budget) :
    budget ≤ 3 * sent + 256 * units ∧
    (256 * units ≤ sent → budget ≤ 4 * sent) ∧
    (units ≤ NsccSpec.rcvdUnits sent → budget ≤ 4 * sent + 255 ∧ budget ≤ 4 * (256 * NsccSpec.rcvdUnits sent)) := by
  have bound : budget + 2 * live + pending ≤ 3 * sent + 256 * units := by
    induction run with
    | start => decide
    | frame _ fewer ih => omega
    | loss _ once ih => omega
    | ack _ fewer cancelled ih =>
      simp only [ackCharge, Bool.false_eq_true, ite_false, NsccSpec.newlyRcvd]
      omega
  unfold NsccSpec.rcvdUnits
  omega

-- A one-byte packet times out, then its ACK arrives before the repair leaves. The allowance is sharp.
example : Charges 1 0 0 1 (4 * 1 + 255) := by
  have sent := Charges.frame (size := 1) (rest := 0) Charges.start (Nat.le_refl _)
  have lost := Charges.loss (left := 0) (after := 1) sent (by decide)
  exact Charges.ack (report := NsccSpec.rcvdUnits 1) (left := 0) (after := 0) lost (by decide) (by decide)

end NsccProof
