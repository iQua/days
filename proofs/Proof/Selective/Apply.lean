import Proof.Selective.AckSets
import Proof.Selective.Facts
import Proof.Selective.Repairs
import Proof.Card.Call

/-! # What a reply and a timeout do before the sender looks at its turn

An ACK, a NACK and a timeout first change the sets of packets, the retry count and the retransmission timeout. When such a call
returns, the new state is the one of `applyAck`, `applyNack` and `applyTimeout`. The call returns only without an overflow, so no
lemma assumes that. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open RoceProof (senderConfig)
open CardProof (ran)

/-- The state after such a call, with the pacer from before it. A sender that gives up has a stopped tick no longer, but that is the
work of `settle`. -/
def applied (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (r' : RoceGenerator)
    (s' : RoceSelectiveSenderState) : SelectiveSenderState :=
  { selectiveSenderState g r' s' with pacer := (selectiveSenderState g r s).pacer }

/-- A sender is at its end if every packet is acknowledged, or if its retries are used up. Its controller then stands still. -/
def ended (r : RoceGenerator) (s : RoceSelectiveSenderState) : Bool :=
  decide (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s.una_ord.val) || s.exhausted

theorem ended_off {r : RoceGenerator} {s : RoceSelectiveSenderState} : ended r s = false ↔
    s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ∧ s.exhausted = false := by
  simp [ended]

/-! ## An ACK of the specification -/

/-- The new cumulative frontier and the packets acknowledged above it. -/
def ackClosed (ack : SelectiveAck) (s : SelectiveSenderState) : Nat × List Nat :=
  let baseUna := max s.unaOrd ack.cackOrd
  let rawEvidence := insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)
  let inFlightEvidence := rawEvidence.filter (fun x => decide (baseUna ≤ x ∧ x < s.highOrd))
  closePrefix baseUna s.highOrd (unionOrd (filterGe baseUna s.acked) inFlightEvidence)

/-- What an accepted ACK does to a sender that has not given up. -/
def ackUpdate (c : Config) (nowNs : Nat) (ack : SelectiveAck) (s : SelectiveSenderState) :
    SelectiveSenderState × TimerChange :=
  let closed := ackClosed ack s
  let repairs := diffOrd (filterGe closed.1 s.pendingRepairs) closed.2
  let g := s.timerGeneration + 1
  let d := nowNs + c.sender.rtoNs
  let timer : Nat × Option ActiveTimer × TimerChange :=
    if closed.1 > s.unaOrd then
      let cancelled := s.activeTimer.map (·.deadlineNs)
      if closed.1 < s.highOrd then (g, some ⟨d, g⟩, ⟨cancelled, some d⟩)
      else (g, none, ⟨cancelled, none⟩)
    else (s.timerGeneration, s.activeTimer, ⟨none, none⟩)
  ({ s with
      unaOrd := closed.1
      acked := closed.2
      pendingRepairs := repairs
      timerGeneration := timer.1
      activeTimer := timer.2.1
      retryCount := if closed.1 > s.unaOrd then 0 else s.retryCount }, timer.2.2)

theorem applyAck_live {c : Config} {now : Nat} {ack : SelectiveAck} {s : SelectiveSenderState}
    (whole : ack.cackPsn = frontierBytes c.sender.mtuBytes c.sender.totalBytes ack.cackOrd)
    (legal : legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd s.highOrd c.reorderPackets = true)
    (live : s.exhausted = false) : applyAck c now ack s = some (ackUpdate c now ack s) := by
  unfold applyAck
  dsimp only
  rw [ite_eq_right (by simp [whole, legal]), ite_eq_right (by simp [live])]
  by_cases more : (closePrefix (max s.unaOrd ack.cackOrd) s.highOrd
      (unionOrd (filterGe (max s.unaOrd ack.cackOrd) s.acked)
        ((insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)).filter
          (fun x => decide (max s.unaOrd ack.cackOrd ≤ x ∧ x < s.highOrd))))).1 > s.unaOrd
  · by_cases rest : (closePrefix (max s.unaOrd ack.cackOrd) s.highOrd
        (unionOrd (filterGe (max s.unaOrd ack.cackOrd) s.acked)
          ((insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)).filter
            (fun x => decide (max s.unaOrd ack.cackOrd ≤ x ∧ x < s.highOrd))))).1 < s.highOrd <;>
      simp only [ackUpdate, ackClosed, more, rest, ite_true, ite_false] <;> rfl
  · simp only [ackUpdate, ackClosed, more, ite_false]

theorem applyAck_ended {c : Config} {now : Nat} {ack : SelectiveAck} {s : SelectiveSenderState}
    (whole : ack.cackPsn = frontierBytes c.sender.mtuBytes c.sender.totalBytes ack.cackOrd)
    (legal : legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd s.highOrd c.reorderPackets = true)
    (ended : s.exhausted = true) : applyAck c now ack s = some (s, ⟨none, none⟩) := by
  unfold applyAck
  dsimp only
  rw [ite_eq_right (by simp [whole, legal]), ite_eq_left ended]

/-! ## The shipped calls -/

/-- The acknowledgment that a wire header states to this sender. -/
def ackOf (r : RoceGenerator) (hdr : RoceSelectiveAckHeader) : SelectiveAck :=
  let cack := ordOfFrontier r.pacer.mtu_bytes.val r.pacer.total_bytes.val hdr.acknowledgment.val
  { cackOrd := cack
    cackPsn := hdr.acknowledgment.val
    triggerOrd := (cack + hdr.trigger_offset.val : Int).toNat
    sackBaseOrd := cack + hdr.sack_offset.val
    sackBitmap := hdr.sack_bitmap.val
    ceEcho := hdr.ce_echo }

/-- What such a call leaves alone. -/
structure Applied (r r' : RoceGenerator) (s s' : RoceSelectiveSenderState) : Prop where
  sender : ∃ a b, r' = {r with snd_una := a, rto_deadline_ns := b}
  selective : ∃ a b m n c i j k e, s' = {s with
    una_ord := a, acked := b, pending_repairs := m, pending_repair_count := n, repair_cursor := c
    timer_generation := i, active_timer_generation := j, retry_count := k, exhausted := e}
  /-- Who has given up has given up for good. -/
  sticks : s.exhausted = true → s'.exhausted = true

theorem Applied.refl (r : RoceGenerator) (s : RoceSelectiveSenderState) : Applied r r s s :=
  ⟨⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩, id⟩

theorem fits {x y : U64} {o : Option U64} (h : lift (U64.checked_add x y) = ok o) (some : o ≠ none) :
    x.val + y.val ≤ U64.max := by
  by_contra bad
  simp only [lift, ok.injEq] at h
  exact some (h.symm.trans (u64_checked_add_none bad))

/-- The checks of an acknowledgment that the call answers. -/
theorem anchored {r r1 : RoceGenerator} {s s1 : RoceSelectiveSenderState} {hdr : RoceSelectiveAckHeader}
    {u : SelectiveAckUpdate} {tp cack : U64} (window : s.reorder_packets.val ≤ maxReorderPackets)
    {K : U64 → U64 →
      Result (core.result.Result (Option SelectiveAckUpdate) Unit × RoceGenerator × RoceSelectiveSenderState)}
    (run : (if cack > tp then ok ((.Ok none : core.result.Result (Option SelectiveAckUpdate) Unit), r, s) else do
        let o ← decode_trigger_ord cack hdr.trigger_offset s.reorder_packets
        match o with
        | none => ok (.Ok none, r, s)
        | some trig => do
          let i ← lift (core.convert.num.FromU64U16.from hdr.sack_offset)
          let o1 ← lift (U64.checked_add cack i)
          match o1 with
          | none => ok (.Ok none, r, s)
          | some base => do
            let b ← legal_ack_anchor cack trig base s.high_ord s.reorder_packets
            if b then K trig base else ok (.Ok none, r, s)) = ok (.Ok (some u), r1, s1)) :
    ∃ trig base : U64, (trig.val : Int) = (cack.val : Int) + hdr.trigger_offset.val ∧
      base.val = cack.val + hdr.sack_offset.val ∧
      legalAckAnchor cack.val trig.val base.val s.high_ord.val s.reorder_packets.val = true ∧
      K trig base = ok (.Ok (some u), r1, s1) := by
  by_cases far : cack > tp
  · rw [ite_eq_left far] at run; simp at run
  rw [ite_eq_right far] at run
  obtain ⟨o, decoded, run⟩ := ran run
  obtain ⟨o', decoded', spec⟩ := decode_trigger_ord_refines cack hdr.trigger_offset s.reorder_packets window
  rw [decoded, ok.injEq] at decoded'
  subst decoded'
  cases o with
  | none => simp at run
  | some trig =>
  dsimp only at run
  obtain ⟨i, wide, run⟩ := ran run
  obtain ⟨o, sum, run⟩ := ran run
  cases o with
  | none => simp at run
  | some base =>
  dsimp only at run
  rw [legal_ack_anchor_refines] at run
  simp only [bind_ok] at run
  by_cases legal : legalAckAnchor cack.val trig.val base.val s.high_ord.val s.reorder_packets.val = true
  · rw [ite_eq_left legal] at run
    refine ⟨trig, base, spec.1, ?_, legal, run⟩
    simp only [lift, ok.injEq] at wide sum
    have value := U64.checked_add_bv_spec cack i
    rw [sum] at value
    rw [value.2.1, ← wide]
    congr 1
  · rw [ite_eq_right legal] at run; simp at run

theorem closed_base (una cack high trig base bits : Nat) (acked : List Nat) (sorted : isSortedNodup acked = true)
    (room : max una cack ≤ high) :
    max una cack ≤ (closePrefix (max una cack) high (unionOrd (filterGe (max una cack) acked)
      ((insertOrd trig (decodeSackBits base bits)).filter (fun x => decide (max una cack ≤ x ∧ x < high))))).1 := by
  refine (closePrefix_spec _ _ _ (unionOrd_sorted (filterGe_sorted _ sorted) ?_) room).1
  rw [isSortedNodup_iff_pairwise]
  exact ((isSortedNodup_iff_pairwise _).mp (insertOrd_sorted _ (decodeSackBits_sorted _ _))).filter _

private theorem ack_parts {g r s hdr} {now : U64} {u : SelectiveAckUpdate} {r1 s1} (ack : Nat) (h : SenderInv g r s)
    (cursor : CursorLeMin s) (run : apply_selective_ack r s hdr now = ok (.Ok (some u), r1, s1)) :
    let a := ackOf r hdr
    let c := selectiveConfig r s ack
    a.cackPsn = frontierBytes c.sender.mtuBytes c.sender.totalBytes a.cackOrd ∧
    legalAckAnchor a.cackOrd a.triggerOrd a.sackBaseOrd s.high_ord.val c.reorderPackets = true ∧
    (u.old_snd_una = r.snd_una ∧ u.trigger_ord.val = (ackOf r hdr).triggerOrd ∧ u.trigger_ord.val < s.high_ord.val ∧
      (u.trigger_ord.val : Int) = (ackOf r hdr).cackOrd + hdr.trigger_offset.val) ∧ SenderInv g r1 s1 ∧ CursorLeMin s1 ∧ Applied r r1 s s1 ∧
    (s.exhausted = true → r1 = r ∧ s1 = s ∧ u.una_advanced = false ∧ u.superseded_deadline_ns = none ∧
      u.armed_deadline_ns = none) ∧
    (s.exhausted = false →
      selectiveSenderState g r1 s1 = (ackUpdate c now.val a (selectiveSenderState g r s)).1 ∧
      ⟨u.superseded_deadline_ns.map UScalar.val, u.armed_deadline_ns.map UScalar.val⟩ =
        (ackUpdate c now.val a (selectiveSenderState g r s)).2 ∧
      u.una_advanced = decide (s1.una_ord.val > s.una_ord.val)) := by
  have mtu := h.facts.mtu
  unfold apply_selective_ack at run
  obtain ⟨tp, -, run⟩ := ran run
  by_cases below : hdr.acknowledgment > r.pacer.total_bytes
  · rw [ite_eq_left below] at run; simp at run
  rw [ite_eq_right below] at run
  have below : hdr.acknowledgment.val ≤ r.pacer.total_bytes.val := by
    rw [gt_iff_lt, UScalar.lt_equiv] at below; omega
  have whole : hdr.acknowledgment.val = r.pacer.total_bytes.val ∨
      hdr.acknowledgment.val % r.pacer.mtu_bytes.val = 0 := by
    by_cases last : (hdr.acknowledgment != r.pacer.total_bytes) = true
    · right
      rw [ite_eq_left last] at run
      obtain ⟨rem, hrem, vrem⟩ := success (U64.rem_spec (x := hdr.acknowledgment) (y := r.pacer.mtu_bytes) (by omega))
      rw [hrem] at run
      simp only [bind_ok] at run
      by_cases zero : (rem != 0#u64) = true
      · rw [ite_eq_left zero] at run; simp at run
      · rw [← vrem]; simpa using zero
    · left; simpa using last
  obtain ⟨_, whole⟩ := ordOfFrontier_of_aligned mtu below whole
  have resume : ∀ cack : U64, ord_of_frontier r.pacer.mtu_bytes r.pacer.total_bytes hdr.acknowledgment = ok cack →
      cack.val = ordOfFrontier r.pacer.mtu_bytes.val r.pacer.total_bytes.val hdr.acknowledgment.val := by
    intro cack run
    obtain ⟨o, ho, vo⟩ := ord_of_frontier_refines r.pacer.mtu_bytes r.pacer.total_bytes hdr.acknowledgment mtu
    rw [run, ok.injEq] at ho
    rw [ho, vo]
  by_cases last : (hdr.acknowledgment != r.pacer.total_bytes) = true
  rw [ite_eq_left last] at run
  obtain ⟨rem, -, run⟩ := ran run
  by_cases zero : (rem != 0#u64) = true
  · rw [ite_eq_left zero] at run; simp at run
  rw [ite_eq_right zero] at run
  clear zero rem last
  obtain ⟨cack, named, run⟩ := ran run
  obtain ⟨trig, base, trigAt, baseAt, legal, run⟩ := anchored h.facts.reorderMax run
  obtain ⟨res, r', s', core, post⟩ := apply_selective_ack_core h cursor hdr cack trig base now legal
  have same := core.symm.trans run
  clear core run
  rotate_left
  rw [ite_eq_right last] at run
  clear last
  obtain ⟨cack, named, run⟩ := ran run
  obtain ⟨trig, base, trigAt, baseAt, legal, run⟩ := anchored h.facts.reorderMax run
  obtain ⟨res, r', s', core, post⟩ := apply_selective_ack_core h cursor hdr cack trig base now legal
  have same := core.symm.trans run
  clear core run
  rotate_left
  all_goals
    have named := resume cack named
    simp only [ok.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    obtain ⟨upd, eq, old, inv, cur, post⟩ := post.resolve_left (by simp)
    cases eq
    have header : ackOf r hdr = ⟨cack.val, hdr.acknowledgment.val, trig.val, base.val, hdr.sack_bitmap.val, hdr.ce_echo⟩ := by
      simp only [ackOf, ← named, baseAt, ← trigAt, Int.toNat_natCast]
    simp only [header]
    have near : trig.val < s.high_ord.val := by
      simp only [legalAckAnchor, Bool.and_eq_true, decide_eq_true_eq] at legal
      exact legal.1.1.1.1.2
    refine ⟨by rw [named]; exact whole.symm, legal, ⟨old.1, by rw [old.2], by rw [old.2]; exact near, by rw [old.2]; exact trigAt⟩, inv, cur, ?_, fun ended => ?_, fun live => ?_⟩
    · cases ended : s.exhausted with
      | true =>
        rw [ended] at post
        simp only [ite_true] at post
        obtain ⟨rfl, rfl, -⟩ := post
        exact .refl _ _
      | false =>
        rw [ended] at post
        simp only [Bool.false_eq_true, ite_false] at post
        obtain ⟨-, -, -, -, -, -, -, -, -, ⟨a, b, rfl⟩, ⟨a, b, m, n, c, i, j, k, rfl⟩⟩ := post
        exact ⟨⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩, fun yes => by rw [ended] at yes; cases yes⟩
    · rw [ended] at post
      simpa only [ite_true] using post
    · rw [live] at post
      simp only [Bool.false_eq_true, ite_false] at post
      obtain ⟨una, -, high, acked, repairs, more, reset, still, late, ⟨a, b, rfl⟩, ⟨a', b', m, n, c, i, j, k, rfl⟩⟩ := post
      have armed : s.active_timer_generation.val ≠ 0 ↔ s.una_ord.val < s.high_ord.val := by
        rw [h.facts.timer]; simp [live]
      dsimp only at una high acked repairs reset still
      have rise := closed_base s.una_ord.val cack.val s.high_ord.val trig.val base.val hdr.sack_bitmap.val _
        (sliceSet_sorted s.acked s.una_ord.val s.high_ord.val) (by
          simp only [legalAckAnchor, Bool.and_eq_true, decide_eq_true_eq] at legal
          have := h.facts.order
          omega)
      simp only [selectiveSenderState, ackUpdate]
      rw [show closePrefix (max s.una_ord.val cack.val) s.high_ord.val
          (unionOrd (filterGe (max s.una_ord.val cack.val) (sliceSet s.acked s.una_ord.val s.high_ord.val))
            ((insertOrd trig.val (decodeSackBits base.val hdr.sack_bitmap.val)).filter
              (fun x => decide (max s.una_ord.val cack.val ≤ x ∧ x < s.high_ord.val)))) = ackClosed
        ⟨cack.val, hdr.acknowledgment.val, trig.val, base.val, hdr.sack_bitmap.val, hdr.ce_echo⟩
        (selectiveSenderState g r s) from rfl] at una acked repairs more reset still late rise
      simp only [selectiveSenderState] at una acked repairs more reset still late rise
      simp only [← una] at repairs more reset still late rise
      simp only [← una, ← acked] at repairs
      simp only [← una, ← acked, ← repairs]
      by_cases on : a'.val > s.una_ord.val
      · obtain ⟨retry, gen, timer⟩ := reset on
        refine ⟨?_, ?_, more⟩
        · simp only [on, ite_true, retry, gen, live]
          by_cases rest : a'.val < s.high_ord.val
          · rw [ite_eq_left rest] at timer
            simp [rest, timer.1, gen, timer.2.1, selectiveConfig, senderConfig]
          · rw [ite_eq_right rest] at timer
            simp [rest, timer.1]
        · rw [late on]
          have clock : (if s.una_ord < s.high_ord then some r.rto_deadline_ns else none).map UScalar.val =
              ((if s.active_timer_generation.val ≠ 0 then
                some (⟨r.rto_deadline_ns.val, s.active_timer_generation.val⟩ : ActiveTimer) else none).map
                (·.deadlineNs)) := by
            by_cases out : s.una_ord.val < s.high_ord.val
            · rw [ite_eq_left (by exact out), ite_eq_left (armed.mpr out)]; rfl
            · rw [ite_eq_right (by exact out), ite_eq_right (fun no => out (armed.mp no))]; rfl
          rw [clock]
          by_cases rest : a'.val < s.high_ord.val
          · rw [ite_eq_left rest] at timer
            simp [on, rest, timer.2.2, timer.2.1, selectiveConfig, senderConfig]
          · rw [ite_eq_right rest] at timer
            simp [on, rest, timer.2.2]
      · obtain ⟨retry, gen, act, dead, sup, arm⟩ := still (by omega)
        refine ⟨?_, ?_, more⟩
        · simp only [on, ite_false, retry, gen, act, dead, live]
        · simp [on, sup, arm]

/-- **`apply_selective_ack` is `applyAck`.** -/
theorem ack_applied {g r s hdr} {now : U64} {u : SelectiveAckUpdate} {r1 s1} (ack : Nat) (h : SenderInv g r s)
    (cursor : CursorLeMin s) (run : apply_selective_ack r s hdr now = ok (.Ok (some u), r1, s1)) :
    applyAck (selectiveConfig r s ack) now.val (ackOf r hdr) (selectiveSenderState g r s) =
      some (applied g r s r1 s1, ⟨u.superseded_deadline_ns.map UScalar.val, u.armed_deadline_ns.map UScalar.val⟩) ∧
    SenderInv g r1 s1 ∧ CursorLeMin s1 ∧ Applied r r1 s s1 ∧ (u.old_snd_una = r.snd_una ∧ u.trigger_ord.val = (ackOf r hdr).triggerOrd ∧ u.trigger_ord.val < s.high_ord.val ∧
      (u.trigger_ord.val : Int) = (ackOf r hdr).cackOrd + hdr.trigger_offset.val) ∧ s1.exhausted = s.exhausted ∧
      s.una_ord.val ≤ s1.una_ord.val := by
  obtain ⟨whole, legal, old, inv, cur, same, ended, live⟩ := ack_parts ack h cursor run
  cases on : s.exhausted with
  | true =>
    obtain ⟨rfl, rfl, -, sup, arm⟩ := ended on
    refine ⟨?_, inv, cur, same, old, on, le_rfl⟩
    rw [applyAck_ended whole legal on, sup, arm]
    rfl
  | false =>
    obtain ⟨state, timers, -⟩ := live on
    have off : s1.exhausted = false := by
      have : (selectiveSenderState g r1 s1).exhausted = (selectiveSenderState g r s).exhausted := by rw [state]; rfl
      exact this.trans on
    have rise : s.una_ord.val ≤ s1.una_ord.val := by
      have low : (ackOf r hdr).cackOrd ≤ s.high_ord.val := by
        simp only [legalAckAnchor, Bool.and_eq_true, decide_eq_true_eq] at legal
        exact legal.1.1.1.1.1
      have up := closed_base s.una_ord.val (ackOf r hdr).cackOrd s.high_ord.val (ackOf r hdr).triggerOrd (ackOf r hdr).sackBaseOrd
        (ackOf r hdr).sackBitmap _ (sliceSet_sorted s.acked s.una_ord.val s.high_ord.val) (Nat.max_le.mpr ⟨h.facts.order, low⟩)
      exact ((Nat.le_max_left _ _).trans up).trans (le_of_eq (congrArg (fun x : SelectiveSenderState => x.unaOrd) state).symm)
    refine ⟨?_, inv, cur, same, old, off, rise⟩
    rw [applyAck_live whole legal on, timers, applied, state]
    rfl

/-! ## A NACK and a timeout -/

/-- The negative acknowledgment that a wire header states to this sender. -/
def nackOf (r : RoceGenerator) (hdr : RoceSelectiveNackHeader) : SelectiveNack :=
  { targetOrd := hdr.acknowledgment.val / r.pacer.mtu_bytes.val
    targetPsn := hdr.acknowledgment.val
    ceEcho := hdr.ce_echo }

theorem clock_of {r : RoceGenerator} {s : RoceSelectiveSenderState} :
    (if s.active_timer_generation != 0#u64 then some r.rto_deadline_ns else none).map UScalar.val =
      ((if s.active_timer_generation.val ≠ 0 then
        some (⟨r.rto_deadline_ns.val, s.active_timer_generation.val⟩ : ActiveTimer) else none).map (·.deadlineNs)) := by
  by_cases idle : s.active_timer_generation = 0#u64
  · simp [idle]
  · have : s.active_timer_generation.val ≠ 0 := fun zero => idle ((UScalar.eq_equiv _ _).mpr zero)
    simp [idle, this]

/-- **`exhaust_selective_sender` is `exhaust`.** -/
theorem exhaust_applied {g r s} {cancel : Bool} {sup r1 s1} (h : SenderInv g r s)
    (more : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val)
    (run : exhaust_selective_sender r s cancel = ok (.Ok sup, r1, s1)) :
    (applied g r s r1 s1, ⟨sup.map UScalar.val, none⟩) = exhaust cancel (selectiveSenderState g r s) ∧
      SenderInv g r1 s1 ∧ CursorLeMin s1 ∧ Applied r r1 s s1 ∧ s1.exhausted = true := by
  have fit : s.timer_generation.val + 1 ≤ U64.max := by
    have peeled := run
    unfold exhaust_selective_sender at peeled
    obtain ⟨_, looped, -⟩ := exhaust_loop s
    rw [looped] at peeled
    simp only [bind_ok, uncurry_apply_pair] at peeled
    obtain ⟨⟨_, _⟩, -, peeled⟩ := ran peeled
    try simp only [uncurry_apply_pair] at peeled
    obtain ⟨o, sum, peeled⟩ := ran peeled
    refine fits sum fun none' => ?_
    subst none'
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at peeled
  obtain ⟨sup', r', s', run', inv, cur, -, -, -, -, none', -, -, gen, -, -, -, -, known, rfl, m, i, rfl⟩ :=
    exhaust_selective_sender_full h cancel more fit
  rw [run'] at run
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  refine ⟨?_, inv, cur, ⟨⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩, fun _ => rfl⟩, rfl⟩
  dsimp only at none' gen
  rw [known]
  cases cancel
  · simp [applied, selectiveSenderState, exhaust, none', gen]
  · have clock := clock_of (r := r) (s := s)
    simp only [Bool.true_and, clock]
    simp [applied, selectiveSenderState, exhaust, none', gen]

/-- **`apply_selective_timeout` is `applyTimeout`.** -/
theorem timeout_applied {g r s} {now : U64} {u : SelectiveTimeoutUpdate} {r1 s1} (ack : Nat) (h : SenderInv g r s)
    (live : s.exhausted = false) (out : s.una_ord.val < s.high_ord.val)
    (run : apply_selective_timeout r s now = ok (.Ok u, r1, s1)) :
    (applied g r s r1 s1, ⟨none, u.armed_deadline_ns.map UScalar.val⟩) =
        applyTimeout (selectiveConfig r s ack) now.val (selectiveSenderState g r s) ∧
      SenderInv g r1 s1 ∧ CursorLeMin s1 ∧ Applied r r1 s s1 ∧ s1.exhausted = u.exhausted_now ∧ s1.una_ord = s.una_ord := by
  have more : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    have := h.facts.high; omega
  unfold applyTimeout
  change _ = (if s.retry_count.val ≥ s.retry_limit.val then _ else _) ∧ _
  by_cases last : s.retry_count ≥ s.retry_limit
  · have last' : s.retry_count.val ≥ s.retry_limit.val := by simpa only [ge_iff_le, UScalar.le_equiv] using last
    rw [ite_eq_left last']
    unfold apply_selective_timeout at run
    rw [ite_eq_left last] at run
    obtain ⟨⟨o, r2, s2⟩, ended, run⟩ := ran run
    pass run as sup
    cases CardProof.same run
    obtain ⟨state, inv, cur, same, done⟩ := exhaust_applied h more ended
    have none' : sup.map UScalar.val = none := congrArg (fun x => x.2.cancelledDeadlineNs) state
    exact ⟨by rw [← state, none']; rfl, inv, cur, same, done, UScalar.eq_of_val_eq (congrArg (fun x => x.1.unaOrd) state)⟩
  · have last' : ¬ s.retry_count.val ≥ s.retry_limit.val := by simpa only [ge_iff_le, UScalar.le_equiv] using last
    rw [ite_eq_right last']
    obtain ⟨genFit, nowFit⟩ : s.timer_generation.val + 1 ≤ U64.max ∧ now.val + r.rto_ns.val ≤ U64.max := by
      have peeled := run
      unfold apply_selective_timeout at peeled
      rw [ite_eq_right last] at peeled
      obtain ⟨_, -, peeled⟩ := ran peeled
      obtain ⟨⟨_, _⟩, -, peeled⟩ := ran peeled
      obtain ⟨o, sum, peeled⟩ := ran peeled
      cases o with
      | none =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at peeled
      | some i =>
      refine ⟨fits sum (by simp), ?_⟩
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at peeled
      obtain ⟨o, sum, peeled⟩ := ran peeled
      refine fits sum fun none' => ?_
      subst none'
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at peeled
    obtain ⟨u', r', s', run', inv, cur, una, high, acked, spec, ⟨d, rfl⟩, m, n, c, i, j, k, e, rfl, -⟩ :=
      apply_selective_timeout_full h live out now genFit nowFit
    rw [run'] at run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    rw [ite_eq_right last'] at spec
    obtain ⟨no, live', retry, -, gen, act, dead, arm, repairs⟩ := spec
    dsimp only at live' retry gen act dead arm repairs
    refine ⟨?_, inv, cur, ⟨⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩, fun yes => by rw [live] at yes; cases yes⟩,
      live'.trans no.symm, rfl⟩
    rw [arm]
    simp [applied, selectiveSenderState, live', live, retry, gen, act, dead, repairs, selectiveConfig, senderConfig]

section
variable {c : Config} {now : Nat} {a : SelectiveNack} {x : SelectiveSenderState}

/-- Whether a NACK asks for nothing new. -/
def known (c : Config) (a : SelectiveNack) (x : SelectiveSenderState) : Bool :=
  x.exhausted || isComplete c x || a.targetOrd < x.unaOrd || mem a.targetOrd x.acked || mem a.targetOrd x.pendingRepairs

theorem applyNack_still (sent : a.targetOrd < x.highOrd) (psn : a.targetPsn = psnOfOrd c.sender.mtuBytes a.targetOrd)
    (why : known c a x = true) : applyNack c now a x = some (x, ⟨none, none⟩) := by
  unfold applyNack
  dsimp only
  rw [ite_eq_right (by simp [psn]; omega), ite_eq_left (by simpa [known] using why)]

theorem applyNack_last (sent : a.targetOrd < x.highOrd) (psn : a.targetPsn = psnOfOrd c.sender.mtuBytes a.targetOrd)
    (why : known c a x = false) (last : a.targetOrd = x.unaOrd ∧ c.retryLimit ≤ x.retryCount) :
    applyNack c now a x = some (exhaust true x) := by
  unfold applyNack
  dsimp only
  rw [ite_eq_right (by simp [psn]; omega), ite_eq_right (by simpa [known] using why), ite_eq_left (by simp [last])]

theorem applyNack_repair (sent : a.targetOrd < x.highOrd) (psn : a.targetPsn = psnOfOrd c.sender.mtuBytes a.targetOrd)
    (why : known c a x = false) (room : a.targetOrd = x.unaOrd → x.retryCount < c.retryLimit) :
    applyNack c now a x = some ({ x with
        pendingRepairs := insertOrd a.targetOrd x.pendingRepairs
        timerGeneration := x.timerGeneration + 1
        activeTimer := some ⟨now + c.sender.rtoNs, x.timerGeneration + 1⟩
        retryCount := if a.targetOrd = x.unaOrd then x.retryCount + 1 else x.retryCount },
      ⟨x.activeTimer.map (·.deadlineNs), some (now + c.sender.rtoNs)⟩) := by
  unfold applyNack
  dsimp only
  rw [ite_eq_right (by simp [psn]; omega), ite_eq_right (by simpa [known] using why),
    ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; rintro ⟨h, k⟩; have := room h; omega)]

end

/-- **`apply_selective_nack` is `applyNack`.** -/
theorem nack_applied {g r s} {hdr : RoceSelectiveNackHeader} {now : U64} {u : SelectiveNackUpdate} {r1 s1} (ack : Nat)
    (h : SenderInv g r s) (cursor : CursorLeMin s)
    (run : apply_selective_nack r s hdr.acknowledgment now = ok (.Ok (some u), r1, s1)) :
    applyNack (selectiveConfig r s ack) now.val (nackOf r hdr) (selectiveSenderState g r s) =
      some (applied g r s r1 s1, ⟨u.superseded_deadline_ns.map UScalar.val, u.armed_deadline_ns.map UScalar.val⟩) ∧
    SenderInv g r1 s1 ∧ CursorLeMin s1 ∧ Applied r r1 s s1 ∧ s1.una_ord = s.una_ord ∧
      u.exhausted_now = (!SelectiveProof.ended r s && SelectiveProof.ended r s1) := by
  have mtu : 0 < r.pacer.mtu_bytes.val := h.1
  unfold apply_selective_nack at run
  by_cases far : hdr.acknowledgment ≥ r.pacer.total_bytes
  · rw [ite_eq_left far] at run; simp at run
  rw [ite_eq_right far] at run
  obtain ⟨rem, split, run⟩ := ran run
  obtain ⟨rem', split', vrem⟩ := success (U64.rem_spec (x := hdr.acknowledgment) (y := r.pacer.mtu_bytes) (by omega))
  obtain rfl := CardProof.same (split.symm.trans split')
  by_cases cut : (rem != 0#u64) = true
  · rw [ite_eq_left cut] at run; simp at run
  rw [ite_eq_right cut] at run
  have whole : rem.val = 0 := by simpa using cut
  obtain ⟨target, named, run⟩ := ran run
  obtain ⟨target', named', vdiv⟩ := success (U64.div_spec (x := hdr.acknowledgment) (y := r.pacer.mtu_bytes) (by omega))
  obtain rfl := CardProof.same (named.symm.trans named')
  by_cases unsent : target ≥ s.high_ord
  · rw [ite_eq_left unsent] at run; simp at run
  rw [ite_eq_right unsent] at run
  have sent : target.val < s.high_ord.val := by
    simpa only [ge_iff_le, UScalar.le_equiv, not_le] using unsent
  have a : nackOf r hdr = ⟨target.val, target.val * r.pacer.mtu_bytes.val, hdr.ce_echo⟩ := by
    rw [vrem] at whole
    simp only [nackOf, vdiv, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)]
  rw [a]
  -- The calls that change nothing.
  have still : ∀ {t : U64}, known (selectiveConfig r s ack) ⟨target.val, target.val * r.pacer.mtu_bytes.val, hdr.ce_echo⟩
        (selectiveSenderState g r s) = true →
      ok (core.result.Result.Ok (E := Unit) (some (SelectiveNackUpdate.mk t false false none none)), r, s) =
        ok (.Ok (some u), r1, s1) →
      applyNack (selectiveConfig r s ack) now.val ⟨target.val, target.val * r.pacer.mtu_bytes.val, hdr.ce_echo⟩
          (selectiveSenderState g r s) =
        some (applied g r s r1 s1, ⟨u.superseded_deadline_ns.map UScalar.val, u.armed_deadline_ns.map UScalar.val⟩) ∧
      SenderInv g r1 s1 ∧ CursorLeMin s1 ∧ Applied r r1 s s1 ∧ s1.una_ord = s.una_ord ∧
        u.exhausted_now = (!SelectiveProof.ended r s && SelectiveProof.ended r s1) := by
    intro t why run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨applyNack_still sent rfl why, h, cursor, .refl _ _, rfl, by simp⟩
  by_cases ended : s.exhausted = true
  · rw [ite_eq_left ended] at run
    exact still (by simp [known, selectiveSenderState, ended]) run
  rw [ite_eq_right ended, is_complete_refines (ackSize := ack) h] at run
  simp only [bind_ok] at run
  by_cases complete : isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) = true
  · rw [ite_eq_left complete] at run
    exact still (by simp [known, complete]) run
  rw [ite_eq_right complete] at run
  by_cases old : target < s.una_ord
  · rw [ite_eq_left old] at run
    exact still (by simp [known, selectiveSenderState, UScalar.lt_equiv _ _ |>.mp old]) run
  rw [ite_eq_right old] at run
  have above : s.una_ord.val ≤ target.val := by simpa only [UScalar.lt_equiv, not_lt] using old
  rw [ring_test_in_set s.acked target h.acked_ring_full above sent] at run
  simp only [bind_ok] at run
  by_cases known' : mem target.val (sliceSet s.acked s.una_ord.val s.high_ord.val) = true
  · rw [ite_eq_left known'] at run
    exact still (by simp [known, selectiveSenderState, known']) run
  rw [ite_eq_right known', ring_test_in_set s.pending_repairs target h.facts.repairRing above sent] at run
  simp only [bind_ok] at run
  by_cases queued : mem target.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true
  · rw [ite_eq_left queued] at run
    exact still (by simp [known, selectiveSenderState, queued]) run
  rw [ite_eq_right queued] at run
  clear still
  have fresh : known (selectiveConfig r s ack) ⟨target.val, target.val * r.pacer.mtu_bytes.val, hdr.ce_echo⟩
      (selectiveSenderState g r s) = false := by
    simp only [known, Bool.eq_false_iff.mpr complete, Bool.or_false]
    simp [selectiveSenderState, Bool.eq_false_iff.mpr ended, Bool.eq_false_iff.mpr known', Bool.eq_false_iff.mpr queued, above]
  have more : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    have := h.facts.high; omega
  by_cases first : target = s.una_ord
  rotate_left
  rw [ite_eq_right first] at run
  have room : target = s.una_ord → s.retry_count.val < s.retry_limit.val := fun yes => absurd yes first
  clear first
  rotate_left
  rw [ite_eq_left first] at run
  by_cases last : s.retry_count ≥ s.retry_limit
  · rw [ite_eq_left last] at run
    have last' : s.retry_count.val ≥ s.retry_limit.val := by simpa only [ge_iff_le, UScalar.le_equiv] using last
    obtain ⟨⟨o, r2, s2⟩, done, run⟩ := ran run
    pass run as sup
    cases CardProof.same run
    obtain ⟨state, inv, cur, same, dead⟩ := exhaust_applied h more done
    refine ⟨?_, inv, cur, same, UScalar.eq_of_val_eq (congrArg (fun x => x.1.unaOrd) state),
      by simp [SelectiveProof.ended, dead, more, Bool.eq_false_iff.mpr ended]⟩
    rw [applyNack_last sent rfl fresh ⟨congrArg UScalar.val first, last'⟩, ← state]
    rfl
  rw [ite_eq_right last] at run
  have last' : ¬ s.retry_count.val ≥ s.retry_limit.val := by simpa only [ge_iff_le, UScalar.le_equiv] using last
  have room : target = s.una_ord → s.retry_count.val < s.retry_limit.val := fun _ => by omega
  clear last last' first
  all_goals
    obtain ⟨genFit, nowFit⟩ : s.timer_generation.val + 1 ≤ U64.max ∧ now.val + r.rto_ns.val ≤ U64.max := by
      have peeled := run
      obtain ⟨_, -, peeled⟩ := ran peeled
      obtain ⟨⟨_, _⟩, -, peeled⟩ := ran peeled
      try simp only [uncurry_apply_pair] at peeled
      obtain ⟨_, -, peeled⟩ := ran peeled
      obtain ⟨⟨_, _⟩, -, peeled⟩ := ran peeled
      try simp only [uncurry_apply_pair] at peeled
      obtain ⟨_, -, peeled⟩ := ran peeled
      obtain ⟨o, sum, peeled⟩ := ran peeled
      cases o with
      | none =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at peeled
      | some i =>
      refine ⟨fits sum (by simp), ?_⟩
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at peeled
      obtain ⟨o, sum, peeled⟩ := ran peeled
      refine fits sum fun none' => ?_
      subst none'
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at peeled
    obtain ⟨u', r', s', run', inv, cur, una, high, acked, repairs, ⟨-, sched, live⟩, sup, d, m, n, e, i, k, arm, dead,
        rfl, rfl, gen, retry⟩ :=
      apply_selective_nack_schedule h cursor target now (Bool.eq_false_iff.mpr ended) above sent
        (Bool.eq_false_iff.mpr known') (Bool.eq_false_iff.mpr queued) room genFit nowFit
    have same := run'.symm.trans run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    have ends : s.exhausted = false := Bool.eq_false_iff.mpr ended
    refine ⟨?_, inv, cur, ⟨⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩, fun yes => absurd yes ended⟩, una, by
      simp [SelectiveProof.ended, live, dead, una, more, ends]⟩
    rw [applyNack_repair sent rfl fresh fun yes => room (UScalar.eq_of_val_eq yes)]
    have clock : u'.superseded_deadline_ns.map UScalar.val = (selectiveSenderState g r s).activeTimer.map (·.deadlineNs) := by
      rw [sup]; exact clock_of
    have at' : (target.val = s.una_ord.val) = (target = s.una_ord) := by rw [UScalar.eq_equiv]
    dsimp only at repairs
    rw [clock, arm]
    simp [applied, selectiveSenderState, ends, retry, gen, dead, repairs, selectiveConfig, senderConfig, at']

end SelectiveProof
