import Proof.Selective.Restart

/-! # The set part of a reaction

An ACK, a NACK or a timeout first changes the ordinal sets, the retry count and the retransmission
timer (`apply_selective_ack`, `apply_selective_nack`, `apply_selective_timeout`). When such a call
returns, the new state is the state that the specification states before it chooses the pacer. The
call returns only without an overflow, so no lemma assumes that. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status restartTime)

/-! ## The parts of the specification -/

/-- The new cumulative frontier and the packets acknowledged above it. -/
def ackClosed (ack : SelectiveAck) (s : SelectiveSenderState) : Nat × List Nat :=
  let baseUna := max s.unaOrd ack.cackOrd
  let rawEvidence := insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)
  let inFlightEvidence := rawEvidence.filter (fun x => decide (baseUna ≤ x ∧ x < s.highOrd))
  closePrefix baseUna s.highOrd (unionOrd (filterGe baseUna s.acked) inFlightEvidence)

/-- The state and the timer that `onAck` states before it chooses the pacer. -/
def ackUpdate (c : Config) (nowNs : Nat) (ack : SelectiveAck) (s : SelectiveSenderState) :
    SelectiveSenderState × TimerChange :=
  let closed := ackClosed ack s
  let repairs := diffOrd (filterGe closed.1 s.pendingRepairs) closed.2
  let g := s.timerGeneration + 1
  let d := nowNs + c.sender.rtoNs
  let timer : Nat × Option ActiveTimer × TimerChange :=
    if closed.1 > s.unaOrd then
      let cancelled := s.activeTimer.map (·.deadlineNs)
      if closed.1 < s.highOrd then (g, some (ActiveTimer.mk d g), TimerChange.mk cancelled (some d))
      else (g, none, TimerChange.mk cancelled none)
    else (s.timerGeneration, s.activeTimer, TimerChange.mk none none)
  ({ s with
      unaOrd := closed.1
      acked := closed.2
      pendingRepairs := repairs
      timerGeneration := timer.1
      activeTimer := timer.2.1
      retryCount := if closed.1 > s.unaOrd then 0 else s.retryCount }, timer.2.2)

/-- An ACK that does not move the frontier gives a sender nothing new to send. -/
theorem ack_work {c : Config} {now : Nat} {ack : SelectiveAck} {s : SelectiveSenderState}
    (still : (ackUpdate c now ack s).1.unaOrd = s.unaOrd) (work : hasSendWork c (ackUpdate c now ack s).1 = true) :
    hasSendWork c s = true := by
  simp only [hasSendWork, isComplete, still, Bool.and_eq_true, Bool.or_eq_true] at work ⊢
  refine ⟨work.1, work.2.imp_left fun some' => ?_⟩
  cases none' : s.pendingRepairs with
  | cons => rfl
  | nil =>
    have : (ackUpdate c now ack s).1.pendingRepairs = [] := by
      change diffOrd (filterGe _ s.pendingRepairs) _ = []
      rw [none']; simp [filterGe, diffOrd]
    rw [this] at some'; simp at some'

/-- An echo that makes a rate change due at or before the tick that the window parked. -/
def echoRearm (c : Config) (nowNs dueNs : Nat) (fed within : Bool) (floor : Option Nat)
    (s : SelectiveSenderState) : SelectiveSenderState × Option Nat :=
  match floor with
  | some floor =>
      if fed && c.sender.variableWindow && nowNs ≤ floor && dueNs ≤ floor then
        if within then ({ s with pacer := .armed, nextTickNs := some floor }, some floor)
        else ({ s with pacer := .stopped, nextTickNs := some floor, status := .stopped }, some floor)
      else (s, none)
  | none => (s, none)

/-- `onAck` in two parts. -/
theorem onAck_parts (c : Config) (b now due : Nat) (ack : SelectiveAck) (within : Bool) (floor : Option Nat)
    (s : SelectiveSenderState)
    (whole : ack.cackPsn = frontierBytes c.sender.mtuBytes c.sender.totalBytes ack.cackOrd)
    (legal : legalAckAnchor ack.cackOrd ack.triggerOrd ack.sackBaseOrd s.highOrd c.reorderPackets = true)
    (live : s.exhausted = false) :
    onAck c b now due ack within floor s =
      let x := ackUpdate c now ack s
      let y := if x.1.unaOrd > s.unaOrd then restartFeedback c b now due within floor x.1
        else echoRearm c now due (ack.ceEcho && c.sender.congestionControl = .dcqcn && !isComplete c x.1)
          within floor x.1
      some ⟨settleSelective c b y.1 y.1.status, none, x.2, y.2⟩ := by
  unfold onAck
  dsimp only
  rw [ite_eq_right (by simp [whole, legal]), ite_eq_right (by simp [live])]
  by_cases more : (closePrefix (max s.unaOrd ack.cackOrd) s.highOrd
      (unionOrd (filterGe (max s.unaOrd ack.cackOrd) s.acked)
        ((insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)).filter
          (fun x => decide (max s.unaOrd ack.cackOrd ≤ x ∧ x < s.highOrd))))).1 > s.unaOrd
  · by_cases rest : (closePrefix (max s.unaOrd ack.cackOrd) s.highOrd
        (unionOrd (filterGe (max s.unaOrd ack.cackOrd) s.acked)
          ((insertOrd ack.triggerOrd (decodeSackBits ack.sackBaseOrd ack.sackBitmap)).filter
            (fun x => decide (max s.unaOrd ack.cackOrd ≤ x ∧ x < s.highOrd))))).1 < s.highOrd
    · simp only [ackUpdate, ackClosed, more, rest, ite_true, restartFeedback]
      rfl
    · simp only [ackUpdate, ackClosed, more, rest, ite_true, ite_false, restartFeedback]
      rfl
  · simp only [ackUpdate, ackClosed, more, ite_false, echoRearm]
    rfl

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

/-- The fields that a reaction leaves alone before it chooses the pacer. -/
structure Applied (r r' : RoceGenerator) (s s' : RoceSelectiveSenderState) : Prop where
  sender : ∃ a b w, r' = {r with snd_una := a, rto_deadline_ns := b, window_parked := w} ∧
    (w = true → r.window_parked = true)
  selective : ∃ a b m n c i j k e, s' = {s with
    una_ord := a, acked := b, pending_repairs := m, pending_repair_count := n, repair_cursor := c
    timer_generation := i, active_timer_generation := j, retry_count := k, exhausted := e}

theorem Applied.refl (r : RoceGenerator) (s : RoceSelectiveSenderState) : Applied r r s s :=
  ⟨⟨_, _, _, rfl, id⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩⟩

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
  obtain ⟨o, decoded, run⟩ := bind_eq_ok run
  obtain ⟨o', decoded', spec⟩ := decode_trigger_ord_refines cack hdr.trigger_offset s.reorder_packets window
  rw [decoded, ok.injEq] at decoded'
  subst decoded'
  cases o with
  | none => simp at run
  | some trig =>
  dsimp only at run
  obtain ⟨i, wide, run⟩ := bind_eq_ok run
  obtain ⟨o, sum, run⟩ := bind_eq_ok run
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

theorem ack_applied {g r s hdr} {now : U64} {u : SelectiveAckUpdate} {r1 s1} (ack : Nat) (v : Valid g r s)
    (run : apply_selective_ack r s hdr now = ok (.Ok (some u), r1, s1)) :
    let a := ackOf r hdr
    let c := selectiveConfig r s ack
    a.cackPsn = frontierBytes c.sender.mtuBytes c.sender.totalBytes a.cackOrd ∧
    legalAckAnchor a.cackOrd a.triggerOrd a.sackBaseOrd s.high_ord.val c.reorderPackets = true ∧
    u.old_snd_una = r.snd_una ∧ r1.window_parked = r.window_parked ∧
    SenderInv g r1 s1 ∧ CursorLeMin s1 ∧ Applied r r1 s s1 ∧
    (s.exhausted = true → r1 = r ∧ s1 = s ∧ u.una_advanced = false ∧ u.superseded_deadline_ns = none ∧
      u.armed_deadline_ns = none) ∧
    (s.exhausted = false →
      selectiveSenderState g r1 s1 = (ackUpdate c now.val a (selectiveSenderState g r s)).1 ∧
      ⟨u.superseded_deadline_ns.map UScalar.val, u.armed_deadline_ns.map UScalar.val⟩ =
        (ackUpdate c now.val a (selectiveSenderState g r s)).2 ∧
      u.una_advanced = decide (s1.una_ord.val > s.una_ord.val)) := by
  have h := v.inv
  have mtu := h.facts.mtu
  unfold apply_selective_ack at run
  obtain ⟨tp, -, run⟩ := bind_eq_ok run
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
  obtain ⟨rem, -, run⟩ := bind_eq_ok run
  by_cases zero : (rem != 0#u64) = true
  · rw [ite_eq_left zero] at run; simp at run
  rw [ite_eq_right zero] at run
  clear zero rem last
  obtain ⟨cack, named, run⟩ := bind_eq_ok run
  obtain ⟨trig, base, trigAt, baseAt, legal, run⟩ := anchored h.facts.reorderMax run
  obtain ⟨res, r', s', core, post⟩ := apply_selective_ack_core h v.cursor hdr cack trig base now legal
  have same := core.symm.trans run
  clear core run
  rotate_left
  rw [ite_eq_right last] at run
  clear last
  obtain ⟨cack, named, run⟩ := bind_eq_ok run
  obtain ⟨trig, base, trigAt, baseAt, legal, run⟩ := anchored h.facts.reorderMax run
  obtain ⟨res, r', s', core, post⟩ := apply_selective_ack_core h v.cursor hdr cack trig base now legal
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
    refine ⟨by rw [named]; exact whole.symm, legal, old, ?_, inv, cur, ?_, fun ended => ?_, fun live => ?_⟩
    · cases ended : s.exhausted with
      | true =>
        rw [ended] at post
        exact congrArg _ post.1
      | false =>
        rw [ended] at post
        obtain ⟨a, b, eq⟩ := post.2.2.2.2.2.2.2.2.2.1
        rw [eq]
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
        exact ⟨⟨_, _, _, rfl, id⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩⟩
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
                some (ActiveTimer.mk r.rto_deadline_ns.val s.active_timer_generation.val) else none).map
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

/-- The negative acknowledgment that a wire header states to this sender. -/
def nackOf (r : RoceGenerator) (hdr : RoceAckHeader) : SelectiveNack :=
  { targetOrd := hdr.acknowledgment.val / r.pacer.mtu_bytes.val
    targetPsn := hdr.acknowledgment.val
    ceEcho := hdr.ce_echo }

/-- The state and the timer that `onNack` states for a new repair before it chooses the pacer. -/
def nackUpdate (c : Config) (nowNs target : Nat) (s : SelectiveSenderState) : SelectiveSenderState × TimerChange :=
  let g := s.timerGeneration + 1
  let d := nowNs + c.sender.rtoNs
  ({ s with
      pendingRepairs := insertOrd target s.pendingRepairs
      timerGeneration := g
      activeTimer := some (ActiveTimer.mk d g)
      retryCount := if target = s.unaOrd then s.retryCount + 1 else s.retryCount },
    ⟨s.activeTimer.map (·.deadlineNs), some d⟩)

/-- The state and the timer of `exhaustSender` before it settles the status. -/
def endUpdate (cancelActive : Bool) (s : SelectiveSenderState) : SelectiveSenderState × TimerChange :=
  ({ s with pendingRepairs := [], timerGeneration := s.timerGeneration + 1, activeTimer := none, exhausted := true },
    ⟨if cancelActive then s.activeTimer.map (·.deadlineNs) else none, none⟩)

/-- The state and the timer that `onTimeout` states for a live timeout before it restarts the pacer. -/
def timeoutUpdate (c : Config) (nowNs : Nat) (s : SelectiveSenderState) : SelectiveSenderState × TimerChange :=
  let g := s.timerGeneration + 1
  let d := nowNs + c.sender.rtoNs
  ({ s with
      pendingRepairs := diffOrd (rangeOrd s.unaOrd s.highOrd) s.acked
      timerGeneration := g
      activeTimer := some (ActiveTimer.mk d g)
      retryCount := s.retryCount + 1 }, ⟨none, some d⟩)

theorem clock_of {r : RoceGenerator} {s : RoceSelectiveSenderState} :
    (if s.active_timer_generation != 0#u64 then some r.rto_deadline_ns else none).map UScalar.val =
      ((if s.active_timer_generation.val ≠ 0 then
        some (ActiveTimer.mk r.rto_deadline_ns.val s.active_timer_generation.val) else none).map (·.deadlineNs)) := by
  by_cases idle : s.active_timer_generation = 0#u64
  · simp [idle]
  · have : s.active_timer_generation.val ≠ 0 := fun zero => idle ((UScalar.eq_equiv _ _).mpr zero)
    simp [idle, this]

theorem exhaust_applied {g r s} {cancel : Bool} {sup r1 s1} (h : SenderInv g r s)
    (more : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val)
    (run : exhaust_selective_sender r s cancel = ok (.Ok sup, r1, s1)) :
    SenderInv g r1 s1 ∧ CursorLeMin s1 ∧ Applied r r1 s s1 ∧ s1.exhausted = true ∧ s1.una_ord = s.una_ord ∧
      selectiveSenderState g r1 s1 =
        {(endUpdate cancel (selectiveSenderState g r s)).1 with
          pacer := selectivePacer r.pacer_armed true g.next_emission.status
          nextTickNs := if r.pacer_armed then some g.next_emission.departure_time_ns.val else none} ∧
      sup.map UScalar.val = (endUpdate cancel (selectiveSenderState g r s)).2.cancelledDeadlineNs := by
  have fit : s.timer_generation.val + 1 ≤ U64.max := by
    have peeled := run
    unfold exhaust_selective_sender at peeled
    obtain ⟨_, looped, -⟩ := exhaust_loop s
    rw [looped] at peeled
    simp only [bind_ok, uncurry_apply_pair] at peeled
    obtain ⟨⟨_, _⟩, -, peeled⟩ := bind_eq_ok peeled
    try simp only [uncurry_apply_pair] at peeled
    obtain ⟨o, sum, peeled⟩ := bind_eq_ok peeled
    refine fits sum fun none' => ?_
    subst none'
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at peeled
  obtain ⟨sup', r', s', run', inv, cur, -, -, -, -, none', -, -, gen, -, -, -, -, -, known, rfl, m, i, rfl⟩ :=
    exhaust_selective_sender_full h cancel more fit
  rw [run'] at run
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  refine ⟨inv, cur, ⟨⟨_, _, _, rfl, fun no => by cases no⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩⟩, rfl, rfl, ?_, ?_⟩
  · dsimp only at none' gen
    simp only [selectiveSenderState, endUpdate, none', gen]
    cases r.pacer_armed <;> simp [selectivePacer]
  · rw [known]
    cases cancel
    · simp [endUpdate]
    · simpa [endUpdate, selectiveSenderState] using clock_of (r := r) (s := s)

theorem timeout_applied {g r s} {now : U64} {u : SelectiveTimeoutUpdate} {r1 s1} (ack : Nat) (v : Valid g r s)
    (live : s.exhausted = false) (out : s.una_ord.val < s.high_ord.val)
    (run : apply_selective_timeout r s now = ok (.Ok u, r1, s1)) :
    let c := selectiveConfig r s ack
    SenderInv g r1 s1 ∧ CursorLeMin s1 ∧ Applied r r1 s s1 ∧
      u.exhausted_now = decide (s.retry_count.val ≥ s.retry_limit.val) ∧ s1.exhausted = u.exhausted_now ∧
      (u.exhausted_now = true → u.armed_deadline_ns = none ∧ s1.una_ord = s.una_ord ∧
        selectiveSenderState g r1 s1 =
          {(endUpdate false (selectiveSenderState g r s)).1 with
            pacer := selectivePacer r.pacer_armed true g.next_emission.status
            nextTickNs := if r.pacer_armed then some g.next_emission.departure_time_ns.val else none}) ∧
      (u.exhausted_now = false → r1.window_parked = r.window_parked ∧
        selectiveSenderState g r1 s1 = (timeoutUpdate c now.val (selectiveSenderState g r s)).1 ∧
        ⟨none, u.armed_deadline_ns.map UScalar.val⟩ = (timeoutUpdate c now.val (selectiveSenderState g r s)).2) := by
  have h := v.inv
  have more : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    have := h.facts.high; omega
  by_cases last : s.retry_count ≥ s.retry_limit
  · have last' : s.retry_count.val ≥ s.retry_limit.val := by simpa only [ge_iff_le, UScalar.le_equiv] using last
    unfold apply_selective_timeout at run
    rw [ite_eq_left last] at run
    obtain ⟨⟨o, r2, s2⟩, ended, run⟩ := bind_eq_ok run
    cases o with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok sup =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq, Prod.mk.injEq,
      core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    obtain ⟨inv, cur, same, done, una, state, -⟩ := exhaust_applied h more ended
    exact ⟨inv, cur, same, by simp [last'], done, fun _ => ⟨rfl, una, state⟩, fun no => by cases no⟩
  · have last' : ¬ s.retry_count.val ≥ s.retry_limit.val := by simpa only [ge_iff_le, UScalar.le_equiv] using last
    obtain ⟨genFit, nowFit⟩ : s.timer_generation.val + 1 ≤ U64.max ∧ now.val + r.rto_ns.val ≤ U64.max := by
      have peeled := run
      unfold apply_selective_timeout at peeled
      rw [ite_eq_right last] at peeled
      obtain ⟨_, -, peeled⟩ := bind_eq_ok peeled
      obtain ⟨⟨_, _⟩, -, peeled⟩ := bind_eq_ok peeled
      obtain ⟨o, sum, peeled⟩ := bind_eq_ok peeled
      cases o with
      | none =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at peeled
      | some i =>
      refine ⟨fits sum (by simp), ?_⟩
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at peeled
      obtain ⟨o, sum, peeled⟩ := bind_eq_ok peeled
      refine fits sum fun none' => ?_
      subst none'
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at peeled
    obtain ⟨u', r', s', run', inv, cur, una, high, acked, spec, ⟨d, w, rfl, keeps⟩, m, n, c, i, j, k, e, rfl, -⟩ :=
      apply_selective_timeout_full h live out now genFit nowFit
    rw [run'] at run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    rw [ite_eq_right last'] at spec
    obtain ⟨no, live', retry, -, gen, act, dead, arm, repairs⟩ := spec
    refine ⟨inv, cur, ⟨⟨_, _, _, rfl, fun on => by rw [← keeps no]; exact on⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩⟩,
      by rw [no]; simpa using last', by rw [no]; exact live', (fun yes => absurd (no.symm.trans yes) (by simp)),
      fun _ => ⟨keeps no, ?_, ?_⟩⟩
    · dsimp only at live' retry gen act dead repairs
      simp [selectiveSenderState, timeoutUpdate, live', live, retry, gen, act, dead, repairs, selectiveConfig, senderConfig]
    · dsimp only at arm dead
      simp [timeoutUpdate, arm, dead, selectiveConfig, senderConfig]

/-- What the call does with a negative acknowledgment of an in-flight packet. -/
structure Nacked (g : FlowGeneratorState) (r r1 : RoceGenerator) (s s1 : RoceSelectiveSenderState) (c : Config)
    (now target : Nat) (x : SelectiveSenderState) (u : SelectiveNackUpdate) (idle stale last : Bool) : Prop where
  inv : SenderInv g r1 s1
  cursor : CursorLeMin s1
  applied : Applied r r1 s s1
  una : s1.una_ord = s.una_ord
  scheduled : u.scheduled_repair = (!idle && !stale && !last)
  ended : u.exhausted_now = (!idle && !stale && last)
  same : (idle || stale) = true →
    r1 = r ∧ s1 = s ∧ u.superseded_deadline_ns = none ∧ u.armed_deadline_ns = none
  final : u.exhausted_now = true → u.armed_deadline_ns = none ∧ s1.exhausted = true ∧
    selectiveSenderState g r1 s1 =
      {(endUpdate true x).1 with
        pacer := selectivePacer r.pacer_armed true g.next_emission.status
        nextTickNs := if r.pacer_armed then some g.next_emission.departure_time_ns.val else none} ∧
    u.superseded_deadline_ns.map UScalar.val = (endUpdate true x).2.cancelledDeadlineNs
  repair : u.scheduled_repair = true → r1.window_parked = r.window_parked ∧ s1.exhausted = false ∧
    selectiveSenderState g r1 s1 = (nackUpdate c now target x).1 ∧
    ⟨u.superseded_deadline_ns.map UScalar.val, u.armed_deadline_ns.map UScalar.val⟩ = (nackUpdate c now target x).2

theorem nack_applied {g r s} {hdr : RoceAckHeader} {now : U64} {u : SelectiveNackUpdate} {r1 s1} (ack : Nat)
    (v : Valid g r s) (run : apply_selective_nack r s hdr.acknowledgment now = ok (.Ok (some u), r1, s1)) :
    let c := selectiveConfig r s ack
    let a := nackOf r hdr
    let x := selectiveSenderState g r s
    (a.targetOrd < s.high_ord.val ∧ a.targetPsn = psnOfOrd c.sender.mtuBytes a.targetOrd) ∧
      Nacked g r r1 s s1 c now.val a.targetOrd x u (s.exhausted || isComplete c x)
        (decide (a.targetOrd < s.una_ord.val) || mem a.targetOrd x.acked || mem a.targetOrd x.pendingRepairs)
        (decide (a.targetOrd = s.una_ord.val) && decide (s.retry_count.val ≥ s.retry_limit.val)) := by
  intro c a x
  have h := v.inv
  have mtu : 0 < r.pacer.mtu_bytes.val := h.1
  unfold apply_selective_nack at run
  by_cases far : hdr.acknowledgment ≥ r.pacer.total_bytes
  · rw [ite_eq_left far] at run; simp at run
  rw [ite_eq_right far] at run
  obtain ⟨rem, split, run⟩ := bind_eq_ok run
  obtain ⟨rem', split', vrem⟩ := success (U64.rem_spec (x := hdr.acknowledgment) (y := r.pacer.mtu_bytes) (by omega))
  rw [split, ok.injEq] at split'
  subst split'
  by_cases cut : (rem != 0#u64) = true
  · rw [ite_eq_left cut] at run; simp at run
  rw [ite_eq_right cut] at run
  have whole : rem.val = 0 := by
    simpa using cut
  obtain ⟨target, named, run⟩ := bind_eq_ok run
  obtain ⟨target', named', vdiv⟩ := success (U64.div_spec (x := hdr.acknowledgment) (y := r.pacer.mtu_bytes) (by omega))
  rw [named, ok.injEq] at named'
  subst named'
  by_cases unsent : target ≥ s.high_ord
  · rw [ite_eq_left unsent] at run; simp at run
  rw [ite_eq_right unsent] at run
  have sent : target.val < s.high_ord.val := by
    simpa only [ge_iff_le, UScalar.le_equiv, not_le] using unsent
  have ord : a.targetOrd = target.val := vdiv.symm
  have psn : a.targetPsn = psnOfOrd c.sender.mtuBytes a.targetOrd := by
    rw [ord, vdiv]
    change hdr.acknowledgment.val = hdr.acknowledgment.val / r.pacer.mtu_bytes.val * r.pacer.mtu_bytes.val
    rw [vrem] at whole
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)).symm
  refine ⟨⟨by rw [ord]; exact sent, psn⟩, ?_⟩
  rw [ord]
  -- The calls that change nothing.
  have still : ∀ {t : U64}, (s.exhausted || isComplete c x) = true ∨
        (decide (target.val < s.una_ord.val) || mem target.val x.acked || mem target.val x.pendingRepairs) = true →
      ok (core.result.Result.Ok (E := Unit) (some (SelectiveNackUpdate.mk t false false none none)), r, s) =
        ok (.Ok (some u), r1, s1) →
      Nacked g r r1 s s1 c now.val target.val x u (s.exhausted || isComplete c x)
        (decide (target.val < s.una_ord.val) || mem target.val x.acked || mem target.val x.pendingRepairs)
        (decide (target.val = s.una_ord.val) && decide (s.retry_count.val ≥ s.retry_limit.val)) := by
    intro t why run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    refine ⟨h, v.cursor, .refl _ _, rfl, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun no => by simp at no, fun no => by simp at no⟩
    · rcases why with why | why <;> rw [why] <;> simp
    · rcases why with why | why <;> rw [why] <;> simp
  by_cases ended : s.exhausted = true
  · rw [ite_eq_left ended] at run
    exact still (.inl (by rw [ended]; rfl)) run
  rw [ite_eq_right ended, is_complete_refines (ackSize := ack) h] at run
  simp only [bind_ok] at run
  by_cases complete : isComplete c x = true
  · rw [ite_eq_left complete] at run
    exact still (.inl (by rw [complete, Bool.or_true])) run
  rw [ite_eq_right complete] at run
  by_cases old : target < s.una_ord
  · rw [ite_eq_left old] at run
    exact still (.inr (by rw [decide_eq_true (UScalar.lt_equiv _ _ |>.mp old)]; rfl)) run
  rw [ite_eq_right old] at run
  have above : s.una_ord.val ≤ target.val := by simpa only [UScalar.lt_equiv, not_lt] using old
  rw [ring_test_in_set s.acked target h.acked_ring_full above sent] at run
  simp only [bind_ok] at run
  by_cases known : mem target.val (sliceSet s.acked s.una_ord.val s.high_ord.val) = true
  · rw [ite_eq_left known] at run
    exact still (.inr (by change (_ || mem target.val (sliceSet s.acked s.una_ord.val s.high_ord.val) || _) = true
                          rw [known]; simp)) run
  rw [ite_eq_right known,
    ring_test_in_set s.pending_repairs target h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 above sent] at run
  simp only [bind_ok] at run
  by_cases queued : mem target.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = true
  · rw [ite_eq_left queued] at run
    exact still (.inr (by change (_ || mem target.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) = true
                          rw [queued]; simp)) run
  rw [ite_eq_right queued] at run
  clear still
  have idle : (s.exhausted || isComplete c x) = false := by
    rw [Bool.eq_false_iff.mpr ended, Bool.eq_false_iff.mpr complete]; rfl
  have stale : (decide (target.val < s.una_ord.val) || mem target.val x.acked || mem target.val x.pendingRepairs) = false := by
    rw [decide_eq_false (by omega)]
    change (false || mem target.val (sliceSet s.acked s.una_ord.val s.high_ord.val) ||
      mem target.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) = false
    rw [Bool.eq_false_iff.mpr known, Bool.eq_false_iff.mpr queued]; rfl
  rw [idle, stale]
  have more : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    have := h.facts.high; omega
  by_cases first : target = s.una_ord
  rotate_left
  rw [ite_eq_right first] at run
  have room : target = s.una_ord → s.retry_count.val < s.retry_limit.val := fun yes => absurd yes first
  have open' : (decide (target.val = s.una_ord.val) && decide (s.retry_count.val ≥ s.retry_limit.val)) = false := by
    rw [decide_eq_false (fun yes => first ((UScalar.eq_equiv _ _).mpr yes)), Bool.false_and]
  clear first
  rotate_left
  rw [ite_eq_left first] at run
  by_cases last : s.retry_count ≥ s.retry_limit
  · rw [ite_eq_left last] at run
    have last' : s.retry_count.val ≥ s.retry_limit.val := by simpa only [ge_iff_le, UScalar.le_equiv] using last
    obtain ⟨⟨o, r2, s2⟩, done, run⟩ := bind_eq_ok run
    cases o with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok sup =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq, Prod.mk.injEq,
      core.result.Result.Ok.injEq, Option.some.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    obtain ⟨inv, cur, same, dead, una, state, sup'⟩ := exhaust_applied h more done
    exact ⟨inv, cur, same, una, by simp [first, last'], by simp [first, last'], fun no => by simp at no,
      fun _ => ⟨rfl, dead, state, sup'⟩, fun no => by simp at no⟩
  rw [ite_eq_right last] at run
  have last' : ¬ s.retry_count.val ≥ s.retry_limit.val := by simpa only [ge_iff_le, UScalar.le_equiv] using last
  have room : target = s.una_ord → s.retry_count.val < s.retry_limit.val := fun _ => by omega
  have open' : (decide (target.val = s.una_ord.val) && decide (s.retry_count.val ≥ s.retry_limit.val)) = false := by
    rw [decide_eq_false last', Bool.and_false]
  clear last last' first
  all_goals
    obtain ⟨genFit, nowFit⟩ : s.timer_generation.val + 1 ≤ U64.max ∧ now.val + r.rto_ns.val ≤ U64.max := by
      have peeled := run
      obtain ⟨_, -, peeled⟩ := bind_eq_ok peeled
      obtain ⟨⟨_, _⟩, -, peeled⟩ := bind_eq_ok peeled
      try simp only [uncurry_apply_pair] at peeled
      obtain ⟨_, -, peeled⟩ := bind_eq_ok peeled
      obtain ⟨⟨_, _⟩, -, peeled⟩ := bind_eq_ok peeled
      try simp only [uncurry_apply_pair] at peeled
      obtain ⟨_, -, peeled⟩ := bind_eq_ok peeled
      obtain ⟨o, sum, peeled⟩ := bind_eq_ok peeled
      cases o with
      | none =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at peeled
      | some i =>
      refine ⟨fits sum (by simp), ?_⟩
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at peeled
      obtain ⟨o, sum, peeled⟩ := bind_eq_ok peeled
      refine fits sum fun none' => ?_
      subst none'
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at peeled
    obtain ⟨u', r', s', run', inv, cur, una, high, acked, repairs, ⟨-, sched, live⟩, sup, d, m, n, e, i, k, arm, dead,
        rfl, rfl, gen, retry⟩ :=
      apply_selective_nack_schedule h v.cursor target now (Bool.eq_false_iff.mpr ended) above sent
        (Bool.eq_false_iff.mpr known) (Bool.eq_false_iff.mpr queued) room genFit nowFit
    have same := run'.symm.trans run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    have clock : u'.superseded_deadline_ns.map UScalar.val = x.activeTimer.map (·.deadlineNs) := by
      rw [sup]; exact clock_of
    refine ⟨inv, cur, ⟨⟨_, _, _, rfl, id⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩⟩, una, by rw [open', sched]; rfl,
      by rw [open', live]; rfl, (fun no => by simp at no), (fun yes => absurd (live.symm.trans yes) (by simp)),
      fun _ => ⟨rfl, Bool.eq_false_iff.mpr ended, ?_, ?_⟩⟩
    · have nonzero : i.val ≠ 0 := by omega
      have ends : s.exhausted = false := Bool.eq_false_iff.mpr ended
      have at' : (target.val = s.una_ord.val) = (target = s.una_ord) := by rw [UScalar.eq_equiv]
      dsimp only at repairs
      simp [x, c, selectiveSenderState, nackUpdate, ends, retry, gen, dead, repairs, selectiveConfig, senderConfig, at']
    · simp only [nackUpdate, clock, arm, Option.map_some, dead]
      rfl

end SelectiveProof
