import Proof.Selective.Sender

/-! # The state of a selective sender between steps

`Facts` gives names to the parts of `SenderInv`. `Valid` adds what the next step reads: the
repair cursor does not pass a queued repair, and a sender that a window parked is not armed. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce
  RustTime.roce_selective SelectiveSpec
open PfcControl.Grid (senderConfig status)
open LeanGuard.Days.Roce (Pacer Status)

/-- A bound computation that returned ran its first step. -/
theorem bind_eq_ok {α β : Type u} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases hm : m.match with
  | ok a =>
    have hok : m = ok a := Result.match.isOk.mp hm
    rw [hok, bind_ok] at h
    exact ⟨a, hok, h⟩
  | vis e k =>
    have hvis : m = Result.vis e k := Result.match.isVis.mp hm
    rw [hvis, bind_vis] at h
    have hm' := congrArg Result.match h
    simp [Result.match.vis, Result.match.ok] at hm'
  | div =>
    have hdiv : m = Result.div := Result.match.isDiv.mp hm
    rw [hdiv, bind_div] at h
    have hm' := congrArg Result.match h
    simp [Result.match.div, Result.match.ok] at hm'

structure Facts (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) : Prop where
  mtu : 0 < r.pacer.mtu_bytes.val
  total : 0 < r.pacer.total_bytes.val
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
  ackedRing : RingInv s.acked
    (if s.una_ord.val < s.high_ord.val then s.una_ord.val + 1 else s.una_ord.val) s.high_ord.val
  repairRing : RingInv s.pending_repairs s.una_ord.val s.high_ord.val
  apart : SliceDisjoint s.acked s.pending_repairs
  count : s.pending_repair_count.val = (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).length
  cursorLow : s.una_ord.val ≤ s.repair_cursor.val
  cursorHigh : s.repair_cursor.val ≤ s.high_ord.val
  cursorIdle : s.pending_repair_count.val = 0 → s.repair_cursor.val = s.una_ord.val
  retries : s.retry_count.val ≤ s.retry_limit.val
  ended : s.exhausted = true → s.pending_repair_count.val = 0 ∧ s.active_timer_generation.val = 0 ∧
    r.rto_deadline_ns.val = 0 ∧
    s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val
  timer : s.active_timer_generation.val ≠ 0 ↔ s.exhausted = false ∧ s.una_ord.val < s.high_ord.val
  generation : s.active_timer_generation.val ≠ 0 →
    s.active_timer_generation.val = s.timer_generation.val
  first : s.first_send_time_ns.isSome = true ↔ 0 < s.high_ord.val
  rate : r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val

theorem facts_iff {g r s} : SenderInv g r s ↔ Facts g r s := by
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z, a', b'⟩
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z, a', b'⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z, a', b'⟩
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, z, a', b'⟩

theorem SenderInv.facts {g r s} (h : SenderInv g r s) : Facts g r s := facts_iff.mp h

structure Valid (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) : Prop where
  inv : SenderInv g r s
  cursor : CursorLeMin s
  parked : r.window_parked = true → r.pacer_armed = false

/-- The rate that a step of the specification reads. -/
abbrev rate (r : RoceGenerator) : Nat := r.controller.current_rate_bps.val

/-! ## Ring and packet arithmetic that a step needs -/

theorem packet_start {mtu total ord : Nat} (hmtu : 0 < mtu) (hlt : ord < totalPackets mtu total) :
    ord * mtu < total := by
  unfold totalPackets at hlt
  have h1 : (ord + 1) * mtu ≤ total + mtu - 1 :=
    Nat.le_trans (Nat.mul_le_mul_right mtu hlt) (Nat.div_mul_le_self _ _)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- A ring keeps its invariant and its set when the high end grows; the low end can move if the
range was empty. -/
theorem RingInv.grow {ws : Slice U64} {lo hi lo' hi' : Nat} (h : RingInv ws lo hi)
    (low : lo' ≤ lo ∨ lo = hi) (up : hi ≤ hi') (order : lo' ≤ hi')
    (span : hi' - lo' ≤ ws.length * 64) : RingInv ws lo' hi' := by
  refine ⟨h.1, h.2.1, order, span, fun w hw b hb hset => ?_⟩
  obtain ⟨ord, h1, h2, h3, h4⟩ := h.2.2.2.2 w hw b hb hset
  exact ⟨ord, by omega, by omega, h3, h4⟩

theorem sliceSet_grow {ws : Slice U64} {lo hi hi' : Nat} (h : RingInv ws lo hi)
    (up : hi ≤ hi') (span : hi' - lo ≤ ws.length * 64) : sliceSet ws lo hi' = sliceSet ws lo hi := by
  apply sortedNodup_ext (sliceSet_sorted ws lo hi') (sliceSet_sorted ws lo hi)
  intro x
  rw [mem_sliceSet ws lo hi' x h.1, mem_sliceSet ws lo hi x h.1]
  by_cases old : lo ≤ x ∧ x < hi
  · simp [old, show x < hi' by omega]
  · by_cases new : lo ≤ x ∧ x < hi'
    · cases bit : sliceBit ws ((x / 64) % ws.length) (x % 64)
      · simp
      · obtain ⟨ord, h1, h2, h3, h4⟩ :=
          h.2.2.2.2 _ (Nat.mod_lt _ h.1) _ (Nat.mod_lt _ (by decide)) bit
        have := no_alias_after_wrap h.1 span new.1 new.2 h1 (by omega) h3.symm h4.symm
        omega
    · simp [old, new]

theorem erase_length {x : Nat} {l : List Nat} (sorted : isSortedNodup l = true)
    (inside : mem x l = true) : (eraseOrd x l).length + 1 = l.length := by
  have plain : ∀ y, y ∈ eraseOrd x l ↔ y ≠ x ∧ y ∈ l := by
    intro y
    have := mem_eraseOrd x y sorted
    rw [← mem_iff_in, ← mem_iff_in, this]
    simp
  have nodup := fun {l : List Nat} (h : isSortedNodup l = true) =>
    ((isSortedNodup_iff_pairwise l).mp h).imp Nat.ne_of_lt
  have same : (eraseOrd x l).Perm (l.erase x) :=
    (List.perm_ext_iff_of_nodup (nodup (eraseOrd_sorted x sorted))
      ((nodup sorted).erase x)).mpr fun y => by
        rw [plain, List.Nodup.mem_erase_iff (nodup sorted)]
  have member := (mem_iff_in x l).mp inside
  rw [same.length_eq, List.length_erase_of_mem member]
  have := List.length_pos_of_mem member
  omega

theorem SliceDisjoint.clear {a b b' : Slice U64} {q k : Nat} (h : SliceDisjoint a b)
    (same : b'.length = b.length) (bits : ∀ w < b.length, ∀ i < 64,
      sliceBit b' w i = if w = q ∧ i = k then false else sliceBit b w i) : SliceDisjoint a b' := by
  refine ⟨h.1.trans same.symm, fun w hw i hi => ?_⟩
  have old := h.2 w hw i hi
  rw [bits w (h.1 ▸ hw) i hi]
  split
  · simp
  · exact old

namespace Facts

theorem repairs_empty {g r s} (f : Facts g r s) :
    (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).isEmpty =
      decide (s.pending_repair_count.val = 0) := by
  rw [f.count]
  cases sliceSet s.pending_repairs s.una_ord.val s.high_ord.val <;> simp

theorem no_repairs {g r s} (f : Facts g r s) (none : s.pending_repair_count.val = 0) :
    sliceSet s.pending_repairs s.una_ord.val s.high_ord.val = [] :=
  List.eq_nil_of_length_eq_zero (by rw [← f.count]; exact none)

/-- The number of words of a ring covers the packet range. -/
theorem room {g r s} (f : Facts g r s) : s.reorder_packets.val ≤ bitmapWords s.reorder_packets.val * 64 :=
  (bitmapWords_bounds f.reorder f.reorderMax).2.2

end Facts

/-- The whole result of `settle_selective_sender`: only the predicted status and the two byte
counts for display change, and the new state is the settled state of the specification. The
specification settles the state `{... with pacer, nextTickNs, status}` that the step has chosen;
it must agree with the armed flag, and its tick with the departure field where it is read. -/
theorem settle_full {g r s} (h : SenderInv g r s) (cursor : CursorLeMin s) (parked : GeneratorStatus)
    (ack : Nat) (p : Pacer) (n : Option Nat) (q : Status) (arm : p = .armed ↔ r.pacer_armed = true)
    (tick : r.pacer_armed = true ∨ s.exhausted = false ∧ status parked = .stopped →
      n = some g.next_emission.departure_time_ns.val) :
    ∃ st out, scalar.selective.settle_selective_sender g r s parked =
        ok {g with
          next_emission := {g.next_emission with status := st}
          feedback := {g.feedback with outstanding_bytes := out, unacknowledged_bytes := out}} ∧
      ∀ g', g'.next_emission.status = st →
        g'.next_emission.departure_time_ns = g.next_emission.departure_time_ns →
        selectiveSenderState g' r s = settleSelective (selectiveConfig r s ack) (rate r)
          {selectiveSenderState g r s with pacer := p, nextTickNs := n, status := q} (status parked) := by
  obtain ⟨st, run, view⟩ := settled_selective_status_refines (ackSize := ack) h cursor parked
  have f := h.facts
  have le : r.snd_una.val ≤ g.bytes_emitted.val := by
    rw [f.bytes, f.next, f.una]; exact frontierBytes_mono _ _ f.order
  obtain ⟨out, sub, _, _⟩ := success (U64.sub_spec (x := g.bytes_emitted) (y := r.snd_una) le)
  refine ⟨st, out, by simp only [scalar.selective.settle_selective_sender, run, sub, bind_ok], ?_⟩
  intro g' same time
  have armed : (selectiveSenderState g r s).pacer = .armed ↔ r.pacer_armed = true := by
    simp only [selectiveSenderState, selectivePacer]
    cases r.pacer_armed <;> simp
    split <;> (try split) <;> simp
  have status' : status st = (settleSelective (selectiveConfig r s ack) (rate r)
      {selectiveSenderState g r s with pacer := p, nextTickNs := n, status := q} (status parked)).status := by
    rw [view]
    simp only [settleSelective, armed, arm]
    rfl
  have ends : r.pacer_armed = false → s.exhausted = false → status st = .stopped → status parked = .stopped := by
    intro off live stop
    rw [status'] at stop
    have no : ¬p = .armed := by simp [arm, off]
    have shape : (settleSelective (selectiveConfig r s ack) (rate r)
        {selectiveSenderState g r s with pacer := p, nextTickNs := n, status := q} (status parked)).status =
        if isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) then .finished
        else status parked := by
      simp only [settleSelective, no, ite_false]
      simp only [selectiveSenderState, live, Bool.false_eq_true, ite_false]
      rfl
    rw [shape] at stop
    by_cases c : isComplete (selectiveConfig r s ack) (selectiveSenderState g r s) = true
    · rw [ite_eq_left c] at stop; cases stop
    · rwa [ite_eq_right c] at stop
  have fields : ∀ x : SelectiveSenderState, (settleSelective (selectiveConfig r s ack) (rate r) x (status parked)) =
      {x with
        status := (settleSelective (selectiveConfig r s ack) (rate r) x (status parked)).status
        pacer := (settleSelective (selectiveConfig r s ack) (rate r) x (status parked)).pacer
        nextTickNs := (settleSelective (selectiveConfig r s ack) (rate r) x (status parked)).nextTickNs} := fun _ => rfl
  have pace : (settleSelective (selectiveConfig r s ack) (rate r)
      {selectiveSenderState g r s with pacer := p, nextTickNs := n, status := q} (status parked)).pacer =
      selectivePacer r.pacer_armed s.exhausted st := by
    change (if p = .armed then Pacer.armed else if s.exhausted then .parked else
      if (settleSelective (selectiveConfig r s ack) (rate r)
        {selectiveSenderState g r s with pacer := p, nextTickNs := n, status := q} (status parked)).status
          = .stopped then .stopped else .parked) = _
    rw [← status']
    simp only [arm, selectivePacer]
  have next : (settleSelective (selectiveConfig r s ack) (rate r)
      {selectiveSenderState g r s with pacer := p, nextTickNs := n, status := q} (status parked)).nextTickNs =
      if selectivePacer r.pacer_armed s.exhausted st = .parked then none
      else some g.next_emission.departure_time_ns.val := by
    rw [← pace]
    change (if (settleSelective (selectiveConfig r s ack) (rate r)
        {selectiveSenderState g r s with pacer := p, nextTickNs := n, status := q} (status parked)).pacer
          = .parked then none else n) = _
    split
    · rfl
    · rename_i on
      rw [pace] at on
      refine tick ?_
      cases armed : r.pacer_armed
      · refine .inr ?_
        simp only [selectivePacer, armed, Bool.false_eq_true, ite_false] at on
        cases dead : s.exhausted
        · simp only [dead, Bool.false_eq_true, ite_false] at on
          exact ⟨rfl, ends armed dead (by by_contra no; simp [no] at on)⟩
        · simp [dead] at on
      · exact .inl rfl
  rw [fields, ← status', pace, next]
  simp only [selectiveSenderState, same, time]

/-- `settle_full` for a call that returned. -/
theorem settle_run {g r s G} (h : SenderInv g r s) (cursor : CursorLeMin s) (parked : GeneratorStatus)
    (ack : Nat) (p : Pacer) (n : Option Nat) (q : Status) (arm : p = .armed ↔ r.pacer_armed = true)
    (tick : r.pacer_armed = true ∨ s.exhausted = false ∧ status parked = .stopped →
      n = some g.next_emission.departure_time_ns.val)
    (run : scalar.selective.settle_selective_sender g r s parked = ok G) :
    (∃ st out, G = {g with
        next_emission := {g.next_emission with status := st}
        feedback := {g.feedback with outstanding_bytes := out, unacknowledged_bytes := out}}) ∧
      ∀ k, selectiveSenderState {G with kind := k} r s = settleSelective (selectiveConfig r s ack) (rate r)
          {selectiveSenderState g r s with pacer := p, nextTickNs := n, status := q} (status parked) := by
  obtain ⟨st, out, made, same⟩ := settle_full h cursor parked ack p n q arm tick
  rw [made] at run
  obtain rfl : _ = G := by simpa using run
  exact ⟨⟨st, out, rfl⟩, fun k => same _ rfl rfl⟩

theorem settle_armed (c : Config) (b : Nat) (x : SelectiveSenderState) (q : Status) :
    (settleSelective c b x q).pacer = .armed ↔ x.pacer = .armed := by
  by_cases on : x.pacer = .armed
  · simp [settleSelective, on]
  · have : ∀ (a b : Prop) [Decidable a] [Decidable b],
        (if a then Pacer.parked else if b then Pacer.stopped else Pacer.parked) ≠ .armed := by
      intro a b _ _; split <;> [skip; split] <;> exact fun h => by cases h
    simpa only [settleSelective, on, iff_false, ite_false] using this _ _

theorem settle_work (c : Config) (b : Nat) (x : SelectiveSenderState) (q : Status) :
    hasSendWork c (settleSelective c b x q) = hasSendWork c x := rfl

theorem settle_window (c : Config) (b : Nat) (x : SelectiveSenderState) (q : Status) :
    selectiveWindowBound c b (settleSelective c b x q) = selectiveWindowBound c b x := rfl

/-- A sender with work and an unarmed pacer keeps the status that the step gives it. -/
theorem settle_parked (c : Config) (b : Nat) (x : SelectiveSenderState) (q : Status)
    (work : hasSendWork c x = true) (off : x.pacer ≠ .armed) :
    (settleSelective c b x q).pacer = if q = .stopped then .stopped else .parked := by
  simp only [hasSendWork, Bool.and_eq_true, Bool.not_eq_true'] at work
  simp [settleSelective, work.1.1, work.1.2, off]

/-- A step that chooses the state as it stands: the status is only predicted again. -/
theorem settle_same {g r s} (h : SenderInv g r s) (cursor : CursorLeMin s) (ack : Nat) :
    ∃ st out, scalar.selective.settle_selective_sender g r s g.next_emission.status =
        ok {g with
          next_emission := {g.next_emission with status := st}
          feedback := {g.feedback with outstanding_bytes := out, unacknowledged_bytes := out}} ∧
      ∀ g', g'.next_emission.status = st →
        g'.next_emission.departure_time_ns = g.next_emission.departure_time_ns →
        selectiveSenderState g' r s = settleSelective (selectiveConfig r s ack) (rate r)
          (selectiveSenderState g r s) (selectiveSenderState g r s).status := by
  refine settle_full h cursor g.next_emission.status ack (selectiveSenderState g r s).pacer
    (selectiveSenderState g r s).nextTickNs (selectiveSenderState g r s).status ?_ ?_
  · simp only [selectiveSenderState, selectivePacer]
    cases r.pacer_armed <;> simp
    split <;> (try split) <;> simp
  · intro on
    simp only [selectiveSenderState, selectivePacer]
    rcases on with on | ⟨live, stop⟩
    · simp [on]
    · cases armed : r.pacer_armed <;> simp [live, stop]

end SelectiveProof
