import Proof.Selective.Sender

/-!
# What holds of a sender with selective recovery

`Facts` gives names to the parts of `SenderInv`. The file also has the facts about rings and packets that a frame needs.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce
  RustTime.roce_selective SelectiveSpec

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

end SelectiveProof
