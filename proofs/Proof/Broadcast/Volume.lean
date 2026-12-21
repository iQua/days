import Proof.Broadcast.Data

/-! Canonical keys, exact transfer count and payload volume. Every
nonroot receives the full vector. A rank sending on a subset of channels
can never relay more than the vector's length. -/

namespace BroadcastSpec

variable {p : Profile} {k r i : Nat} {e : Edge}

def channelRows (p : Profile) (k : Nat) :=
  (List.range p.ranks).filterMap (sent p k)

theorem mem_channelRows : e ∈ channelRows p k ↔
    e.channel = k ∧ e.rank < p.ranks ∧ sent p k e.rank = some e := by
  unfold channelRows
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i,hi,hs⟩
    obtain ⟨_,rfl⟩ := sent_iff.mp hs
    exact ⟨rfl,List.mem_range.mp hi,hs⟩
  · rintro ⟨_,hr,hs⟩
    exact ⟨_,List.mem_range.mpr hr,hs⟩

/-- The prefix omits the final receiver precisely when the receiver
precedes the end of the prefix in source-rank order. -/
theorem prefix_length (h : p.valid = true) (hk : k < p.rings.length) (hi : i ≤ p.ranks) :
    ((List.range i).filterMap (sent p k)).length =
      i - (if predecessor (p.ring k) p.ranks p.root < i then 1 else 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.filterMap_append,List.length_append,ih (by omega)]
    have lt : i < p.ranks := hi
    cases hs : sent p k i with
    | none =>
      have terminal := (sent_none h hk lt).mp hs
      rw [List.filterMap_cons_none hs]
      simp [terminal]
    | some edge =>
      have active : i ≠ predecessor (p.ring k) p.ranks p.root := by
        intro eq
        rw [(sent_none h hk lt).mpr eq] at hs
        contradiction
      rw [List.filterMap_cons_some hs]
      simp only [List.length_cons,List.filterMap_nil,List.length_nil]
      split <;> split <;> omega

theorem channel_length (h : p.valid = true) (hk : k < p.rings.length) :
    (channelRows p k).length = p.ranks - 1 := by
  rw [channelRows,prefix_length h hk (Nat.le_refl _),
    ite_eq_left (predecessor_lt (ring_perm h hk) (root_lt h))]

theorem channels_length (h : p.valid = true) (hi : i ≤ p.rings.length) :
    ((List.range i).flatMap (channelRows p)).length = i * (p.ranks - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      ih (by omega),channel_length h hi,Nat.succ_mul]

theorem edges_length (h : p.valid = true) : (edges p).length = p.count :=
  channels_length h (Nat.le_refl _)

theorem no_sends (h : p.valid = true) : edges p = [] ↔ p.ranks = 1 := by
  have pos := channels_pos h
  have ranks := ranks_pos h
  rw [List.eq_nil_iff_length_eq_zero,edges_length h,Profile.count,Nat.mul_eq_zero]
  omega

private theorem increasing (n : Nat) : (List.range n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  simpa only [List.getElem_range] using lt

theorem edges_order (p : Profile) : (edges p).Pairwise fun x y =>
    x.channel < y.channel ∨ (x.channel = y.channel ∧ x.rank < y.rank) := by
  rw [edges,List.pairwise_flatMap]
  constructor
  · intro k _
    rw [List.pairwise_filterMap]
    apply (increasing _).imp
    intro i j lt x hx y hy
    rw [(sent_iff.mp hx).2,(sent_iff.mp hy).2]
    exact Or.inr ⟨rfl,lt⟩
  · apply (increasing _).imp
    intro i j lt x hx y hy
    rw [(mem_channelRows.mp hx).1,(mem_channelRows.mp hy).1]
    exact Or.inl lt

theorem edges_nodup (_ : p.valid = true) : (edges p).Nodup := by
  apply (edges_order p).imp
  rintro x y before rfl
  rcases before with lt | ⟨_,lt⟩ <;> exact (Nat.lt_irrefl _ lt).elim

private theorem split_range {i n : Nat} (hi : i < n) :
    List.range n = List.range i ++ i :: ((List.range (n - (i + 1))).map (i + 1 + ·)) := by
  calc
    List.range n = List.range ((i+1) + (n - (i + 1))) :=
      congrArg List.range (by omega)
    _ = _ := by rw [List.range_add,List.range_succ,List.append_assoc,List.singleton_append]

theorem index_in_channel (h : p.valid = true) (he : e ∈ edges p) :
    (channelRows p e.channel).idxOf e =
      e.rank - (if predecessor (p.ring e.channel) p.ranks p.root < e.rank then 1 else 0) := by
  obtain ⟨hk,hr,hs⟩ := mem_edges.mp he
  have past : e ∉ (List.range e.rank).filterMap (sent p e.channel) := by
    intro mem
    obtain ⟨i,hi,hi'⟩ := List.mem_filterMap.mp mem
    have lt := List.mem_range.mp hi
    have same : e.rank = i := congrArg Edge.rank (sent_iff.mp hi').2
    omega
  rw [channelRows,split_range hr,List.filterMap_append,List.idxOf_append,ite_eq_right past,
    List.filterMap_cons_some hs,List.idxOf_cons_self,Nat.zero_add,prefix_length h hk (Nat.le_of_lt hr)]

theorem edge_index (h : p.valid = true) (he : e ∈ edges p) :
    (edges p).idxOf e = e.channel * (p.ranks - 1) + e.rank -
      (if predecessor (p.ring e.channel) p.ranks p.root < e.rank then 1 else 0) := by
  obtain ⟨hk,hr,hs⟩ := mem_edges.mp he
  have prior : e ∉ (List.range e.channel).flatMap (channelRows p) := by
    intro mem
    obtain ⟨j,hj,member⟩ := List.mem_flatMap.mp mem
    have eq := (mem_channelRows.mp member).1
    have lt := List.mem_range.mp hj
    omega
  have here : e ∈ channelRows p e.channel := mem_channelRows.mpr ⟨rfl,hr,hs⟩
  change ((List.range p.rings.length).flatMap (channelRows p)).idxOf e = _
  rw [split_range hk,List.flatMap_append,List.idxOf_append,ite_eq_right prior,List.flatMap_cons,
    List.idxOf_append,ite_eq_left here,index_in_channel h he,channels_length h (Nat.le_of_lt hk)]
  split <;> omega

/-! ## Message volume by stripe and by rank -/

def payload (p : Profile) (rows : List Edge) :=
  (rows.map fun e => (e.chunk p).2).sum

theorem payload_append (p : Profile) (xs ys : List Edge) :
    payload p (xs ++ ys) = payload p xs + payload p ys := by
  rw [payload,List.map_append,List.sum_append_nat]
  rfl

theorem channel_payload (h : p.valid = true) (hk : k < p.rings.length) :
    payload p (channelRows p k) = (p.ranks - 1) * (stripe p.total p.rings.length k).2 := by
  have same : (channelRows p k).map (fun e => (e.chunk p).2) =
      List.replicate (channelRows p k).length (stripe p.total p.rings.length k).2 := by
    apply List.map_eq_replicate_iff.mpr
    intro e he
    rw [Edge.chunk,(mem_channelRows.mp he).1]
  rw [payload,same,List.sum_replicate_nat,channel_length h hk]

private theorem stripe_prefix {c total : Nat} (hi : i < c) :
    ((List.range i).map fun k => (stripe total c k).2).sum = i * (total / c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.sum_append_nat,ih (by omega),Nat.succ_mul]
    simp [stripe, Nat.ne_of_lt hi]

theorem stripe_sum {c total : Nat} (hc : 0 < c) :
    ((List.range c).map fun k => (stripe total c k).2).sum = total := by
  cases c with
  | zero => contradiction
  | succ i =>
    have cap := Nat.mul_div_le total (i + 1)
    rw [Nat.succ_mul] at cap
    rw [List.range_succ,List.map_append,List.sum_append_nat,stripe_prefix (Nat.lt_succ_self i)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,stripe,↓reduceIte]
    exact Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) cap)

theorem traffic (h : p.valid = true) : payload p (edges p) = (p.ranks - 1) * p.total := by
  have prefixSum (m : Nat) (hm : m ≤ p.rings.length) :
      payload p ((List.range m).flatMap (channelRows p)) =
      (p.ranks - 1) * ((List.range m).map fun k => (stripe p.total p.rings.length k).2).sum := by
    induction m with
    | zero => simp [payload]
    | succ m ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,payload_append,
        List.map_append,List.sum_append_nat,Nat.mul_add,ih (by omega),channel_payload h hm]
      simp
  exact (prefixSum _ (Nat.le_refl _)).trans (congrArg ((p.ranks - 1) * ·) (stripe_sum (channels_pos h)))

theorem sends_bound (h : p.valid = true) (r : Nat) : payload p (sends p r) ≤ p.total := by
  have le (ks : List Nat) : payload p (ks.filterMap fun k => sent p k r) ≤
      (ks.map fun k => (stripe p.total p.rings.length k).2).sum := by
    induction ks with
    | nil => exact Nat.le_refl 0
    | cons k ks ih =>
      rw [List.map_cons,List.sum_cons]
      cases hs : sent p k r with
      | none =>
        rw [List.filterMap_cons_none (f := fun k => sent p k r) (a := k) hs]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
      | some e =>
        rw [List.filterMap_cons_some (f := fun k => sent p k r) (a := k) hs]
        rw [payload,List.map_cons,List.sum_cons,(sent_iff.mp hs).2]
        exact Nat.add_le_add_left ih _
  exact Nat.le_trans (le _) (Nat.le_of_eq (stripe_sum (channels_pos h)))

theorem receipts_payload (h : p.valid = true) (r : Nat) :
    payload p (receipts p r) = if r = p.root then 0 else p.total := by
  by_cases root : r = p.root
  · have empty (xs : List Nat) : (xs.filterMap fun k => received p k r) = [] := by
      induction xs with
      | nil => rfl
      | cons k ks ih =>
        rw [List.filterMap_cons_none (f := fun k => received p k r) (a := k) (received_none.mpr root)]
        exact ih
    rw [receipts,empty,ite_eq_left root]; rfl
  · rw [ite_eq_right root]
    have all (ks : List Nat) :
        payload p (ks.filterMap fun k => received p k r) =
          (ks.map fun k => (stripe p.total p.rings.length k).2).sum := by
      induction ks with
      | nil => rfl
      | cons k ks ih =>
        simp only [payload,List.filterMap_cons,received,root,↓reduceIte,List.map_cons,
          List.sum_cons,Edge.chunk] at ih ⊢
        rw [ih]
    exact (all (List.range p.rings.length)).trans (stripe_sum (channels_pos h))

theorem mem_sends (hr : r < p.ranks) :
    e ∈ sends p r ↔ e ∈ edges p ∧ e.rank = r := by
  rw [sends,List.mem_filterMap]
  constructor
  · rintro ⟨k,hk,hs⟩
    exact ⟨sent_mem (List.mem_range.mp hk) hr hs,congrArg Edge.rank (sent_iff.mp hs).2⟩
  · rintro ⟨he,rfl⟩
    obtain ⟨hk,_,hs⟩ := mem_edges.mp he
    exact ⟨_,List.mem_range.mpr hk,hs⟩

theorem mem_receipts (h : p.valid = true) (hr : r < p.ranks) :
    e ∈ receipts p r ↔ e ∈ edges p ∧ e.target p = r := by
  rw [receipts,List.mem_filterMap]
  constructor
  · rintro ⟨k,hk,hs⟩
    obtain ⟨he,_,target⟩ := received_mem h (List.mem_range.mp hk) hr hs
    exact ⟨he,target⟩
  · rintro ⟨he,rfl⟩
    exact ⟨_,List.mem_range.mpr (mem_edges.mp he).1,received_target h he⟩

theorem terminal_exit (h : p.valid = true) (hk : k < p.rings.length)
    (hr : r < p.ranks) (active : 1 < p.ranks) (last : sent p k r = none) :
    (∀ e ∈ sends p r, e.channel ≠ k) ∧
      ∃ a ∈ receipts p r, a.channel = k ∧ a.step = p.ranks - 1 := by
  obtain ⟨a,ha,recv,dst,endStep⟩ := terminal_receipt h hk hr active last
  refine ⟨?_,a,(mem_receipts h hr).mpr ⟨ha,dst⟩,
    congrArg Edge.channel (received_iff.mp recv).2,endStep⟩
  intro x hx same
  obtain ⟨he,rank⟩ := (mem_sends hr).mp hx
  have some := (mem_edges.mp he).2.2
  rw [rank,same,last] at some
  contradiction

end BroadcastSpec
