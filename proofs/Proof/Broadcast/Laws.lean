import Proof.Broadcast.Spec

/-! Geometry of a channel in declaration order. Distances count deliveries
from the root. All rank calculations are local to one channel. -/

namespace BroadcastSpec

variable {p : Profile} {ring : List Nat} {n k r root i d : Nat} {e f : Edge}

theorem fits_iff (n total root channels : Nat) :
    fits n total root channels = true ↔ root < n ∧ n < 2^32 ∧
      0 < channels ∧ channels < 2^32 ∧ channels ≤ total ∧ total < 2^64 ∧
      channels * (n - 1) < 2^32 := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem valid_iff (p : Profile) : p.valid = true ↔
    fits p.ranks p.total p.root p.rings.length = true ∧
    ∀ ring ∈ p.rings, ring.Perm (List.range p.ranks) := by
  simp only [Profile.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

theorem limits (h : p.valid = true) :
    p.root < p.ranks ∧ p.ranks < 2^32 ∧ 0 < p.rings.length ∧ p.rings.length < 2^32 ∧
      p.rings.length ≤ p.total ∧ p.total < 2^64 ∧ p.count < 2^32 :=
  (fits_iff _ _ _ _).mp ((valid_iff p).mp h).1

theorem root_lt (h : p.valid = true) : p.root < p.ranks := (limits h).1

theorem ranks_pos (h : p.valid = true) : 0 < p.ranks := Nat.zero_lt_of_lt (root_lt h)

theorem rank_bound (h : p.valid = true) : p.ranks < 2^32 := (limits h).2.1

theorem channels_pos (h : p.valid = true) : 0 < p.rings.length := (limits h).2.2.1

theorem channel_bound (h : p.valid = true) : p.rings.length < 2^32 := (limits h).2.2.2.1

theorem total_bound (h : p.valid = true) : p.total < 2^64 := (limits h).2.2.2.2.2.1

theorem count_bound (h : p.valid = true) : p.count < 2^32 := (limits h).2.2.2.2.2.2

theorem stripe_bounds (h : p.valid = true) (hk : k < p.rings.length) :
    0 < (stripe p.total p.rings.length k).2 ∧
      (stripe p.total p.rings.length k).1 + (stripe p.total p.rings.length k).2 ≤ p.total := by
  have size := Nat.div_pos (limits h).2.2.2.2.1 (channels_pos h)
  have high := Nat.le_trans (Nat.mul_le_mul_right (p.total / p.rings.length) hk)
    (Nat.mul_div_le p.total p.rings.length)
  rw [Nat.succ_mul] at high
  simp only [stripe]
  split <;> omega

theorem ring_perm (h : p.valid = true) (hk : k < p.rings.length) :
    (p.ring k).Perm (List.range p.ranks) := by
  simp only [Profile.ring, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact ((valid_iff p).mp h).2 _ (List.getElem_mem hk)

theorem ring_length (order : ring.Perm (List.range n)) : ring.length = n := by
  simpa using order.length_eq

theorem index_lt (order : ring.Perm (List.range n)) (hr : r < n) : ring.idxOf r < n := by
  rw [← ring_length order]
  exact List.idxOf_lt_length_iff.mpr (order.mem_iff.mpr (List.mem_range.mpr hr))

theorem rank_lt (order : ring.Perm (List.range n)) (hi : i < n) : ring.getD i i < n := by
  have inRing : i < ring.length := (ring_length order).symm ▸ hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRing, Option.getD_some]
  exact List.mem_range.mp (order.mem_iff.mp (List.getElem_mem inRing))

theorem rank_index (order : ring.Perm (List.range n)) (hr : r < n) :
    ring.getD (ring.idxOf r) (ring.idxOf r) = r := by
  have inRing : ring.idxOf r < ring.length := by rw [ring_length order]; exact index_lt order hr
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inRing,Option.getD_some]
  exact List.getElem_idxOf inRing

theorem index_rank (order : ring.Perm (List.range n)) (hi : i < n) :
    ring.idxOf (ring.getD i i) = i := by
  have inRing : i < ring.length := (ring_length order).symm ▸ hi
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inRing,Option.getD_some]
  exact (order.nodup_iff.mpr List.nodup_range).idxOf_getElem _ _

theorem successor_lt (order : ring.Perm (List.range n)) (hr : r < n) :
    successor ring n r < n := rank_lt order (Nat.mod_lt _ (Nat.zero_lt_of_lt hr))

theorem predecessor_lt (order : ring.Perm (List.range n)) (hr : r < n) :
    predecessor ring n r < n := rank_lt order (Nat.mod_lt _ (Nat.zero_lt_of_lt hr))

theorem successor_predecessor (order : ring.Perm (List.range n)) (hr : r < n) :
    successor ring n (predecessor ring n r) = r := by
  simp only [successor, predecessor, index_rank order (Nat.mod_lt _ (Nat.zero_lt_of_lt hr)),
    Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel (Nat.zero_lt_of_lt hr),
    Nat.add_mod_right, Nat.mod_eq_of_lt (index_lt order hr), rank_index order hr]

theorem predecessor_successor (order : ring.Perm (List.range n)) (hr : r < n) :
    predecessor ring n (successor ring n r) = r := by
  have cancel : 1 + (n - 1) = n := by omega
  simp only [successor, predecessor, index_rank order (Nat.mod_lt _ (Nat.zero_lt_of_lt hr)),
    Nat.mod_add_mod, Nat.add_assoc, cancel, Nat.add_mod_right,
    Nat.mod_eq_of_lt (index_lt order hr), rank_index order hr]

theorem distance_lt (ring : List Nat) (root : Nat) (hr : r < n) :
    distance ring n root r < n := Nat.mod_lt _ (Nat.zero_lt_of_lt hr)

theorem atHop_lt (order : ring.Perm (List.range n)) (hroot : root < n) (d : Nat) :
    atHop ring n root d < n := rank_lt order (Nat.mod_lt _ (Nat.zero_lt_of_lt hroot))

theorem atHop_distance (order : ring.Perm (List.range n)) (hroot : root < n) (hr : r < n) :
    atHop ring n root (distance ring n root r) = r := by
  have lo := index_lt order hroot
  have eq : ring.idxOf root + (ring.idxOf r + n - ring.idxOf root) = ring.idxOf r + n := by omega
  simp only [atHop,distance,Nat.add_mod_mod,eq,Nat.add_mod_right,
    Nat.mod_eq_of_lt (index_lt order hr),rank_index order hr]

theorem distance_atHop (order : ring.Perm (List.range n)) (hroot : root < n) (hd : d < n) :
    distance ring n root (atHop ring n root d) = d := by
  have lo := index_lt order hroot
  have eq (j : Nat) : j + n - ring.idxOf root = j + (n - ring.idxOf root) := by omega
  have cancel : ring.idxOf root + d + (n - ring.idxOf root) = d + n := by omega
  simp only [atHop,distance,index_rank order (Nat.mod_lt _ (Nat.zero_lt_of_lt hd)),eq,
    Nat.mod_add_mod,cancel,Nat.add_mod_right,Nat.mod_eq_of_lt hd]

theorem atHop_zero (order : ring.Perm (List.range n)) (hroot : root < n) :
    atHop ring n root 0 = root := by
  simp only [atHop,Nat.add_zero,Nat.mod_eq_of_lt (index_lt order hroot),rank_index order hroot]

theorem atHop_end (order : ring.Perm (List.range n)) (hroot : root < n) :
    atHop ring n root n = root := by
  simp only [atHop,Nat.add_mod_right,Nat.mod_eq_of_lt (index_lt order hroot),rank_index order hroot]

theorem distance_zero (order : ring.Perm (List.range n)) (hroot : root < n) (hr : r < n) :
    distance ring n root r = 0 ↔ r = root := by
  constructor
  · intro zero
    exact (atHop_distance order hroot hr).symm.trans ((congrArg (atHop ring n root) zero).trans
      (atHop_zero order hroot))
  · intro same
    rw [same]
    simpa only [atHop_zero order hroot] using distance_atHop order hroot (Nat.zero_lt_of_lt hroot)

theorem successor_atHop (order : ring.Perm (List.range n)) (hroot : root < n) (d : Nat) :
    successor ring n (atHop ring n root d) = atHop ring n root (d + 1) := by
  simp only [atHop,successor,index_rank order (Nat.mod_lt _ (Nat.zero_lt_of_lt hroot)),
    Nat.mod_add_mod,Nat.add_assoc]

theorem terminal_iff (order : ring.Perm (List.range n)) (hroot : root < n) (hr : r < n) :
    successor ring n r = root ↔ distance ring n root r + 1 = n := by
  have next := successor_atHop order hroot (distance ring n root r)
  rw [atHop_distance order hroot hr] at next
  rw [next]
  have lt := distance_lt ring root hr
  constructor
  · intro last
    apply Decidable.byContradiction
    intro ne
    have idx := distance_atHop order hroot (show distance ring n root r + 1 < n by omega)
    rw [last, (distance_zero order hroot hroot).mpr rfl] at idx
    omega
  · intro last
    rw [last,atHop_end order hroot]

theorem distance_successor (order : ring.Perm (List.range n)) (hroot : root < n)
    (hr : r < n) (send : successor ring n r ≠ root) :
    distance ring n root (successor ring n r) = distance ring n root r + 1 := by
  have next := successor_atHop order hroot (distance ring n root r)
  rw [atHop_distance order hroot hr] at next
  have lt := distance_lt ring root hr
  have ne := mt (terminal_iff order hroot hr).mpr send
  rw [next]
  exact distance_atHop order hroot (by omega)

/-! ## Senders, receivers and relay gates -/

theorem sent_iff : sent p k r = some e ↔
    successor (p.ring k) p.ranks r ≠ p.root ∧
    e = ⟨k,r,distance (p.ring k) p.ranks p.root r + 1⟩ := by
  unfold sent
  split <;> simp_all [eq_comm]

theorem received_iff : received p k r = some e ↔ r ≠ p.root ∧
    e = ⟨k,predecessor (p.ring k) p.ranks r,distance (p.ring k) p.ranks p.root r⟩ := by
  unfold received
  split <;> simp_all [eq_comm]

theorem sent_none (h : p.valid = true) (hk : k < p.rings.length) (hr : r < p.ranks) :
    sent p k r = none ↔ r = predecessor (p.ring k) p.ranks p.root := by
  have order := ring_perm h hk
  have halted : sent p k r = none ↔ successor (p.ring k) p.ranks r = p.root := by
    unfold sent; split <;> simp_all
  rw [halted]
  constructor
  · intro halt
    rw [← halt,predecessor_successor order hr]
  · rintro rfl
    exact successor_predecessor order (root_lt h)

theorem received_none : received p k r = none ↔ r = p.root := by
  unfold received
  split <;> simp_all

theorem sent_mem (hk : k < p.rings.length) (hr : r < p.ranks) (hs : sent p k r = some e) :
    e ∈ edges p :=
  List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,List.mem_filterMap.mpr ⟨r,List.mem_range.mpr hr,hs⟩⟩

theorem mem_edges : e ∈ edges p ↔
    e.channel < p.rings.length ∧ e.rank < p.ranks ∧ sent p e.channel e.rank = some e := by
  constructor
  · intro he
    obtain ⟨k,hk,row⟩ := List.mem_flatMap.mp he
    obtain ⟨r,hr,hs⟩ := List.mem_filterMap.mp row
    obtain ⟨_,rfl⟩ := sent_iff.mp hs
    exact ⟨List.mem_range.mp hk,List.mem_range.mp hr,hs⟩
  · rintro ⟨hk,hr,hs⟩
    exact sent_mem hk hr hs

theorem target_ne_root (he : e ∈ edges p) : e.target p ≠ p.root :=
  (sent_iff.mp (mem_edges.mp he).2.2).1

theorem step_eq (he : e ∈ edges p) :
    e.step = distance (p.ring e.channel) p.ranks p.root e.rank + 1 :=
  congrArg Edge.step (sent_iff.mp (mem_edges.mp he).2.2).2

theorem step_bounds (h : p.valid = true) (he : e ∈ edges p) :
    0 < e.step ∧ e.step < p.ranks := by
  obtain ⟨hk,hr,_⟩ := mem_edges.mp he
  have stop := mt (terminal_iff (ring_perm h hk) (root_lt h) hr).mpr (target_ne_root he)
  have lt := distance_lt (p.ring e.channel) p.root hr
  rw [step_eq he]
  omega

theorem target_lt (h : p.valid = true) (he : e ∈ edges p) : e.target p < p.ranks :=
  successor_lt (ring_perm h (mem_edges.mp he).1) (mem_edges.mp he).2.1

theorem target_distance (h : p.valid = true) (he : e ∈ edges p) :
    distance (p.ring e.channel) p.ranks p.root (e.target p) = e.step := by
  obtain ⟨hk,hr,_⟩ := mem_edges.mp he
  exact (distance_successor (ring_perm h hk) (root_lt h) hr (target_ne_root he)).trans
    (step_eq he).symm

theorem target_ne (h : p.valid = true) (he : e ∈ edges p) : e.target p ≠ e.rank := by
  intro loop
  have hd := target_distance h he
  rw [loop,step_eq he] at hd
  omega

theorem received_target (h : p.valid = true) (he : e ∈ edges p) :
    received p e.channel (e.target p) = some e := by
  obtain ⟨hk,hr,_⟩ := mem_edges.mp he
  refine received_iff.mpr ⟨target_ne_root he,?_⟩
  rw [target_distance h he,Edge.target,predecessor_successor (ring_perm h hk) hr]

theorem received_mem (h : p.valid = true) (hk : k < p.rings.length) (hr : r < p.ranks)
    (recv : received p k r = some e) :
    e ∈ edges p ∧ e.channel = k ∧ e.target p = r := by
  obtain ⟨nonroot,rfl⟩ := received_iff.mp recv
  have order := ring_perm h hk
  have dst := successor_predecessor order hr
  have prev := predecessor_lt order hr
  have next := distance_successor order (root_lt h) prev (by rwa [dst])
  rw [dst] at next
  exact ⟨sent_mem hk prev (sent_iff.mpr ⟨by rwa [dst],by rw [next]⟩),rfl,dst⟩

theorem received_edge (h : p.valid = true) (hk : k < p.rings.length) (hr : r < p.ranks) :
    received p k r = some e ↔ e ∈ edges p ∧ e.channel = k ∧ e.target p = r := by
  refine ⟨received_mem h hk hr,?_⟩
  rintro ⟨he,rfl,rfl⟩
  exact received_target h he

theorem wait_none (h : p.valid = true) (he : e ∈ edges p) :
    e.wait p = none ↔ e.step = 1 := by
  obtain ⟨hk,hr,_⟩ := mem_edges.mp he
  rw [Edge.wait,received_none,step_eq he,← distance_zero (ring_perm h hk) (root_lt h) hr]
  omega

theorem wait_decreases (h : p.valid = true) (he : e ∈ edges p) (hw : e.wait p = some f) :
    f ∈ edges p ∧ f.channel = e.channel ∧ f.target p = e.rank ∧ f.step + 1 = e.step := by
  obtain ⟨hk,hr,_⟩ := mem_edges.mp he
  obtain ⟨hf,channel,target⟩ := received_mem h hk hr hw
  refine ⟨hf,channel,target,?_⟩
  rw [← target_distance h hf,channel,target,step_eq he]

theorem wait_mem (h : p.valid = true) (he : e ∈ edges p) (hw : e.wait p = some f) :
    f ∈ edges p := (wait_decreases h he hw).1

theorem wait_step (h : p.valid = true) (he : e ∈ edges p) (hw : e.wait p = some f) :
    f.step + 1 = e.step := (wait_decreases h he hw).2.2.2

theorem wait_target (h : p.valid = true) (he : e ∈ edges p) (hw : e.wait p = some f) :
    f.target p = e.rank := (wait_decreases h he hw).2.2.1

theorem wait_iff (h : p.valid = true) (he : e ∈ edges p) :
    e.wait p = some f ↔ f ∈ edges p ∧ f.channel = e.channel ∧ f.target p = e.rank := by
  obtain ⟨hk,hr,_⟩ := mem_edges.mp he
  exact received_edge h hk hr

theorem wait_chunk (h : p.valid = true) (he : e ∈ edges p) (hw : e.wait p = some f) :
    f.chunk p = e.chunk p := by
  simp only [Edge.chunk,(wait_decreases h he hw).2.1]

inductive Before (p : Profile) : Edge → Edge → Prop
  | wait {e f : Edge} : e ∈ edges p → e.wait p = some f → Before p f e
  | trans {e f g : Edge} : Before p e f → Before p f g → Before p e g

theorem before_lt (h : p.valid = true) (hb : Before p f e) : f.step < e.step := by
  induction hb with
  | wait he hw => have := wait_step h he hw; omega
  | trans _ _ l r => exact Nat.lt_trans l r

theorem waits_acyclic (h : p.valid = true) (e : Edge) : ¬ Before p e e :=
  fun cycle => Nat.lt_irrefl _ (before_lt h cycle)

end BroadcastSpec
