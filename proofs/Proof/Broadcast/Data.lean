import Proof.Broadcast.Laws

/-! A stripe arrives one hop at a time. Every actual send is from a rank
that has the root's copy, and no send can overwrite the root's copy. -/

namespace BroadcastSpec

variable {p : Profile} {ring : List Nat} {n k r root d b : Nat} {e f : Edge}

theorem sender_atHop (h : p.valid = true) (he : e ∈ edges p) :
    atHop (p.ring e.channel) p.ranks p.root (e.step - 1) = e.rank := by
  obtain ⟨hk,hr,_⟩ := mem_edges.mp he
  rw [step_eq he,Nat.add_sub_cancel]
  exact atHop_distance (ring_perm h hk) (root_lt h) hr

theorem target_atHop (h : p.valid = true) (he : e ∈ edges p) :
    atHop (p.ring e.channel) p.ranks p.root e.step = e.target p := by
  have order := ring_perm h (mem_edges.mp he).1
  exact (congrArg (atHop (p.ring e.channel) p.ranks p.root) (target_distance h he).symm).trans
    (atHop_distance order (root_lt h) (target_lt h he))

theorem unique_step (h : p.valid = true) (he : e ∈ edges p) (hf : f ∈ edges p)
    (channel : e.channel = f.channel) (step : e.step = f.step) : e = f := by
  have rank : e.rank = f.rank := by
    rw [← sender_atHop h he,← sender_atHop h hf,channel,step]
  cases e; cases f; simp_all

theorem hop_mem (h : p.valid = true) (hk : k < p.rings.length) (hd : d + 1 < p.ranks) :
    Edge.mk k (atHop (p.ring k) p.ranks p.root d) (d + 1) ∈ edges p := by
  have order := ring_perm h hk
  have rt := root_lt h
  have lt := atHop_lt order rt d
  have idx := distance_atHop order rt (show d < p.ranks by omega)
  refine sent_mem hk lt (sent_iff.mpr ⟨?_,?_⟩)
  · rw [Ne,terminal_iff order rt lt,idx]
    exact Nat.ne_of_lt hd
  · rw [idx]

theorem each_step (h : p.valid = true) (hk : k < p.rings.length) (lo : 0 < d)
    (hi : d < p.ranks) :
    ∃ a ∈ edges p, a.channel = k ∧ a.step = d ∧
      ∀ x ∈ edges p, x.channel = k → x.step = d → x = a := by
  have eq := Nat.sub_add_cancel lo
  have mem := hop_mem h hk (show d - 1 + 1 < p.ranks by omega)
  rw [eq] at mem
  exact ⟨_,mem,rfl,rfl,fun _ hx ch step => unique_step h hx mem ch step⟩

theorem each_receipt (h : p.valid = true) (hk : k < p.rings.length) (hr : r < p.ranks)
    (nonroot : r ≠ p.root) :
    ∃ a ∈ edges p, a.channel = k ∧ a.target p = r ∧
      ∀ x ∈ edges p, x.channel = k → x.target p = r → x = a := by
  let a := Edge.mk k (predecessor (p.ring k) p.ranks r) (distance (p.ring k) p.ranks p.root r)
  have recv : received p k r = some a := received_iff.mpr ⟨nonroot,rfl⟩
  obtain ⟨ha,_,dst⟩ := received_mem h hk hr recv
  refine ⟨a,ha,rfl,dst,?_⟩
  intro x hx ch deliver
  exact Option.some.inj (((received_edge h hk hr).mpr ⟨hx,ch,deliver⟩).symm.trans recv)

theorem terminal_receipt (h : p.valid = true) (hk : k < p.rings.length) (hr : r < p.ranks)
    (active : 1 < p.ranks) (last : sent p k r = none) :
    ∃ a ∈ edges p, received p k r = some a ∧ a.target p = r ∧ a.step = p.ranks - 1 := by
  have order := ring_perm h hk
  have stop := (sent_none h hk hr).mp last
  have halt : successor (p.ring k) p.ranks r = p.root := by
    rw [stop,successor_predecessor order (root_lt h)]
  have count := (terminal_iff order (root_lt h) hr).mp halt
  have nonroot : r ≠ p.root := by
    intro same
    rw [(distance_zero order (root_lt h) hr).mpr same] at count
    omega
  obtain ⟨a,ha,ch,dst,_⟩ := each_receipt h hk hr nonroot
  have recv := (received_edge h hk hr).mpr ⟨ha,ch,dst⟩
  have step := target_distance h ha
  rw [ch,dst] at step
  exact ⟨a,ha,recv,dst,by omega⟩

/-- The reached ranks are exactly the prefix of the rotated ring. No
ordering between independent channels is needed for this invariant. -/
theorem source_prefix (order : ring.Perm (List.range n)) (rt : root < n)
    (hd : d < n) (hr : r < n) :
    source ring n root d r =
      if distance ring n root r ≤ d then some root else none := by
  induction d generalizing r with
  | zero => simp [source,distance_zero order rt hr]
  | succ d ih =>
    have prev : d < n := by omega
    have delivered := distance_atHop order rt hd
    have newRank : atHop ring n root (d + 1) ≠ root := by
      intro same
      rw [same,(distance_zero order rt rt).mpr rfl] at delivered
      omega
    rw [source]
    simp only [successor_atHop order rt,newRank,ne_eq,not_false_eq_true,true_and]
    by_cases arrived : r = atHop ring n root (d + 1)
    · rw [ite_eq_left arrived,ih prev (atHop_lt order rt d),distance_atHop order rt prev,
        arrived,delivered,ite_eq_left (Nat.le_refl _),ite_eq_left (Nat.le_refl _)]
    · have ne : distance ring n root r ≠ d + 1 := by
        intro next
        exact arrived ((atHop_distance order rt hr).symm.trans (congrArg (atHop ring n root) next))
      rw [ite_eq_right arrived,ih prev hr]
      split <;> split <;> first | rfl | omega

theorem relay (h : p.valid = true) (he : e ∈ edges p) :
    let s := source (p.ring e.channel) p.ranks p.root
    s (e.step - 1) e.rank = some p.root ∧
    s (e.step - 1) (e.target p) = none ∧ s e.step (e.target p) = some p.root := by
  obtain ⟨hk,hr,_⟩ := mem_edges.mp he
  obtain ⟨lo,hi⟩ := step_bounds h he
  have before : e.step - 1 < p.ranks := by omega
  have order := ring_perm h hk
  have rt := root_lt h
  have ht := target_lt h he
  dsimp only
  rw [source_prefix order rt before hr,source_prefix order rt before ht,
    source_prefix order rt hi ht,target_distance h he,step_eq he]
  simp

theorem result_eq (h : p.valid = true) (hk : k < p.rings.length) (hr : r < p.ranks) :
    result p k r = some p.root := by
  have bound := distance_lt (p.ring k) p.root hr
  have pos := ranks_pos h
  rw [result,source_prefix (ring_perm h hk) (root_lt h) (by omega) hr,ite_eq_left (by omega)]

/-! ## The collection of delivered stripes is exactly the byte string. -/

def containsByte (p : Profile) (k b : Nat) : Prop :=
  let interval := stripe p.total p.rings.length k
  k < p.rings.length ∧ interval.1 ≤ b ∧ b < interval.1 + interval.2

theorem stripe_order {j : Nat} (lt : k < j) (hj : j < p.rings.length) :
    let left := stripe p.total p.rings.length k
    let right := stripe p.total p.rings.length j
    left.1 + left.2 ≤ right.1 := by
  have ne : k + 1 ≠ p.rings.length := by omega
  simp only [stripe,ne,↓reduceIte]
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ lt

theorem stripe_unique {j : Nat} (left : containsByte p k b) (right : containsByte p j b) :
    k = j := by
  obtain ⟨hk,lo,hi⟩ := left
  obtain ⟨hj,low,high⟩ := right
  rcases Nat.lt_trichotomy k j with lt|eq|gt
  · exact False.elim (Nat.not_lt_of_le low (Nat.lt_of_lt_of_le hi (stripe_order lt hj)))
  · exact eq
  · exact False.elim (Nat.not_lt_of_le lo (Nat.lt_of_lt_of_le high (stripe_order gt hk)))

theorem stripe_exists (h : p.valid = true) (hb : b < p.total) : ∃ k, containsByte p k b := by
  let size := p.total / p.rings.length
  have hs : 0 < size := Nat.div_pos (limits h).2.2.2.2.1 (channels_pos h)
  have pos := channels_pos h
  by_cases front : b < (p.rings.length - 1) * size
  · have lt := (Nat.div_lt_iff_lt_mul hs).mpr front
    have eq := Nat.div_add_mod' b size
    have rem := Nat.mod_lt b hs
    refine ⟨b / size,by omega,?_⟩
    change b / size * size ≤ b ∧
      b < b / size * size + (if b / size + 1 = p.rings.length then _ else size)
    rw [ite_eq_right (by omega)]
    omega
  · refine ⟨p.rings.length - 1,by omega,?_⟩
    have low : (p.rings.length - 1) * (p.total / p.rings.length) ≤ b := Nat.le_of_not_gt front
    simp only [stripe,Nat.sub_add_cancel pos,↓reduceIte]
    omega

theorem all_bytes (h : p.valid = true) (hr : r < p.ranks) (hb : b < p.total) :
    ∃ k, containsByte p k b ∧ result p k r = some p.root ∧
      ∀ j, containsByte p j b → j = k := by
  obtain ⟨k,hk⟩ := stripe_exists h hb
  exact ⟨k,hk,result_eq h hk.1 hr,fun _ hj => stripe_unique hj hk⟩

end BroadcastSpec
