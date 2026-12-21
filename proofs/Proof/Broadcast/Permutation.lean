import Proof.Broadcast.Volume

/-!
# Recovering a broadcast channel from its senders

The position index visits senders in rank order. A single running value
tracks the first rank skipped. Hop numbers, checked independently for
duplicates, put the senders in transmission order. Appending the omitted
rank recovers the recipient of the last transfer, even if this rank never
sends on any other channel. No original channel table is required.
-/

namespace BroadcastSpec

variable {i j k n r root m t : Nat} {xs : List Nat} {es : List Edge} {e f : Edge} {p : Profile}

theorem full_list {α : Type} {xs ys : List α} (nx : xs.Nodup) (ny : ys.Nodup)
    (inc : xs ⊆ ys) (len : xs.length = ys.length) : xs.Perm ys := by
  classical
  apply (List.perm_ext_iff_of_nodup nx ny).mpr
  intro a
  refine ⟨fun ha => inc ha,fun ha => ?_⟩
  apply Decidable.byContradiction
  intro absent
  have longer := (List.nodup_cons.mpr ⟨absent,nx⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨ha,inc⟩)
  rw [List.length_cons] at longer
  omega

def skipRank (hole i : Nat) : Nat := if i < hole then i else i+1

/-- A partial scan of `i` ranks has read all ranks through `i`
except one. A gap still at `i` means no omission has occurred yet. -/
structure Prefix (xs : List Nat) (hole : Nat) : Prop where
  bound : hole ≤ xs.length
  ranks : ∀ j (hj : j < xs.length), xs[j] = skipRank hole j

def gap (i hole rank : Nat) : Option Nat :=
  if rank = i ∧ hole = i then some (i+1)
  else if rank = i+1 then some hole
  else none

theorem gap_iff (hi : m ≤ i) :
    gap i m r = some t ↔ t ≤ i + 1 ∧ m = min t i ∧ r = skipRank t i := by
  unfold gap skipRank
  by_cases same : r = i ∧ m = i
  · rw [ite_eq_left same,Option.some.injEq]
    by_cases lt : i < t
    · rw [ite_eq_left lt,Nat.min_eq_right (by omega)]; omega
    · rw [ite_eq_right lt,Nat.min_eq_left (by omega)]; omega
  · rw [ite_eq_right same]
    by_cases next : r = i+1
    · rw [ite_eq_left next,Option.some.injEq]
      by_cases lt : i < t
      · rw [ite_eq_left lt,Nat.min_eq_right (by omega)]; omega
      · rw [ite_eq_right lt,Nat.min_eq_left (by omega)]; omega
    · rw [ite_eq_right next]
      simp only [reduceCtorEq,false_iff]
      by_cases lt : i < t
      · rw [ite_eq_left lt,Nat.min_eq_right (by omega)]; omega
      · rw [ite_eq_right lt,Nat.min_eq_left (by omega)]; omega

theorem empty_prefix : Prefix [] 0 := ⟨Nat.le_refl _,by simp⟩

theorem extend_prefix (h : Prefix xs m) (next : gap xs.length m r = some t) :
    Prefix (xs ++ [r]) t := by
  obtain ⟨limit,prev,out⟩ := (gap_iff h.bound).mp next
  constructor
  · simpa using limit
  intro j hj
  by_cases lt : j < xs.length
  · rw [List.getElem_append_left lt,h.ranks _ lt,prev]
    simp [skipRank,Nat.lt_min,lt]
  · have atEnd : j = xs.length := by simp at hj; omega
    subst j
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using out

theorem shorten_prefix (h : Prefix (xs ++ [r]) t) :
    Prefix xs (min t xs.length) ∧ gap xs.length (min t xs.length) r = some t := by
  have size := h.bound
  simp only [List.length_append,List.length_cons,List.length_nil] at size
  constructor
  · refine ⟨Nat.min_le_right _ _,?_⟩
    intro j hj
    have eq := h.ranks j (by simp; omega)
    rw [List.getElem_append_left hj] at eq
    simpa [skipRank,Nat.lt_min,hj] using eq
  · have eq := h.ranks xs.length (by simp)
    rw [List.getElem_append_right (Nat.le_refl _)] at eq
    exact (gap_iff (Nat.min_le_right _ _)).mpr ⟨size,rfl,by simpa using eq⟩

theorem Prefix.unique (left : Prefix xs m) (right : Prefix xs t) : m = t := by
  have hm := left.bound
  have ht := right.bound
  rcases Nat.lt_trichotomy m t with less|same|more
  · have i : m < xs.length := by omega
    have eq := (left.ranks m i).symm.trans (right.ranks m i)
    simp [skipRank,less] at eq
  · exact same
  · have i : t < xs.length := by omega
    have eq := (right.ranks t i).symm.trans (left.ranks t i)
    simp [skipRank,more] at eq

theorem Prefix.sorted (h : Prefix xs t) : xs.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  rw [h.ranks _ hi,h.ranks _ hj]
  unfold skipRank
  split <;> split <;> omega

theorem Prefix.complete (h : Prefix xs t) :
    (xs ++ [t]).Perm (List.range (xs.length + 1)) := by
  have sender (a : Nat) (mem : a ∈ xs) : a < xs.length + 1 ∧ a ≠ t := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    rw [h.ranks _ hi,skipRank]
    split <;> omega
  have unique : (xs ++ [t]).Nodup := by
    apply (List.perm_append_singleton t xs).nodup_iff.mpr
    exact List.nodup_cons.mpr ⟨fun mem => (sender _ mem).2 rfl,
      h.sorted.imp (fun lt => Nat.ne_of_lt lt)⟩
  apply full_list unique List.nodup_range _ (by simp)
  intro a ha
  rw [List.mem_range]
  rcases List.mem_append.mp ha with mem | mem
  · exact (sender a mem).1
  · rw [List.mem_singleton.mp mem]
    exact Nat.lt_succ_of_le h.bound

theorem prefix_iff : Prefix xs t ↔
    xs.Pairwise (· < ·) ∧ (xs ++ [t]).Perm (List.range (xs.length+1)) := by
  refine ⟨fun h => ⟨h.sorted,h.complete⟩,?_⟩
  rintro ⟨sorted,complete⟩
  have limit := List.mem_range.mp (complete.mem_iff.mp (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  let ys := (List.range xs.length).map (skipRank t)
  have len : ys.length = xs.length := by simp [ys]
  have canonical : Prefix ys t := by
    refine ⟨by omega,?_⟩
    intro j hj
    simp [ys]
  have same := canonical.complete
  rw [len] at same
  have perm : xs.Perm ys := (List.perm_append_right_iff [t]).mp (complete.trans same.symm)
  have eq : xs = ys := List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => by omega)
    sorted canonical.sorted perm
  exact eq.symm ▸ canonical

/-- A successful indexed scan, retaining only facts checked in one channel.
The positions and number of rows are supplied by the common table. -/
structure Path (n k root terminal : Nat) (xs : List Edge) : Prop where
  active : 1 < n
  count : xs.length = n - 1
  ranks : Prefix (xs.map Edge.rank) terminal
  steps : (xs.map Edge.step).Nodup
  fields : ∀ e ∈ xs, e.channel = k ∧ 0 < e.step ∧ e.step < n ∧ (e.step = 1 → e.rank = root)

theorem Path.hops (path : Path n k root t es) :
    (es.map Edge.step).Perm ((List.range (n-1)).map Nat.succ) := by
  have distinct : ((List.range (n-1)).map Nat.succ).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (List.nodup_range (n := n - 1)).imp (fun ne eq => ne (Nat.succ.inj eq))
  apply full_list path.steps distinct _ (by simp [path.count])
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨_,lo,high,_⟩ := path.fields x hx
  exact List.mem_map.mpr ⟨x.step-1,List.mem_range.mpr (by omega),by omega⟩

theorem Path.exists_sender (path : Path n k root t es) (lo : 0 < i) (hi : i < n) :
    ∃ x ∈ es, x.step = i := by
  apply List.mem_map.mp
  apply path.hops.mem_iff.mpr
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩

theorem Path.unique (path : Path n k root t es) (he : e ∈ es) (hf : f ∈ es)
    (eq : e.step = f.step) : e = f := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hf
  have ne := List.pairwise_map.mp path.steps
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · exact False.elim ((ne.rel_getElem_of_lt hi hj lt) eq)
  · subst j; rfl
  · exact False.elim ((ne.rel_getElem_of_lt hj hi gt) eq.symm)

/-- Read the sender at step `step` from the traversal. Used only as an
inverse in the proof. The executable importer does not search for it. -/
def senderAt (xs : List Edge) (step : Nat) : Nat :=
  ((xs.find? (fun x => x.step == step)).map Edge.rank).getD 0

theorem Path.sender (path : Path n k root t es) (he : e ∈ es) :
    senderAt es e.step = e.rank := by
  unfold senderAt
  cases eq : es.find? (fun x => x.step == e.step) with
  | none => exact False.elim ((List.find?_eq_none.mp eq) _ he (by simp))
  | some x =>
    have sameStep := List.find?_some eq
    have same := path.unique (List.mem_of_find?_eq_some eq) he (beq_iff_eq.mp sameStep)
    rw [same]; rfl

/-- The root-first representative of this channel. All rotations have
identical steps and endpoints. -/
def reconstructed (n t : Nat) (es : List Edge) :=
  ((List.range (n - 1)).map fun j => senderAt es (j+1)) ++ [t]

theorem Path.order (path : Path n k root t es) :
    (reconstructed n t es).Perm (List.range n) := by
  have senders := path.ranks.complete
  have active := path.active
  rw [List.length_map,path.count,Nat.sub_add_cancel (by omega : 1 ≤ n)] at senders
  have ranks : (es.map Edge.step).map (senderAt es) = es.map Edge.rank := by
    rw [List.map_map]
    exact List.map_congr_left fun _ hx => path.sender hx
  have perm := path.hops.symm.map (senderAt es)
  rw [List.map_map,ranks] at perm
  exact (perm.append_right [t]).trans senders

theorem Path.at_step (path : Path n k root t es) (he : e ∈ es) :
    (reconstructed n t es).getD (e.step - 1) (e.step - 1) = e.rank := by
  obtain ⟨_,lo,hi,_⟩ := path.fields e he
  have lt : e.step - 1 < n - 1 := by omega
  rw [reconstructed,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp; omega),
    Option.getD_some,List.getElem_append_left (by simp; omega),List.getElem_map,List.getElem_range,
    Nat.sub_add_cancel lo,path.sender he]

theorem Path.root_index (path : Path n k root t es) :
    (reconstructed n t es).idxOf root = 0 ∧ root < n := by
  obtain ⟨x,hx,one⟩ := path.exists_sender (Nat.zero_lt_succ 0) path.active
  have eq := path.at_step hx
  rw [one,(path.fields x hx).2.2.2 one] at eq
  change (reconstructed n t es).getD 0 0 = root at eq
  have pos := Nat.lt_trans (Nat.zero_lt_succ 0) path.active
  rw [← eq]
  exact ⟨index_rank path.order pos,rank_lt path.order pos⟩

theorem Path.final (path : Path n k root t es) :
    predecessor (reconstructed n t es) n root = t := by
  have active := path.active
  rw [predecessor,path.root_index.1,Nat.zero_add,Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  have len := ring_length path.order
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega),Option.getD_some]
  simp [reconstructed,List.getElem_append_right]

theorem Path.source (path : Path n k root t es) (he : e ∈ es) :
    atHop (reconstructed n t es) n root (e.step - 1) = e.rank := by
  have bound := (path.fields e he).2.2.1
  rw [atHop,path.root_index.1,Nat.zero_add,Nat.mod_eq_of_lt (by omega : e.step - 1 < n)]
  exact path.at_step he

theorem Path.edge (path : Path p.ranks k p.root t es) (h : p.valid = true)
    (hk : k < p.rings.length) (ring : p.ring k = reconstructed p.ranks t es)
    (he : e ∈ es) : e ∈ edges p := by
  obtain ⟨ch,lo,hi,_⟩ := path.fields e he
  have mem := hop_mem h hk (show e.step - 1 + 1 < p.ranks by omega)
  rw [ring,path.source he,Nat.sub_add_cancel lo,← ch] at mem
  exact mem

theorem Path.cover (path : Path p.ranks k p.root t es) (h : p.valid = true)
    (hk : k < p.rings.length) (ring : p.ring k = reconstructed p.ranks t es) :
    es.Perm (channelRows p k) := by
  have distinct : es.Nodup := by
    apply (List.pairwise_map.mp path.steps).imp
    exact fun ne eq => ne (congrArg Edge.step eq)
  have sub : es ⊆ channelRows p k := by
    intro x hx
    obtain ⟨_,hr,hs⟩ := mem_edges.mp (path.edge h hk ring hx)
    have channel := (path.fields x hx).1
    rw [channel] at hs
    exact mem_channelRows.mpr ⟨channel,hr,hs⟩
  have all : (channelRows p k).Nodup := by
    apply List.pairwise_filterMap.mpr
    apply List.nodup_range.imp
    intro i j ne a ha b hb eq
    rw [(sent_iff.mp ha).2,(sent_iff.mp hb).2] at eq
    exact ne (congrArg Edge.rank eq)
  exact full_list distinct all sub (path.count.trans (channel_length h hk).symm)

private theorem channel_sorted (p : Profile) (k : Nat) :
    ((channelRows p k).map Edge.rank).Pairwise (· < ·) := by
  rw [List.pairwise_map,channelRows,List.pairwise_filterMap]
  have rising : (List.range p.ranks).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    simpa only [List.getElem_range] using lt
  apply rising.imp
  intro i j lt a ha b hb
  rw [(sent_iff.mp ha).2,(sent_iff.mp hb).2]
  exact lt

theorem channel_path (h : p.valid = true) (active : 1 < p.ranks) (hk : k < p.rings.length) :
    Path p.ranks k p.root (predecessor (p.ring k) p.ranks p.root) (channelRows p k) := by
  let terminal := predecessor (p.ring k) p.ranks p.root
  have last : terminal < p.ranks := predecessor_lt (ring_perm h hk) (root_lt h)
  have sorted := channel_sorted p k
  have mem (a : Edge) (ha : a ∈ channelRows p k) : a ∈ edges p :=
    List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,ha⟩
  refine ⟨active,channel_length h hk,?_,?_,?_⟩
  · apply prefix_iff.mpr
    refine ⟨sorted,?_⟩
    rw [List.length_map,channel_length h hk,Nat.sub_add_cancel (by omega : 1 ≤ p.ranks)]
    have noLast : terminal ∉ (channelRows p k).map Edge.rank := by
      intro bad
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp bad
      have hs := (mem_channelRows.mp ha).2.2
      rw [eq,(sent_none h hk last).mpr rfl] at hs
      contradiction
    have distinct := List.nodup_cons.mpr ⟨noLast,sorted.imp (fun lt => Nat.ne_of_lt lt)⟩
    apply full_list ((List.perm_append_singleton _ _).nodup_iff.mpr distinct) List.nodup_range
    · intro r present
      apply List.mem_range.mpr
      rcases List.mem_append.mp present with someRank | final
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp someRank
        exact (mem_channelRows.mp ha).2.1
      · rw [List.mem_singleton.mp final]; exact last
    · simp [channel_length h hk,Nat.sub_add_cancel (by omega : 1 ≤ p.ranks)]
  · rw [List.Nodup,List.pairwise_map]
    apply (List.pairwise_map.mp sorted).imp_of_mem
    intro a b ha hb lt eq
    have same := unique_step h (mem a ha) (mem b hb)
      ((mem_channelRows.mp ha).1.trans (mem_channelRows.mp hb).1.symm) eq
    exact Nat.ne_of_lt lt (congrArg Edge.rank same)
  · intro a ha
    obtain ⟨ch,hr,hs⟩ := mem_channelRows.mp ha
    have edge := mem a ha
    refine ⟨ch,(step_bounds h edge).1,(step_bounds h edge).2,?_⟩
    intro one
    rw [step_eq edge,ch] at one
    exact (distance_zero (ring_perm h hk) (root_lt h) hr).mp (by omega)

theorem Path.ordered (path : Path p.ranks k p.root t es) (h : p.valid = true)
    (hk : k < p.rings.length) (ring : p.ring k = reconstructed p.ranks t es) :
    es = channelRows p k := by
  apply List.Perm.eq_of_pairwise _ (List.pairwise_map.mp path.ranks.sorted)
    (List.pairwise_map.mp (channel_sorted p k)) (path.cover h hk ring)
  intro x y _ _ xy yx
  exact False.elim (Nat.lt_asymm xy yx)

theorem last_target (h : p.valid = true) (he : e ∈ edges p) (last : e.step = p.ranks - 1) :
    e.target p = predecessor (p.ring e.channel) p.ranks p.root := by
  rw [← target_atHop h he,last]; rfl

end BroadcastSpec
