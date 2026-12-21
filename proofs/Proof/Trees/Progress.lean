import Proof.Trees.Guard

/-! Recover a tree group from its logged sends. Use the phase, channel, source
and cyclic step of the corresponding spec edge. The carrier and flow number
are separate observations. No ordering, uniqueness, or reduction coverage
is required of the log. -/

namespace TreeGuard

open LeanGuard.Days.Collective TreeSpec
open private TreeWitness.ids from Proof.Trees.Observe

variable {p : Profile} {rows : List Edge} {notify : Edge → Bool}

/-- A relay waits for its parent. A root broadcast waits at least for
the very child to which it sends. Thus neither can be a silent leaf. -/
theorem broadcast_gated (h : p.Valid) {e : Edge} (he : e ∈ edges p) (d : e.down = true) :
    e.waits p ≠ [] := by
  unfold Edge.waits
  split
  · have hc : e.child ∈ children p e.channel (e.source p) := by
      obtain ⟨_,lt,ne⟩ := mem_edges.mp he
      rw [mem_children]
      simp only [Edge.source, d, ↓reduceIte]
      exact ⟨lt, Ne.symm (mt (parent_eq_self h).mp ne), trivial⟩
    have hm := List.mem_map_of_mem (f := Edge.mk false e.channel) hc
    exact List.ne_nil_of_mem hm
  · simp

/-- Membership agrees on broadcasts. A reduction may be absent. -/
def Broadcasts (p : Profile) (rows : List Edge) : Prop :=
  ∀ e : Edge, e.down = true → (e ∈ rows ↔ e ∈ edges p)

theorem broadcasts_of_gated (h : p.Valid) (correct : rows ⊆ edges p)
    (logged : ∀ e ∈ edges p, e.waits p ≠ [] → e ∈ rows) : Broadcasts p rows :=
  fun e d => ⟨fun he => correct he, fun he => logged e he (broadcast_gated h he d)⟩

/-- A same-server carrier identifies precisely a non-head child in either
direction. Different heads name different servers by contiguity. -/
theorem same_server_iff {servers : List Nat} {c total : Nat}
    (ok : profile servers c total = some p) {e : Edge} (he : e ∈ edges p) :
    servers.getD (e.source p) 0 = servers.getD (e.target p) 0 ↔ e.child ∉ p.heads := by
  have h := profile_valid ok
  have shape : p.ranks = servers.length ∧ p.heads = headsOf servers ∧ contiguous servers = true := by
    unfold profile at ok
    dsimp only at ok
    split at ok
    · next cond =>
        cases ok
        exact ⟨rfl, rfl, (Bool.and_eq_true _ _).mp cond |>.1⟩
    · contradiction
  suffices servers.getD e.child 0 = servers.getD (parent p e.channel e.child) 0 ↔
      e.child ∉ p.heads by
    cases d : e.down <;> simp only [Edge.source, Edge.target, d, ↓reduceIte, Bool.false_eq_true]
    · exact this
    · rw [eq_comm]
      exact this
  constructor
  · intro eq head
    have nd : (p.heads.map fun r => servers.getD r 0).Nodup := by
      rw [shape.2.1]
      simpa [contiguous] using shape.2.2
    obtain ⟨i,hi,ci⟩ := List.getElem_of_mem head
    obtain ⟨j,hj,pj⟩ := List.getElem_of_mem (parent_head h e.channel head).1
    have same : i = j := nd.eq_of_getElem_eq (by simpa using hi) (by simpa using hj)
      (by rw [List.getElem_map, List.getElem_map, ci, pj, eq])
    subst j
    exact (mem_edges.mp he).2.2 ((parent_eq_self h).mp (pj.symm.trans ci))
  · intro inside
    rw [(parent_chain h e.channel inside).2]
    have lt := (mem_edges.mp he).2.1
    rw [shape.1] at lt
    rw [shape.2.1] at inside
    simp [headsOf, lt] at inside
    simp only [List.getD_eq_getElem?_getD, getElem?_pos servers e.child lt, inside.2]

/-- The carrier observation needed to reconstruct node boundaries. -/
def LocalNotices (p : Profile) (rows : List Edge) (notify : Edge → Bool) : Prop :=
  ∀ e ∈ rows, e.down = true → e.channel = 0 → (notify e = true ↔ e.child ∉ p.heads)

theorem Broadcasts.local_notices (b : Broadcasts p rows) {servers : List Nat} {c total : Nat}
    (ok : profile servers c total = some p) :
    LocalNotices p rows (fun e => servers.getD (e.source p) 0 == servers.getD (e.target p) 0) :=
  fun e he d _ => beq_iff_eq.trans (same_server_iff ok ((b e d).mp he))

/-- Exactly the updates to the start mask in checkTreeGroup. -/
def notices (rows : List Edge) (notify : Edge → Bool) : List Edge :=
  rows.filter fun e => e.down && e.channel == 0 && notify e

def dst (p : Profile) (e : Edge) : Nat := (e.source p + e.step p) % p.ranks

theorem Broadcasts.notice_iff (b : Broadcasts p rows) (h : p.Valid)
    (kind : LocalNotices p rows notify) (e : Edge) :
    e ∈ notices rows notify ↔ e ∈ edges p ∧ e.down = true ∧ e.channel = 0 ∧
      dst p e ∉ p.heads ∧ dst p e = e.source p + 1 := by
  have target (he : e ∈ edges p) (d : e.down = true) : dst p e = e.child := by
    simpa [dst, Edge.target, d] using (step_bounds h he).2.2
  simp only [notices, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hr, ⟨hd,hk⟩, hn⟩
    have he := (b e hd).mp hr
    have localRank := (kind e hr hd hk).mp hn
    obtain ⟨pos,hp⟩ := parent_chain h e.channel localRank
    refine ⟨he, hd, hk, by rwa [target he hd], ?_⟩
    rw [target he hd, Edge.source, ite_eq_left hd, hp]
    omega
  · rintro ⟨he,hd,hk,hn,_⟩
    have hr := (b e hd).mpr he
    exact ⟨hr, ⟨hd,hk⟩, (kind e hr hd hk).mpr (by rwa [target he hd] at hn)⟩

theorem Broadcasts.destinations (b : Broadcasts p rows) (h : p.Valid) (c : 0 < p.channels)
    (kind : LocalNotices p rows notify) (r : Nat) :
    r ∈ (notices rows notify).map (dst p) ↔ r < p.ranks ∧ r ∉ p.heads := by
  constructor
  · intro hr
    obtain ⟨e,hn,rfl⟩ := List.mem_map.mp hr
    obtain ⟨_,_,_,no,_⟩ := (b.notice_iff h kind _).mp hn
    exact ⟨Nat.mod_lt _ (Nat.zero_lt_of_lt (root_lt h 0)), no⟩
  · rintro ⟨lt,no⟩
    let e : Edge := ⟨true,0,r⟩
    have he : e ∈ edges p :=
      mem_edges.mpr ⟨c,lt, fun eq => no ((show r = root p 0 from eq) ▸ root_mem h 0)⟩
    have eq : dst p e = r := (step_bounds h he).2.2
    have hr := (b e rfl).mpr he
    refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hr, ?_⟩, eq⟩
    simp [show notify e = true from (kind e hr rfl rfl).mpr no, e]

def starts (n : Nat) (rs : List Nat) : Array Bool :=
  rs.foldl (fun mask r => mask.set! r false) (Array.replicate n true)

private theorem cleared (xs : List Nat) (a : Array Bool) :
    let b := xs.foldl (fun mask r => mask.set! r false) a
    b.size = a.size ∧ ∀ i < a.size, (b[i]! = true ↔ a[i]! = true ∧ i ∉ xs) := by
  induction xs generalizing a with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨sz,atIndex⟩ := ih (a.set! j false)
    simp only [List.foldl_cons, sz, Array.size_set!, true_and]
    intro i hi
    rw [atIndex i (by simpa using hi), List.mem_cons, not_or]
    suffices (a.set! j false)[i]! = true ↔ a[i]! = true ∧ i ≠ j by
      rw [this, and_assoc]
    rw [Array.set!_eq_setIfInBounds]
    unfold Array.setIfInBounds
    split
    · rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_set, getElem!_pos a i hi]
      by_cases eq : i = j
      · simp [eq]
      · rw [ite_eq_right (Ne.symm eq)]
        simp [eq]
    · have ne : i ≠ j := by omega
      simp [ne]

/-- The actual array updates recover precisely the sorted head list. -/
theorem Broadcasts.mask (b : Broadcasts p rows) (h : p.Valid) (c : 0 < p.channels)
    (kind : LocalNotices p rows notify) :
    let a := starts p.ranks ((notices rows notify).map (dst p))
    a.size = p.ranks ∧ (List.range a.size).filter (fun i => a[i]!) = p.heads := by
  let rs := (notices rows notify).map (dst p)
  obtain ⟨size, test⟩ := cleared rs (Array.replicate p.ranks true)
  rw [Array.size_replicate] at size
  refine ⟨size, ?_⟩
  dsimp only [starts]
  rw [size]
  have asc := List.pairwise_lt_range.filter
    (fun i => (starts p.ranks rs)[i]!) (l := List.range p.ranks)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => (Nat.lt_asymm lt gt).elim)
    asc h.sorted ((List.perm_ext_iff_of_nodup (asc.imp Nat.ne_of_lt) h.nodup).mpr ?_)
  intro i
  rw [List.mem_filter, List.mem_range]
  by_cases hi : i < p.ranks
  · have yes := test i (by simpa using hi)
    rw [getElem!_pos (Array.replicate p.ranks true) i (by simpa using hi),
        Array.getElem_replicate, b.destinations h c kind] at yes
    simpa [starts,hi] using yes
  · exact ⟨fun v => (hi v.1).elim, fun v => (hi (h.bounded _ v)).elim⟩

private theorem split_phases {xs : List Edge}
    (ord : xs.Pairwise fun a b => a.down = true → b.down = true) :
    xs = (xs.filter fun e => !e.down) ++ xs.filter (·.down) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    cases d : e.down with
    | false => simpa [d] using congrArg (List.cons e) (ih tail)
    | true =>
      have yes : es.filter (·.down) = es := List.filter_eq_self.mpr fun x hx => head x hx d
      have no : (es.filter fun x => !x.down) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by simp [head x hx d]
      simp [d, yes, no]

/-- Sorting places every reduction in the first half. The two directions
have the same cardinality because each non-root contributes one of each. -/
theorem Agrees.halves {t : Tree.Layout} (a : Agrees p t) (h : p.Valid) :
    let xs := TreeWitness.sorted p
    let up := xs.filter fun e => !e.down
    let down := xs.filter (·.down)
    xs = up ++ down ∧ up.length = (p.ranks - 1) * p.channels ∧ down.length = up.length := by
  have before := (a.order h).2
  rw [a.observer_order h, List.pairwise_map] at before
  have phases := split_phases (xs := TreeWitness.sorted p) (before.imp (by
    intro e f earlier hd
    cases d : f.down <;> simp [Earlier, wire, hd, d] at earlier ⊢))
  have perm : (TreeWitness.sorted p).Perm (edges p) := List.mergeSort_perm _ _
  have eq : ((TreeWitness.sorted p).filter (·.down)).length =
      ((TreeWitness.sorted p).filter fun e => !e.down).length := by
    rw [(perm.filter _).length_eq, (perm.filter _).length_eq]
    simp [edges, List.filter_flatMap, List.length_flatMap]
  have len := congrArg List.length phases
  rw [List.length_append, perm.length_eq, edges_length h, Nat.mul_assoc] at len
  exact ⟨phases, by omega, eq⟩

/-- The first broadcast in the log is the minimum observed downward ID,
independently of arrival order. -/
def firstDown (rows : List Edge) (flow : Edge → Nat) : Nat :=
  (rows.filter (·.down)).foldl (fun m e => min m (flow e)) (maxU64 + 1)

private theorem lower (xs : List Edge) (flow : Edge → Nat) (m x : Nat) :
    x ≤ xs.foldl (fun n e => min n (flow e)) m ↔ x ≤ m ∧ ∀ e ∈ xs, x ≤ flow e := by
  induction xs generalizing m with
  | nil => simp
  | cons e es ih => simp [ih, Nat.le_min, and_assoc]

variable {t : Tree.Layout} {base : Nat} {flow : Edge → Nat}

/-- The number of observed sends bounds the allocation. Complete coverage of
the broadcasts recovers the exact flow interval even if leaves are silent. -/
theorem Broadcasts.first (b : Broadcasts p rows) (a : Agrees p t) (h : p.Valid)
    (n : 2 ≤ p.ranks) (c : 0 < p.channels) (room : base + (edges p).length ≤ maxU64 + 1)
    (ids : ∀ e ∈ rows, e.down = true → flow e = base + (TreeWitness.sorted p).idxOf e) :
    (p.ranks - 1) * p.channels ≤ rows.length ∧
    firstDown rows flow = base + (p.ranks - 1) * p.channels := by
  let xs := TreeWitness.sorted p
  let up := xs.filter fun e => !e.down
  let down := xs.filter (·.down)
  obtain ⟨phases, len, eq⟩ := a.halves h
  have perm : xs.Perm (edges p) := List.mergeSort_perm _ _
  have subset : down ⊆ rows.filter (·.down) := by
    intro e he
    obtain ⟨mem,d⟩ := List.mem_filter.mp he
    exact List.mem_filter.mpr ⟨(b e d).mpr (perm.mem_iff.mp mem),d⟩
  have nodup : down.Nodup :=
    List.Pairwise.filter _ (perm.nodup_iff.mpr (edges_nodup p))
  have count := Nat.le_trans (nodup.length_le_of_subset subset) (List.length_filter_le _ _)
  have index (e : Edge) (he : e ∈ rows.filter (·.down)) :
      flow e = base + (down.idxOf e + up.length) := by
    obtain ⟨mem,d⟩ := List.mem_filter.mp he
    have no : e ∉ up := by simp [up, d]
    rw [ids e mem d, phases, List.idxOf_append, ite_eq_right no]
  change up.length = _ at len
  change down.length = up.length at eq
  refine ⟨by omega, Nat.le_antisymm ?_ ?_⟩
  · have pos : 0 < down.length := by
      rw [eq, len]
      exact Nat.mul_pos (by omega) c
    have hit := subset (List.getElem_mem (l := down) (n := 0) pos)
    have bound := ((lower (rows.filter (·.down)) flow _ (firstDown rows flow)).mp
      (Nat.le_refl _)).2 _ hit
    rw [index _ hit, nodup.idxOf_getElem 0 pos, Nat.zero_add, len] at bound
    exact bound
  · apply (lower _ _ _ _).mpr
    constructor
    · rw [edges_length h, Nat.mul_assoc] at room
      omega
    · intro e he
      rw [index e he, len]
      omega

/-- Recover rank tables and internal wait IDs with the same arithmetic as
checkTreeGroup. Only the broadcast rows need correct IDs. The carrier is
needed only for channel zero and only through its notify bit. -/
theorem Broadcasts.reconstruct (b : Broadcasts p rows) (h : p.Valid) (fits : p.fits = true)
    (room : base + (edges p).length ≤ maxU64 + 1)
    (kind : LocalNotices p rows notify)
    (ids : ∀ e ∈ rows, e.down = true → flow e = base + (TreeWitness.sorted p).idxOf e) :
    let half := (edges p).length / 2
    let first := firstDown rows flow
    let offset := first - half
    let heads := starts p.ranks ((notices rows notify).map (dst p))
    let tree := Tree.build heads (half / (p.ranks - 1))
    half ≤ rows.length ∧ half ≤ first ∧ first + half ≤ maxU64 + 1 ∧ offset = base ∧
    Agrees p tree ∧ ∀ e ∈ edges p,
      ((tree.waits (wire p e)).2.map fun w => offset + (tree.order p.ranks).toList.idxOf w).mergeSort =
        TreeWitness.ids p base (e.waits p) := by
  simp only [Profile.fits, Bool.and_eq_true, decide_eq_true_eq] at fits
  have n : 2 ≤ p.ranks := by omega
  have c : 0 < p.channels := by omega
  obtain ⟨size, marks⟩ := b.mask h c kind
  have a := build_refines _ size marks
  obtain ⟨count, first⟩ := b.first a h n c room ids
  rw [edges_length h, Nat.mul_assoc] at room
  dsimp only
  rw [edges_length h, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_div_cancel_left p.channels (by omega : 0 < p.ranks - 1), first, Nat.add_sub_cancel]
  exact ⟨count, by omega, by omega, rfl, a, fun _ he => a.wait_ids h he base⟩

end TreeGuard
