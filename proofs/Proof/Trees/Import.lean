import Proof.Trees.Validation
import Proof.Recursive.Layout
import Proof.Hierarchy.Final

/-!
# Import validation of a tree schedule

The common image pass supplies distinct position keys, an injective host
table, directed predecessor endpoints, and rank/step bounds. A partition
summary counts the rows at each channel. The tree-specific checks below
use that index to recover both branch tables, check each endpoint and
stripe, and recognize exactly the required internal and exit receipts.
-/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustTrees TreeSpec

variable {p : Profile} {e f : Edge} {r i k : Nat}

/-! ## Distinct indices and exact cardinalities -/

private theorem full_iff {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hs : xs ⊆ ys) :
    xs.length = ys.length ↔ xs.Perm ys := by
  constructor
  · intro hl
    apply (List.perm_ext_iff_of_nodup hx hy).mpr
    intro x
    refine ⟨fun h => hs h, fun h => ?_⟩
    by_contra hn
    have hu := List.nodup_cons.mpr ⟨hn, hx⟩
    have := hu.length_le_of_subset (List.cons_subset.mpr ⟨h, hs⟩)
    rw [List.length_cons] at this
    omega
  · exact fun h => h.length_eq

/-- The count in a valid partition, together with valid and unique
positions, excludes omitted messages on either tree. -/
theorem edge_cover (hv : p.Valid) (rows : List Edge) (hu : rows.Nodup)
    (hs : rows ⊆ edges p) :
    rows.length = 2 * (p.ranks-1) * p.channels ↔ rows.Perm (edges p) := by
  rw [← edges_length hv]
  exact full_iff hu (edges_nodup p) hs

/-- An internal receipt must deliver to the source of this send on the
same stripe. The demanded phase distinguishes a relay from the fan-in
at a reduction send or a root broadcast. -/
theorem waits_iff_delivery (hv : p.Valid) (he : e ∈ edges p) (hf : f ∈ edges p) :
    f ∈ e.waits p ↔
      f.target p = e.source p ∧ f.channel = e.channel ∧ f.down = !e.entry p := by
  constructor
  · intro hw
    obtain ⟨_, hk, ht, _⟩ := waits_decrease hv he hw
    refine ⟨ht, hk, ?_⟩
    cases hg : e.entry p
    · simp [Edge.waits, hg] at hw
      rw [hw]; rfl
    · rw [Edge.waits, ite_eq_left hg] at hw
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
      rfl
  · rintro ⟨ht, hk, hd⟩
    cases f with
    | mk down channel child =>
      change channel = e.channel at hk
      change down = _ at hd
      subst channel down
      cases hg : e.entry p
      · simp [Edge.target, hg] at ht
        simp [Edge.waits, hg, ht]
      · simp [hg, Edge.target] at ht
        have hne := (endpoints hv hf).2.2
        simp [hg, Edge.target, Edge.source] at hne
        have hc : child ∈ children p e.channel (e.source p) :=
          mem_children.mpr ⟨(mem_edges.mp hf).2.1, by rw [← ht]; exact hne, ht⟩
        exact by simp [Edge.waits, hg, hc]

theorem unique_waits (p : Profile) (e : Edge) : (e.waits p).Nodup := by
  unfold Edge.waits
  split
  · have h : (children p e.channel (e.source p)).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    exact List.Nodup.map (fun _ _ he => (Edge.mk.inj he).2.2) (h.imp Nat.ne_of_lt)
  · simp

theorem wait_cover (hv : p.Valid) (he : e ∈ edges p) (inputs : List Edge)
    (hu : inputs.Nodup) (hs : inputs ⊆ edges p)
    (ht : ∀ f ∈ inputs, f.target p = e.source p ∧ f.channel = e.channel ∧ f.down = !e.entry p) :
    inputs.length = (e.waits p).length ↔ inputs.Perm (e.waits p) :=
  full_iff hu (unique_waits p e) fun _ h => (waits_iff_delivery hv he (hs h)).mpr (ht _ h)

/-- Local ACKs are tagged false. Deliveries are tagged true. -/
def exitRefs (p : Profile) (r : Nat) : List (Bool × Edge) :=
  (sent p r).map (false, ·) ++ (received p r).map (true, ·)

private def reverseEdge (e : Edge) : Edge := ⟨true, e.channel, e.child⟩

private theorem exit_duality (p : Profile) (r : Nat) :
    (((sent p r).filter fun e => !e.down).map reverseEdge).Perm (received p r) := by
  have hu : ((sent p r).filter fun e => !e.down).Nodup :=
    ((edges_nodup p).filter _).filter _
  have hm : (((sent p r).filter fun e => !e.down).map reverseEdge).Nodup := by
    apply List.Nodup.map_on _ hu
    rintro ⟨d,k,i⟩ ha ⟨d',k',i'⟩ hb he
    simp only [reverseEdge, Edge.mk.injEq] at he
    have h := (List.mem_filter.mp ha).2
    have h' := (List.mem_filter.mp hb).2
    simp at h h'
    simp [h, h', he.2.1, he.2.2]
  apply (List.perm_ext_iff_of_nodup hm ((edges_nodup p).filter _)).mpr
  intro f
  constructor
  · intro h
    obtain ⟨⟨d,k,i⟩, hf, rfl⟩ := List.mem_map.mp h
    obtain ⟨hs, hd⟩ := List.mem_filter.mp hf
    obtain ⟨he, hr⟩ := List.mem_filter.mp hs
    simp at hd
    simp [Edge.source, hd] at hr
    have hk := mem_edges.mp he
    exact mem_received.mpr ⟨mem_edges.mpr hk, rfl, hr⟩
  · intro h
    obtain ⟨he, hd, hr⟩ := mem_received.mp h
    have hk := mem_edges.mp he
    refine List.mem_map.mpr ⟨⟨false, f.channel, f.child⟩, ?_, ?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨mem_edges.mpr hk, beq_iff_eq.mpr hr⟩, rfl⟩
    · cases f; simp_all [reverseEdge]

private theorem weight_sum (rows : List Edge) :
    (rows.map fun e => if e.down then 1 else 2).sum =
      rows.length + (rows.filter fun e => !e.down).length := by
  induction rows with
  | nil => rfl
  | cons e es ih =>
    cases hd : e.down <;> simp [hd, ih] <;> omega

/-- Counting one for a send and one more for a reduction send counts
exactly the exit ACKs and reverse deliveries at the rank. -/
theorem exit_count (p : Profile) (r : Nat) :
    ((sent p r).map fun e => if e.down then 1 else 2).sum = (exitRefs p r).length := by
  have hl := (exit_duality p r).length_eq
  rw [List.length_map] at hl
  simp [exitRefs, weight_sum, hl]

private theorem unique_exit (p : Profile) (r : Nat) : (exitRefs p r).Nodup := by
  rw [exitRefs, List.nodup_append]
  refine ⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) ((edges_nodup p).filter _),
    List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) ((edges_nodup p).filter _), ?_⟩
  intro a ha b hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  simp

/-- Once per rank, a cross-group successor receives either full exit
coverage or a rejection. It cannot substitute an upward delivery. -/
theorem exit_cover (p : Profile) (r : Nat) (refs : List (Bool × Edge))
    (hu : refs.Nodup) (hs : refs ⊆ exitRefs p r) :
    refs.length = ((sent p r).map fun e => if e.down then 1 else 2).sum ↔
      refs.Perm (exitRefs p r) := by
  rw [exit_count]
  exact full_iff hu (unique_exit p r) hs

/-! ## Reconstructing the two tables from channel-zero notifications -/

/-- The stage index stores a bit at each rank with a channel-zero local
reduction. The unmarked ranks are the node heads in canonical order. -/
def inferred (mask : Slice Bool) (n : Nat) : List Nat :=
  (List.range n).filter fun r => mask.val[r]? == some false

private theorem mask_read (mask : Slice Bool) (i : U32) (hi : i.val < mask.val.length) :
    ∃ b, Slice.index_usize mask (UScalar.cast .Usize i) = ok b ∧ mask.val[i.val]? = some b := by
  have hb : (UScalar.cast .Usize i).val < mask.val.length := by
    rw [U32.cast_Usize_val_eq]; exact hi
  obtain ⟨b, hx, bv⟩ := success (Slice.index_usize_spec mask _ hb)
  exact ⟨b, hx, by rw [← U32.cast_Usize_val_eq i, List.getElem?_eq_getElem hb, bv]⟩

theorem inferred_mask (mask : Slice Bool) (hn : mask.val.length = p.ranks)
    (hh : inferred mask p.ranks = p.heads) (hr : r < p.ranks) :
    mask.val[r]? = some (decide (r ∉ p.heads)) := by
  have hb : r < mask.val.length := by omega
  rw [← hh, inferred]
  simp only [List.mem_filter, List.mem_range, hr, true_and, List.getElem?_eq_getElem hb]
  cases mask.val[r] <;> decide

theorem inferred_valid (mask : Slice Bool) (hh : inferred mask p.ranks = p.heads) :
    p.Valid ↔ 0 < p.ranks ∧ mask.val[0]? = some false := by
  have h0 : 0 ∈ p.heads ↔ 0 < p.ranks ∧ mask.val[0]? = some false := by
    rw [← hh, inferred]
    simp
  constructor
  · exact fun hv => h0.mp hv.zero
  · intro hz
    refine ⟨?_, h0.mpr hz, ?_⟩
    · rw [← hh]
      exact List.pairwise_lt_range.filter _
    · intro x hx
      rw [← hh] at hx
      exact List.mem_range.mp (List.mem_filter.mp hx).1

private theorem inferred_step (mask : Slice Bool) (i : Nat) (b : Bool)
    (hb : mask.val[i]? = some b) :
    inferred mask (i+1) = inferred mask i ++ (if b then [] else [i]) := by
  cases b <;> simp [inferred, List.range_succ, hb]

theorem local_link_refines (phase : image.CollectivePhase) (channel : U32) (notify : Bool) :
    ∃ b, validate.trees.local_link phase channel notify = ok b ∧
      (b = true ↔ notify = true ∧ phase = .Reduce ∧ channel.val = 0) := by
  cases notify <;> cases phase <;> simp [validate.trees.local_link, UScalar.eq_equiv]

private theorem infer_loop (n : U32) (mask : Slice Bool) (hl : mask.val.length = n.val)
    (heads : alloc.vec.Vec U32) (rank : U32) (hi : rank.val ≤ n.val)
    (hx : heads.val.map (·.val) = inferred mask rank.val) :
    ∃ out, validate.trees.infer_heads_loop n mask heads rank = ok out ∧
      out.val.map (·.val) = inferred mask n.val := by
  rw [validate.trees.infer_heads_loop.eq_def]
  by_cases ht : rank < n
  · have hr : rank.val < n.val := ht
    obtain ⟨b, hb, bv⟩ := mask_read mask rank (by omega)
    have hu : n.val ≤ U32.max := by scalar_tac
    obtain ⟨next, hn, nv⟩ := success (U32.add_spec (x := rank) (y := 1#u32) (by simp; omega))
    change next.val = rank.val + 1 at nv
    simp only [ite_eq_left ht, lift, bind_ok, hb, hn]
    cases b
    · have hlen : heads.val.length ≤ rank.val := by
        rw [← List.length_map (f := fun x : U32 => x.val), hx, inferred]
        exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
      have hm : mask.val.length ≤ Usize.max := mask.property
      obtain ⟨w, hw, wv⟩ := success (alloc.vec.Vec.push_spec heads rank (by omega))
      simp only [Bool.false_eq_true, ite_false, hw, bind_ok]
      exact infer_loop n mask hl w next (by omega)
        (by rw [nv, inferred_step mask _ _ bv, wv, List.map_append, hx]; rfl)
    · simp only [ite_true, bind_ok]
      exact infer_loop n mask hl heads next (by omega)
        (by rw [nv, inferred_step mask _ _ bv]; simpa using hx)
  · have : ¬ rank.val < n.val := ht
    rw [ite_eq_right ht]
    exact ⟨heads, rfl, by rw [hx, show rank.val = n.val by omega]⟩
termination_by n.val - rank.val
decreasing_by all_goals omega

/-- Both table passes use precisely the heads recovered from the indexed
notification flags. In particular a marked zero rank is rejected. -/
theorem inferred_pair_refines (n : U32) (mask : Slice Bool)
    (hr : n.val = p.ranks) (hl : mask.val.length = p.ranks)
    (hh : inferred mask p.ranks = p.heads) :
    ∃ heads, validate.trees.infer_heads n mask = ok heads ∧ heads.val.map (·.val) = p.heads ∧
      (¬ PairAdmissible p → trees.pair n heads.slice = ok none) ∧
      (PairAdmissible p → ∃ pair, trees.pair n heads.slice = ok (some pair) ∧ PairOk p pair) := by
  obtain ⟨heads, hx, hv⟩ := infer_loop n mask (hl.trans hr.symm)
    (alloc.vec.Vec.new U32) 0#u32 (Nat.zero_le _) rfl
  rw [hr, hh] at hv
  exact ⟨heads, hx, hv, pair_checked hr (heads := heads.slice) hv⟩

/-! ## The directed stage position -/

private theorem cyclic_step {n s : Nat} (hr : r < n) (hs : 0 < s) (hb : s < n) :
    (r+s)%n < n ∧ (r+s)%n ≠ r ∧ ((r+s)%n + n - r)%n = s := by
  by_cases ha : r+s < n
  · rw [Nat.mod_eq_of_lt ha, show r+s+n-r = s+n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    omega
  · have ht : (r+s)%n = r+s-n := by
      rw [show r+s = r+s-n+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ht, show r+s-n+n-r = s by omega, Nat.mod_eq_of_lt hb]
    omega

/-- The child is the source of a reduction and the target of a broadcast. -/
def indexedEdge (p : Profile) (down : Bool) (k r step : Nat) : Edge :=
  ⟨down, k, if down then (r+step)%p.ranks else r⟩

theorem indexed_edge_iff {step : Nat} (hv : p.Valid) (down : Bool) (hk : k < p.channels)
    (hr : r < p.ranks) (hs : 0 < step) (hb : step < p.ranks) :
    let e := indexedEdge p down k r step
    let target := (r + step)%p.ranks
    parent p k e.child = (if down then r else target) ↔
      e ∈ edges p ∧ e.source p = r ∧ e.target p = target ∧ e.step p = step := by
  obtain ⟨ht, hn, hd⟩ := cyclic_step hr hs hb
  cases down
  · simp only [indexedEdge, Bool.false_eq_true, ite_false]
    constructor
    · intro hp
      have hne : r ≠ root p k := fun h => hn (hp.symm.trans ((parent_eq_self hv).mpr h))
      exact ⟨mem_edges.mpr ⟨hk, hr, hne⟩, rfl, hp,
        by simp only [Edge.step, Edge.target, Edge.source, Bool.false_eq_true, ite_false, hp, hd]⟩
    · exact fun h => h.2.2.1
  · simp only [indexedEdge, ite_true]
    constructor
    · intro hp
      have hne : (r+step)%p.ranks ≠ root p k :=
        fun h => hn (((parent_eq_self hv).mpr h).symm.trans hp)
      exact ⟨mem_edges.mpr ⟨hk, ht, hne⟩, hp, rfl,
        by simp only [Edge.step, Edge.target, Edge.source, ite_true, hp, hd]⟩
    · exact fun h => h.2.1

/-! ## Reading a position from the checked group -/

variable {s : image.CollectiveStageIdentity} {channels : U32} {pair : alloc.vec.Vec trees.Branch}
  {hosts : Slice (Option event.NodeId)} {mask : Slice Bool} {hostAt : Nat → U64}

/-- The host and mask slices are the first pass over positions. Unique
sources and host IDs are enforced before these slices are consumed. -/
structure ImportIndex (p : Profile) (pair : alloc.vec.Vec trees.Branch)
    (hosts : Slice (Option event.NodeId)) (mask : Slice Bool) (hostAt : Nat → U64) : Prop where
  table : PairOk p pair
  hostsAt : ∀ r, r < p.ranks → hosts.val[r]? = some (some (hostAt r))
  unique : ∀ r t, r < p.ranks → t < p.ranks → hostAt r = hostAt t → r = t
  size : mask.val.length = p.ranks
  heads : inferred mask p.ranks = p.heads

/-- The common pass bounds rank and step. The partition summary binds
the group size, total and number of channels to each indexed row. -/
structure RowBounds (p : Profile) (s : image.CollectiveStageIdentity) (channels : U32) : Prop where
  size : s.group_size.val = p.ranks
  total : s.declared_total_bytes.val = p.total
  count : channels.val = p.channels
  channel : s.channel.val < p.channels
  rank : s.rank.val < p.ranks
  positive : 0 < s.step.val
  step : s.step.val < p.ranks

def phaseFor (down : Bool) : image.CollectivePhase :=
  if down then .Broadcast else .Reduce

/-- The mathematical stage, including the selected transport endpoint,
the authorized server-local path, and the precise stripe. -/
structure RowMatches (p : Profile) (hostAt : Nat → U64) (s : image.CollectiveStageIdentity)
    (endpoint : U64) (notify : Bool) (e : Edge) : Prop where
  edge : e ∈ edges p
  phase : s.phase = phaseFor e.down
  channel : s.channel.val = e.channel
  rank : s.rank.val = e.source p
  step : s.step.val = e.step p
  locality : decide (e.child ∉ p.heads) = notify
  destination : hostAt (e.target p) = endpoint
  stripe : (s.chunk_offset_bytes.val, s.chunk_bytes.val) = e.stripe p

private theorem read_import_slot {α : Type} (xs : Slice α) (i : U32) {x : α}
    (hx : xs.val[i.val]? = some x) : Slice.index_usize xs (UScalar.cast .Usize i) = ok x := by
  rw [← U32.cast_Usize_val_eq i] at hx
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec xs _ hi)
  rw [hy, yv, he]

private theorem read_branch (hf : p.fits = true) (ht : PairOk p pair)
    (base rank : U32) (hb : base.val = (k%2) * p.ranks) (hr : rank.val < p.ranks) :
    ∃ i b, base + rank = ok i ∧
      Slice.index_usize pair.slice (UScalar.cast .Usize i) = ok b ∧
      b.parent.val = parent p k rank.val ∧
      b.children.val.map (·.val) = padded (children p k rank.val) := by
  have hcap : 2 * p.ranks < 2^32 := (bounds hf).2.2.2.2.2.2.1
  have hu : base.val ≤ p.ranks :=
    by rw [hb]; simpa using Nat.mul_le_mul_right p.ranks (show k%2 ≤ 1 by omega)
  obtain ⟨i, hx, iv⟩ := success (U32.add_spec (x := base) (y := rank) (by rw [U32.max_eq]; omega))
  obtain ⟨b, hidx, hp, hc⟩ := ht.atRank k _ hr
  exact ⟨i, b, hx, read_import_slot _ _ (by rw [iv, hb]; exact hidx), hp, hc⟩

private theorem address (hf : p.fits = true) (h : RowBounds p s channels) :
    ∃ sum target parity base,
      s.rank + s.step = ok sum ∧ sum % s.group_size = ok target ∧
      s.channel % 2#u32 = ok parity ∧ parity * s.group_size = ok base ∧
      target.val = (s.rank.val + s.step.val)%p.ranks ∧
      base.val = (s.channel.val%2) * p.ranks := by
  have hcap : 2 * p.ranks < 2^32 := (bounds hf).2.2.2.2.2.2.1
  have := h.rank
  have := h.step
  have := h.size
  obtain ⟨sum, hx, xv⟩ := success (U32.add_spec (x := s.rank) (y := s.step)
    (by rw [U32.max_eq]; omega))
  obtain ⟨target, ht, tv⟩ := success (U32.rem_spec sum (y := s.group_size) (by omega))
  obtain ⟨parity, hp, pv⟩ := success (U32.rem_spec s.channel (y := 2#u32) (by decide))
  change parity.val = s.channel.val%2 at pv
  have hb : parity.val ≤ 1 := by omega
  have hu : parity.val * s.group_size.val ≤ U32.max := by
    have hm := Nat.mul_le_mul_right s.group_size.val hb
    rw [Nat.one_mul] at hm
    rw [U32.max_eq]; omega
  obtain ⟨base, hb, bv⟩ := success (U32.mul_spec (x := parity) (y := s.group_size) hu)
  exact ⟨sum, target, parity, base, hx, ht, hp, hb, by rw [tv, xv, h.size], by rw [bv, pv, h.size]⟩

private def geometry (p : Profile) (s : image.CollectiveStageIdentity) (down : Bool)
    (hostAt : Nat → U64) (endpoint : U64) (notify : Bool) : Bool :=
  let target := (s.rank.val+s.step.val)%p.ranks
  let child := (indexedEdge p down s.channel.val s.rank.val s.step.val).child
  decide (parent p s.channel.val child = if down then s.rank.val else target) &&
    decide (decide (child ∉ p.heads) = notify) && decide (hostAt target = endpoint) &&
    decide ((s.chunk_offset_bytes.val, s.chunk_bytes.val) =
      CollectiveSpec.block p.total p.channels s.channel.val)

private theorem geometry_iff (hv : p.Valid) (h : RowBounds p s channels)
    (down : Bool) (hd : s.phase = phaseFor down) (hostAt : Nat → U64)
    (endpoint : U64) (notify : Bool) :
    geometry p s down hostAt endpoint notify = true ↔
      RowMatches p hostAt s endpoint notify (indexedEdge p down s.channel.val s.rank.val s.step.val) := by
  have he := indexed_edge_iff hv down h.channel h.rank h.positive h.step
  simp only [geometry, Bool.and_eq_true, decide_eq_true_eq]
  dsimp only at he
  rw [he]
  constructor
  · rintro ⟨⟨⟨⟨hm, hr, ht, hs⟩, hn⟩, hx⟩, hb⟩
    exact ⟨hm, hd, rfl, hr.symm, hs.symm, hn, by rw [ht]; exact hx, hb⟩
  · rintro ⟨hm, _, _, hr, hs, hn, hx, hb⟩
    have ht := (step_bounds hv hm).2.2
    rw [← hr, ← hs] at ht
    exact ⟨⟨⟨⟨hm, hr.symm, ht.symm, hs.symm⟩, hn⟩, by rw [ht]; exact hx⟩, hb⟩

private theorem row_gate (hf : p.fits = true) (h : RowBounds p s channels)
    (index : ImportIndex p pair hosts mask hostAt) (down : Bool)
    (hd : s.phase = phaseFor down) (endpoint : U64) (notify : Bool) :
    ∃ branch : trees.Branch,
      branch.parent.val = parent p s.channel.val s.rank.val ∧
      branch.children.val.map (·.val) = padded (children p s.channel.val s.rank.val) ∧
      validate.trees.row s channels pair.slice hosts mask endpoint notify =
        if geometry p s down hostAt endpoint notify then
          ok (some ⟨branch, down, down && (branch.parent != s.rank)⟩)
        else ok none := by
  obtain ⟨sum, target, parity, base, hx, ht, hk, hb, tv, bv⟩ := address hf h
  have hlt : target.val < p.ranks := by
    rw [tv]
    exact (cyclic_step h.rank h.positive h.step).1
  obtain ⟨i, b, hi, hb', bp, bc⟩ := read_branch hf index.table base s.rank bv h.rank
  have hh := read_import_slot hosts target (index.hostsAt _ hlt)
  have hs := stripe_refines s.declared_total_bytes channels s.channel
    s.chunk_offset_bytes s.chunk_bytes (h.count.symm ▸ h.channel)
  rw [h.total, h.count] at hs
  refine ⟨b, bp, bc, ?_⟩
  cases down
  · have hm := read_import_slot mask s.rank (inferred_mask mask index.size index.heads h.rank)
    change s.phase = .Reduce at hd
    simp only [validate.trees.row, hd, hx, ht, hk, hb, hi, lift, hb', hm, hh, hs, bind_ok,
      geometry, indexedEdge, Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_eq_true,
      bne_iff_ne, ne_eq, ite_not, UScalar.eq_equiv, bp, tv, decide_eq_true_eq, ite_and]
  · obtain ⟨j, a, hj, ha, ap, _⟩ := read_branch hf index.table base target bv hlt
    have hm := read_import_slot mask target (inferred_mask mask index.size index.heads hlt)
    change s.phase = .Broadcast at hd
    simp only [validate.trees.row, hd, hx, ht, hk, hb, hj, lift, ha, hm, hh, hs, hi, hb', bind_ok,
      geometry, indexedEdge, ite_true, Bool.true_and, Bool.and_eq_true, bne_iff_ne, ne_eq,
      ite_not, UScalar.eq_equiv, ap, tv, decide_eq_true_eq, ite_and]

variable {endpoint : U64} {notify : Bool} {row : validate.trees.Row}

private theorem phase_injective {a b : Bool} (h : phaseFor a = phaseFor b) : a = b := by
  cases a <;> cases b <;> simp [phaseFor] at *

private theorem decode (hv : p.Valid) {down : Bool} (hd : s.phase = phaseFor down)
    (hm : RowMatches p hostAt s endpoint notify e) :
    indexedEdge p down s.channel.val s.rank.val s.step.val = e := by
  obtain ⟨he, hp, hk, hr, hs, _, _, _⟩ := hm
  have hd' := phase_injective (hd.symm.trans hp)
  rw [hk, hr, hs, hd', indexedEdge, (step_bounds hv he).2.2]
  cases e with
  | mk d k c => cases d <;> rfl

/-- Successful lookup returns the exact branch used by the dependency
gate, including the difference between a root fan-out and a relay. -/
structure ImportedRow (p : Profile) (e : Edge) (row : validate.trees.Row) : Prop where
  parent : row.branch.parent.val = TreeSpec.parent p e.channel (e.source p)
  children : row.branch.children.val.map (·.val) =
    padded (TreeSpec.children p e.channel (e.source p))
  down : row.down = e.down
  relay : row.relay = !e.entry p

private theorem relay_flag (hv : p.Valid) (e : Edge) (b : trees.Branch) (rank : U32)
    (hr : rank.val = e.source p) (hp : b.parent.val = parent p e.channel (e.source p)) :
    (e.down && b.parent != rank) = !e.entry p := by
  have he : b.parent = rank ↔ e.source p = root p e.channel := by
    rw [UScalar.eq_equiv, hp, hr, parent_eq_self hv]
  by_cases hz : e.source p = root p e.channel
  · simp [Edge.entry, hz, he.mpr hz]
  · have hn : b.parent ≠ rank := mt he.mp hz
    apply Bool.eq_iff_iff.mpr
    cases hd : e.down <;> simp [Edge.entry, hd, bne_iff_ne, hn, hz]

/-- A row is rejected exactly when no schedule edge matches it. The
result also identifies the branch and relay flag used by the Rust join. -/
theorem row_refines (hv : p.Valid) (hf : p.fits = true) (h : RowBounds p s channels)
    (index : ImportIndex p pair hosts mask hostAt) (endpoint : U64) (notify : Bool) :
    ∃ result, validate.trees.row s channels pair.slice hosts mask endpoint notify = ok result ∧
      (result = none ↔ ¬ ∃ e, RowMatches p hostAt s endpoint notify e) ∧
      ∀ row, result = some row →
        ∃ e, RowMatches p hostAt s endpoint notify e ∧ ImportedRow p e row := by
  by_cases phase : ∃ d, s.phase = phaseFor d
  · obtain ⟨down, hd⟩ := phase
    obtain ⟨b, bp, bc, hx⟩ := row_gate hf h index down hd endpoint notify
    have he := geometry_iff hv h down hd hostAt endpoint notify
    let e := indexedEdge p down s.channel.val s.rank.val s.step.val
    by_cases ha : geometry p s down hostAt endpoint notify = true
    · rw [ite_eq_left ha] at hx
      have hm : RowMatches p hostAt s endpoint notify e := he.mp ha
      have hr : s.rank.val = e.source p := hm.rank
      have hk : s.channel.val = e.channel := hm.channel
      rw [hr, hk] at bp bc
      refine ⟨_, hx, ⟨fun h => by contradiction, fun hn => False.elim (hn ⟨e, hm⟩)⟩, ?_⟩
      rintro _ hrow
      cases hrow
      exact ⟨e, hm, bp, bc, rfl, relay_flag hv e b s.rank hr bp⟩
    · rw [ite_eq_right ha] at hx
      refine ⟨none, hx, ⟨fun _ => ?_, fun _ => rfl⟩, fun _ h => by contradiction⟩
      rintro ⟨f, hf⟩
      apply ha
      exact he.mpr (by rw [decode hv hd hf]; exact hf)
  · have hn : ¬ ∃ e, RowMatches p hostAt s endpoint notify e := by
      rintro ⟨e, he⟩
      exact phase ⟨e.down, he.phase⟩
    refine ⟨none, ?_, ⟨fun _ => hn, fun _ => rfl⟩, fun _ h => by contradiction⟩
    cases hp : s.phase <;> simp [validate.trees.row, hp]
    · exact False.elim (phase ⟨false, hp⟩)
    · exact False.elim (phase ⟨true, hp⟩)

/-- The join count is exact after the endpoint and receipt checks. Distinct
predecessor IDs are supplied by the common stage validation. -/
theorem indexed_join_refines (hv : p.Valid) (hf : p.fits = true)
    (hm : RowMatches p hostAt s endpoint notify e) (hr : ImportedRow p e row)
    (inputs : List Edge) (count : U32) (external : Bool) (hc : count.val = inputs.length)
    (hu : inputs.Nodup) (hs : inputs ⊆ edges p)
    (ht : ∀ f ∈ inputs, f.target p = e.source p ∧ f.channel = e.channel ∧ f.down = row.relay) :
    validate.trees.join row.branch s.rank row.down count external = ok true ↔
      inputs.Perm (e.waits p) ∧ (e.entry p = true ∨ external = false) := by
  rw [hr.relay] at ht
  rw [hr.down, join_refines hv hf e row.branch s.rank count external hm.rank hr.parent hr.children]
  simp only [Result.ok.injEq, decide_eq_true_eq, hc, wait_cover hv hm.edge inputs hu hs ht]

/-! ## Predecessor classification and completion receipts -/

def Completing (s : image.CollectiveStageIdentity) : Prop :=
  match s.algorithm with
  | .RingAllReduce | .AllGather => s.phase = .AllGather ∧ s.step.val+1 = s.group_size.val
  | .ReduceScatter => s.phase = .ReduceScatter ∧ s.step.val+1 = s.group_size.val
  | .RecursiveAllReduce | .RecursiveAllGather =>
    s.phase = .AllGather ∧ 2^s.step.val = s.group_size.val
  | .RecursiveReduceScatter =>
    s.phase = .ReduceScatter ∧ 2^s.step.val = s.group_size.val
  | .HierarchicalAllReduce =>
    let g := s.channel.val % 65536
    s.phase = .AllGather ∧ 0 < g ∧ s.step.val + 2 = g + s.group_size.val / g
  | .NvlsAllReduce => s.phase = .Broadcast
  | .AllToAll | .SendRecv | .TreeAllReduce | .Broadcast => True

open scoped Classical in
private theorem hierarchy_final (s : image.CollectiveStageIdentity) :
    validate.hierarchy.complete s =
      ok (decide (s.phase = .AllGather ∧ 0 < s.channel.val % 65536 ∧
        s.step.val + 2 = s.channel.val % 65536 + s.group_size.val / (s.channel.val % 65536))) := by
  have fin := HierarchyProof.final_step s.step s.group_size s.channel
  obtain ⟨g,rem,_⟩ := success (U32.rem_spec s.channel (y := 65536#u32) (by decide))
  simp only [rem,bind_ok] at fin
  cases hp : s.phase <;>
    simp [validate.hierarchy.complete,rem,hp,lift]
  simpa using fin

theorem completion_stage_iff (s : image.CollectiveStageIdentity) :
    ∃ b, validate.is_completion_stage s = ok b ∧ (b = true ↔ Completing s) := by
  have h := U32.checked_add_bv_spec s.step 1#u32
  have hu : s.group_size.val ≤ U32.max := by scalar_tac
  cases ha : s.algorithm
  case HierarchicalAllReduce =>
    classical
    simp only [validate.is_completion_stage, ha, Completing, hierarchy_final]
    exact ⟨_,rfl,decide_eq_true_iff⟩
  all_goals cases hp : s.phase <;>
    simp only [validate.is_completion_stage, ha, hp, Completing, lift,
      validate.recursive.complete, RecursiveProof.final_step, bind_ok, ↓reduceIte,
      Bool.false_eq_true] <;> simp
  all_goals
    cases hx : U32.checked_add s.step 1#u32 with
    | none => simp [hx] at h; simp; omega
    | some x =>
      simp [hx] at h
      by_cases he : x = s.group_size
      · simp [he]
        rw [he] at h
        omega
      · have hn : x.val ≠ s.group_size.val := fun heq => he (UScalar.eq_of_val_eq heq)
        simp [he]
        omega

/-- A local predecessor cannot be an internal receipt, and an inbound
receipt from the group must match the phase and channel of this edge. -/
def InternalReceipt (id : U64) (channel : U32) (relay inbound : Bool)
    (other : Option image.CollectiveStageIdentity) : Prop :=
  match other with
  | none => False
  | some s => inbound = true ∧ s.collective_id = id ∧ s.channel = channel ∧ s.phase = phaseFor relay

/-- Missing collective identity denotes a local compute completion.
External inbound completions exclude upward reductions. -/
def ExternalReceipt (id : U64) (inbound : Bool) (other : Option image.CollectiveStageIdentity) : Prop :=
  match other with
  | none => inbound = false
  | some s => s.collective_id ≠ id ∧ Completing s ∧ (inbound = false ∨ s.phase ≠ .Reduce)

theorem receipt_refines (id : U64) (channel : U32) (relay inbound : Bool)
    (other : Option image.CollectiveStageIdentity) :
    ∃ r, validate.trees.receipt id channel relay inbound other = ok r ∧
      (r = .Internal ↔ InternalReceipt id channel relay inbound other) ∧
      (r = .External ↔ ExternalReceipt id inbound other) := by
  cases other with
  | none => cases inbound <;> simp [validate.trees.receipt, InternalReceipt, ExternalReceipt]
  | some stage =>
    by_cases he : stage.collective_id = id
    · by_cases hc : stage.channel = channel <;>
        cases inbound <;> cases relay <;> cases hp : stage.phase <;>
        simp [validate.trees.receipt, InternalReceipt, ExternalReceipt, phaseFor, he, hp, hc]
    · obtain ⟨b, hb, comp⟩ := completion_stage_iff stage
      have hn : (stage.collective_id != id) = true := bne_iff_ne.mpr he
      cases b <;> cases inbound <;> cases hp : stage.phase <;>
        simp [validate.trees.receipt, InternalReceipt, ExternalReceipt, hn, hb, ← comp, he, hp]

/-- At a host-correct indexed delivery, membership in the mathematical
wait list is exactly the extracted classifier's internal case. -/
theorem internal_receipt_iff (hv : p.Valid) (index : ImportIndex p pair hosts mask hostAt)
    (hm : RowMatches p hostAt s endpoint notify e) (hr : ImportedRow p e row)
    {other : image.CollectiveStageIdentity} {byNotify : Bool}
    (prev : RowMatches p hostAt other (hostAt s.rank.val) byNotify f)
    (hid : other.collective_id = s.collective_id) (inbound : Bool) :
    validate.trees.receipt s.collective_id s.channel row.relay inbound (some other) = ok .Internal ↔
      inbound = true ∧ f ∈ e.waits p := by
  obtain ⟨r, hx, hi, _⟩ := receipt_refines s.collective_id s.channel row.relay inbound (some other)
  have ht : f.target p = e.source p := by
    apply index.unique _ _ (endpoints hv prev.edge).2.1 (endpoints hv hm.edge).1
    rw [← hm.rank]
    exact prev.destination
  have hp : other.phase = phaseFor row.relay ↔ f.down = row.relay :=
    ⟨fun h => phase_injective (prev.phase.symm.trans h), fun h => prev.phase.trans (congrArg _ h)⟩
  rw [hx, Result.ok.injEq, hi, waits_iff_delivery hv hm.edge prev.edge]
  rw [hr.relay] at hp
  simp only [InternalReceipt, hid, ht, hp, true_and, hr.relay, UScalar.eq_equiv, prev.channel, hm.channel]

theorem exit_weight_refines (halg : s.algorithm = .TreeAllReduce)
    (hm : RowMatches p hostAt s endpoint notify e) :
    ∃ w, validate.trees.exit_weight s = ok w ∧ w.val = if e.down then 1 else 2 := by
  have hp := hm.phase
  cases hd : e.down <;> simp [validate.trees.exit_weight, recursive.selected, validate.is_ring_algorithm, halg, hp, phaseFor, hd]

theorem ring_exit_weight
    (hr : s.algorithm = .RingAllReduce ∨ s.algorithm = .AllGather ∨ s.algorithm = .ReduceScatter) :
    ∃ w, validate.trees.exit_weight s = ok w ∧
      (w.val = 2 ↔ Completing s) ∧ (w.val = 0 ↔ ¬ Completing s) := by
  have h : validate.is_ring_algorithm s.algorithm = ok true := by
    rcases hr with ha | ha | ha <;> rw [ha] <;> rfl
  obtain ⟨b, hb, he⟩ := completion_stage_iff s
  cases b <;> simp [validate.trees.exit_weight, h, hb, ← he]

theorem other_exit_weight (ha : s.algorithm = .AllToAll ∨ s.algorithm = .SendRecv) :
    validate.trees.exit_weight s = ok 1#u64 := by
  rcases ha with h | h <;> simp [h, validate.trees.exit_weight, recursive.selected, validate.is_ring_algorithm]

open scoped Classical in
/-- Count the receiving endpoint of every active pair. The rank sum uses
a wide word, including when both operands are near the u32 bound. -/
theorem pair_target_refines (s : image.CollectiveStageIdentity) (n : 0 < s.group_size.val) :
    ∃ dst, validate.trees.pair_target s = ok dst ∧ dst.map (·.val) =
      if s.algorithm = .AllToAll ∨ s.algorithm = .SendRecv then
        some ((s.rank.val + s.step.val) % s.group_size.val) else none := by
  obtain ⟨sum,ha,hs⟩ := success (U64.add_spec (x := UScalar.cast .U64 s.rank)
    (y := UScalar.cast .U64 s.step) (by rw [widen, widen]; scalar_tac))
  rw [widen, widen] at hs
  obtain ⟨dst,hr,hd⟩ := success (UScalar.rem_spec sum (y := UScalar.cast .U64 s.group_size)
    (by rw [widen]; omega))
  rw [widen,hs] at hd
  have small : dst.val < s.group_size.val := by rw [hd]; exact Nat.mod_lt _ n
  have narrowed : (UScalar.cast .U32 dst).val = dst.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  cases h : s.algorithm <;> simp [validate.trees.pair_target, lift, h, ha, hr, narrowed, hd]

open scoped Classical in
/-- These are exactly the starts validated by the common pass in a mixed
image. A ring starts once per channel, a pair once per message. -/
theorem ordinary_entry_refines (s : image.CollectiveStageIdentity) :
    validate.trees.ordinary_entry s = ok (decide (
      s.algorithm = .AllToAll ∨ s.algorithm = .SendRecv ∨
      (s.algorithm = .NvlsAllReduce ∧ s.phase = .Reduce) ∨
      (s.step.val = 1 ∧ (s.algorithm = .Broadcast ∨ s.algorithm = .AllGather ∨ s.algorithm = .ReduceScatter ∨
        s.algorithm = .RecursiveAllGather ∨
        (s.algorithm = .RingAllReduce ∨ s.algorithm = .HierarchicalAllReduce ∨ s.algorithm = .RecursiveReduceScatter ∨
          s.algorithm = .RecursiveAllReduce) ∧ s.phase = .ReduceScatter)))) := by
  have he : s.step = 1#u32 ↔ s.step.val = 1 := by rw [UScalar.eq_equiv]; rfl
  cases ha : s.algorithm <;> cases hp : s.phase <;> simp [validate.trees.ordinary_entry, hp,
    validate.recursive.entry, ha, he]
  all_goals cases s.phase <;> by_cases hs : s.step.val = 1 <;> simp [hs]

/-- A pair group can have zero sends or zero receipts at this rank. Once
the two enumerations are joined, the same cardinality check still suffices. -/
theorem pair_exit_iff {α : Type} (sends deliveries : List α) (refs : List (Bool × α))
    (hs : sends.Nodup) (hd : deliveries.Nodup) (hu : refs.Nodup)
    (sub : refs ⊆ sends.map (Prod.mk false) ++ deliveries.map (Prod.mk true))
    (expected actual : U64) (he : expected.val = sends.length + deliveries.length)
    (ha : actual.val = refs.length) :
    validate.trees.complete_exit (some expected) actual = ok true ↔
      refs.Perm (sends.map (Prod.mk false) ++ deliveries.map (Prod.mk true)) := by
  have hx : (sends.map (Prod.mk false) ++ deliveries.map (Prod.mk true)).Nodup := by
    refine List.nodup_append.mpr ⟨hs.map (by intro a b h; exact (Prod.mk.inj h).2),
      hd.map (by intro a b h; exact (Prod.mk.inj h).2), ?_⟩
    simp
  rw [← full_iff hu hx sub]
  simp [validate.trees.complete_exit, UScalar.eq_equiv, he, ha, eq_comm]

/-- The distinct typed predecessors for one referenced group pass the exit
check exactly if they give a complete set of local and inbound receipts. -/
theorem complete_exit_iff (p : Profile) (r : Nat) (refs : List (Bool × Edge))
    (hu : refs.Nodup) (hs : refs ⊆ exitRefs p r)
    (expected actual : U64)
    (he : expected.val = ((sent p r).map fun e => if e.down then 1 else 2).sum)
    (ha : actual.val = refs.length) :
    validate.trees.complete_exit (some expected) actual = ok true ↔
      refs.Perm (exitRefs p r) := by
  simp only [validate.trees.complete_exit, Result.ok.injEq, decide_eq_true_eq, UScalar.eq_equiv]
  rw [he, ha, eq_comm, exit_cover p r refs hu hs]

theorem absent_exit (actual : U64) : validate.trees.complete_exit none actual = ok false := rfl

theorem exit_count_bound (hv : p.Valid) (hf : p.fits = true) (r : Nat) :
    (exitRefs p r).length < 2^64 := by
  have h₁ : (sent p r).length ≤ (edges p).length := List.length_filter_le _ _
  have h₂ : (received p r).length ≤ (edges p).length := List.length_filter_le _ _
  have he : (edges p).length < 2^32 := by
    rw [edges_length hv]
    exact (bounds hf).2.2.2.2.2.1
  rw [exitRefs, List.length_append, List.length_map, List.length_map]
  omega

/-! ## Channel summary and coverage of the complete position index -/

private theorem channel_sum (counts : List (Nat × Nat)) (m : Nat)
    (h : (counts.all fun x => x.2 == m) = true) :
    (counts.map Prod.snd).sum = m * counts.length := by
  induction counts with
  | nil => simp
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.map_cons, List.sum_cons, h.1, ih h.2, List.length_cons, Nat.mul_succ, Nat.add_comm]

def edgePosition (p : Profile) (e : Edge) : Bool × Nat × Nat × Nat :=
  (e.down, e.channel, e.source p, e.step p)

theorem unique_positions (hv : p.Valid) (rows : List Edge) (hs : rows ⊆ edges p) :
    (rows.map (edgePosition p)).Nodup ↔ rows.Nodup := by
  refine ⟨List.Nodup.of_map _, fun h => List.Nodup.map_on ?_ h⟩
  intro a ha b hb he
  simp only [edgePosition, Prod.mk.injEq] at he
  exact position_injective hv (hs ha) (hs hb) he.1 he.2.1 he.2.2.1 he.2.2.2

private theorem accepted_summary {T : Type} (ops : validate.partitions.Summary T) (state : T)
    (n : U32) (total : U64) (counts : List (Nat × Nat))
    (hr : n.val = p.ranks) (ht : total.val = p.total) (hc : counts.length = p.channels)
    (summary : SummaryOk ops state counts)
    (accepted : validate.trees.judge ops n total state = ok (some channels)) :
    p.fits = true ∧ channels.val = p.channels ∧ counts.map Prod.fst = List.range p.channels ∧
      (counts.map Prod.snd).sum = 2 * (p.ranks-1) * p.channels := by
  obtain ⟨out, hx, hv'⟩ := judge_refines ops n total state counts summary
  rw [accepted, Result.ok.injEq] at hx
  subst out
  by_cases hg : validCounts n.val total.val counts = true
  · rw [ite_eq_left hg, Option.map_some] at hv'
    simp only [validCounts, Bool.and_eq_true, beq_iff_eq, hr, ht, hc] at hg
    exact ⟨hg.1.1, (Option.some.inj hv').trans hc, hg.1.2, by rw [channel_sum counts _ hg.2, hc]⟩
  · rw [ite_eq_right hg, Option.map_some] at hv'
    contradiction

private def downward : image.CollectivePhase → Bool
  | .Broadcast => true
  | _ => false

def importedEdge (p : Profile) (s : image.CollectiveStageIdentity) : Edge :=
  indexedEdge p (downward s.phase) s.channel.val s.rank.val s.step.val

def importedPosition (s : image.CollectiveStageIdentity) : Bool × Nat × Nat × Nat :=
  (downward s.phase, s.channel.val, s.rank.val, s.step.val)

theorem RowMatches.decoded (hv : p.Valid) (hm : RowMatches p hostAt s endpoint notify e) :
    importedEdge p s = e := by
  have hp : s.phase = phaseFor (downward s.phase) := by
    rw [hm.phase]
    cases e.down <;> rfl
  exact decode hv hp hm

/-- The position key independently stored in the image determines which
edge a successful row lookup found. -/
theorem imported_row (hv : p.Valid) (hf : p.fits = true) (h : RowBounds p s channels)
    (index : ImportIndex p pair hosts mask hostAt)
    (accepted : validate.trees.row s channels pair.slice hosts mask endpoint notify = ok (some row)) :
    RowMatches p hostAt s endpoint notify (importedEdge p s) ∧
      ImportedRow p (importedEdge p s) row := by
  obtain ⟨result, hx, _, yes⟩ := row_refines hv hf h index endpoint notify
  rw [accepted, Result.ok.injEq] at hx
  obtain ⟨e, hm, hb⟩ := yes row hx.symm
  rw [hm.decoded hv]
  exact ⟨hm, hb⟩

private theorem recovered_pair (n : U32) (heads : alloc.vec.Vec U32)
    (hr : n.val = p.ranks) (hl : mask.val.length = p.ranks)
    (hh : inferred mask p.ranks = p.heads)
    (found : validate.trees.infer_heads n mask = ok heads)
    (built : trees.pair n heads.slice = ok (some pair)) :
    p.Valid ∧ PairOk p pair := by
  obtain ⟨out, hx, _, no, yes⟩ := inferred_pair_refines n mask hr hl hh
  rw [found, Result.ok.injEq] at hx
  subst out
  have ha : PairAdmissible p := by
    by_contra hn
    have he := no hn
    rw [built, Result.ok.injEq] at he
    contradiction
  obtain ⟨v, hy, hv⟩ := yes ha
  rw [built, Result.ok.injEq, Option.some.injEq] at hy
  exact ⟨ha.2.2, hy.symm ▸ hv⟩

/-- The summary counts each indexed position once. The common pass
identifies the typed records with those positions, ties them to their
group, bounds the rank and step, and rejects duplicate keys. The first
tree pass reconstructs the host table and the local mask. The extracted
judge, head and pair construction and per-row decisions then imply
coverage of exactly the specified edges, including every channel. -/
theorem judge_coverage {T : Type} (ops : validate.partitions.Summary T) (state : T)
    (n : U32) (total : U64) (counts : List (Nat × Nat)) (rows : List image.CollectiveStageIdentity)
    (hr : n.val = p.ranks) (ht : total.val = p.total) (hc : counts.length = p.channels)
    (summary : SummaryOk ops state counts) (measured : rows.length = (counts.map Prod.snd).sum)
    (unique : (rows.map importedPosition).Nodup)
    (accepted : validate.trees.judge ops n total state = ok (some channels))
    (hostsAt : ∀ r, r < p.ranks → hosts.val[r]? = some (some (hostAt r)))
    (distinct : ∀ r t, r < p.ranks → t < p.ranks → hostAt r = hostAt t → r = t)
    (hl : mask.val.length = p.ranks) (hh : inferred mask p.ranks = p.heads)
    (heads : alloc.vec.Vec U32) (found : validate.trees.infer_heads n mask = ok heads)
    (built : trees.pair n heads.slice = ok (some pair))
    (checked : ∀ s ∈ rows, s.group_size = n ∧ s.declared_total_bytes = total ∧
      s.channel.val ∈ counts.map Prod.fst ∧ s.rank.val < n.val ∧ 0 < s.step.val ∧
      s.step.val < n.val ∧ ∃ endpoint notify row,
        validate.trees.row s channels pair.slice hosts mask endpoint notify = ok (some row)) :
    p.Valid ∧ p.fits = true ∧ channels.val = p.channels ∧ ImportIndex p pair hosts mask hostAt ∧
      (rows.map (importedEdge p)).Perm (edges p) := by
  obtain ⟨hf, hv', seq, count⟩ := accepted_summary ops state n total counts hr ht hc summary accepted
  obtain ⟨hv, table⟩ := recovered_pair n heads hr hl hh found built
  have idx : ImportIndex p pair hosts mask hostAt := ⟨table, hostsAt, distinct, hl, hh⟩
  have matched : ∀ s ∈ rows, ∃ endpoint notify,
      RowMatches p hostAt s endpoint notify (importedEdge p s) := by
    intro s hs
    obtain ⟨hn, htotal, hk, hsrc, hpos, hstep, endpoint, notify, row, hrow⟩ := checked s hs
    rw [seq, List.mem_range] at hk
    have h : RowBounds p s channels :=
      ⟨by rw [hn, hr], by rw [htotal, ht], hv', hk, by omega, hpos, by omega⟩
    exact ⟨endpoint, notify, (imported_row hv hf h idx hrow).1⟩
  let es := rows.map (importedEdge p)
  have subset : es ⊆ edges p := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    obtain ⟨_, _, hm⟩ := matched s hs
    exact hm.edge
  have keys : es.map (edgePosition p) = rows.map importedPosition := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s hs
    obtain ⟨_, _, hm⟩ := matched s hs
    rw [Function.comp_apply, edgePosition, ← hm.rank, ← hm.channel, ← hm.step]
    rfl
  have hu : es.Nodup := (unique_positions hv es subset).mp (keys.symm ▸ unique)
  exact ⟨hv, hf, hv', idx, (edge_cover hv es hu subset).mp (by rw [List.length_map, measured, count])⟩

/-- Once an incoming reference is resolved by the host index, the two
extracted decisions together require all and only the scheduled waits.
Relays also reject any external dependency. -/
theorem receipt_join_iff (hv : p.Valid) (hf : p.fits = true) (h : RowBounds p s channels)
    (index : ImportIndex p pair hosts mask hostAt)
    (checked : validate.trees.row s channels pair.slice hosts mask endpoint notify = ok (some row))
    (inputs : List Edge) (hu : inputs.Nodup) (count : U32) (hc : count.val = inputs.length)
    (inside : ∀ f ∈ inputs, ∃ prev pn prow, RowBounds p prev channels ∧
      prev.collective_id = s.collective_id ∧ f = importedEdge p prev ∧
      validate.trees.row prev channels pair.slice hosts mask (hostAt s.rank.val) pn = ok (some prow) ∧
      validate.trees.receipt s.collective_id s.channel row.relay true (some prev) = ok .Internal)
    (external : Bool) :
    let e := importedEdge p s
    validate.trees.join row.branch s.rank row.down count external = ok true ↔
      inputs.Perm (e.waits p) ∧ (e.entry p = true ∨ external = false) := by
  obtain ⟨hm, hr⟩ := imported_row hv hf h index checked
  have hw : ∀ f ∈ inputs, f ∈ (importedEdge p s).waits p := by
    intro f hf'
    obtain ⟨prev, pn, prow, hp, hid, rfl, hx, hi⟩ := inside f hf'
    have hm' := (imported_row hv hf hp index hx).1
    exact ((internal_receipt_iff hv index hm hr hm' hid true).mp hi).2
  have hs : inputs ⊆ edges p := fun _ hh => (waits_decrease hv hm.edge (hw _ hh)).1
  apply indexed_join_refines hv hf hm hr inputs count external hc hu hs
  intro f hh
  rw [hr.relay]
  exact (waits_iff_delivery hv hm.edge (hs hh)).mp (hw f hh)

/-- A tree completion contributes every local ACK but only downward
deliveries to later groups. The phase test prevents double counting an
upward delivery as a completed result. -/
theorem external_tree_iff (id : U64) (channel : U32) (relay inbound : Bool)
    (halg : s.algorithm = .TreeAllReduce) (hm : RowMatches p hostAt s endpoint notify e) :
    validate.trees.receipt id channel relay inbound (some s) = ok .External ↔
      s.collective_id ≠ id ∧ (inbound = false ∨ e.down = true) := by
  obtain ⟨r, hx, _, he⟩ := receipt_refines id channel relay inbound (some s)
  rw [hx, Result.ok.injEq, he]
  cases hd : e.down <;> simp [ExternalReceipt, Completing, halg, hm.phase, phaseFor, hd]

theorem local_link_iff (hm : RowMatches p hostAt s endpoint notify e) :
    validate.trees.local_link s.phase s.channel notify = ok true ↔
      e.down = false ∧ e.channel = 0 ∧ e.child ∉ p.heads := by
  obtain ⟨b, hx, hb⟩ := local_link_refines s.phase s.channel notify
  rw [hx, Result.ok.injEq, hb, ← hm.locality, hm.phase, hm.channel]
  cases e.down <;> simp [phaseFor, and_comm]

/-- Channel zero provides exactly one marker for each non-head, even on
a single server. The root is a head and needs no reduction send. -/
theorem local_mask_complete (hv : p.Valid) (hf : p.fits = true) (hr : r < p.ranks) :
    (∃ e ∈ edges p, e.source p = r ∧ e.down = false ∧ e.channel = 0 ∧ e.child ∉ p.heads) ↔
      r ∉ p.heads := by
  constructor
  · rintro ⟨e, _, he, hd, _, hn⟩
    rw [← he, Edge.source, ite_eq_right (by simp [hd])]
    exact hn
  · intro hn
    have hk : 0 < p.channels := Nat.lt_of_lt_of_le (by decide) (bounds hf).2.1
    have hne : r ≠ root p 0 := fun he => hn (he.symm ▸ root_mem hv 0)
    exact ⟨⟨false, 0, r⟩, mem_edges.mpr ⟨hk, hr, hne⟩, rfl, rfl, rfl, hn⟩

private theorem assigned_weights (stages : List image.CollectiveStageIdentity) (weights : List U64)
    (hs : ∀ s ∈ stages, s.algorithm = .TreeAllReduce ∧
      ∃ dst localHop, RowMatches p hostAt s dst localHop (importedEdge p s))
    (hw : List.Forall₂ (fun s w => validate.trees.exit_weight s = ok w) stages weights) :
    weights.map (·.val) = (stages.map (importedEdge p)).map fun e => if e.down then 1 else 2 := by
  induction hw with
  | nil => rfl
  | @cons s w ss ws h _ ih =>
    obtain ⟨ha, _, _, hm⟩ := hs s (by simp)
    obtain ⟨x, hx, xv⟩ := exit_weight_refines ha hm
    rw [h, Result.ok.injEq] at hx
    subst x
    simp only [List.map_cons, xv, ih (fun a hh => hs a (List.mem_cons_of_mem _ hh))]

/-- Every cross-group receipt accepted for a tree gate belongs to the
referenced group's exit at the receiving host. -/
theorem external_exit_member (hv : p.Valid) (index : ImportIndex p pair hosts mask hostAt)
    (hr : r < p.ranks) (hm : RowMatches p hostAt s endpoint notify e)
    (ha : s.algorithm = .TreeAllReduce) (id : U64) (channel : U32) (relay inbound : Bool)
    (atHost : if inbound then endpoint = hostAt r else s.rank.val = r)
    (okRef : validate.trees.receipt id channel relay inbound (some s) = ok .External) :
    (inbound, e) ∈ exitRefs p r := by
  have hd := ((external_tree_iff id channel relay inbound ha hm).mp okRef).2
  cases inbound
  · have he : e ∈ sent p r := List.mem_filter.mpr ⟨hm.edge, beq_iff_eq.mpr (hm.rank.symm.trans atHost)⟩
    exact List.mem_append_left _ (List.mem_map_of_mem he)
  · have hdown : e.down = true := by simpa using hd
    have ht : e.target p = r := index.unique _ _ (endpoints hv hm.edge).2.1 hr
      (hm.destination.trans atHost)
    rw [Edge.target, ite_eq_left hdown] at ht
    have he := mem_received.mpr ⟨hm.edge, hdown, ht⟩
    exact List.mem_append_right _ (List.mem_map_of_mem he)

/-- On the indexed local sends, the weight table built by the Rust pass
requires the full set of ACKs and downward deliveries. This applies to
all successors for which the common index checked the receipt types. -/
theorem indexed_exit_iff (stages : List image.CollectiveStageIdentity) (weights : List U64)
    (hs : ∀ s ∈ stages, s.algorithm = .TreeAllReduce ∧
      ∃ dst localHop, RowMatches p hostAt s dst localHop (importedEdge p s))
    (hw : List.Forall₂ (fun s w => validate.trees.exit_weight s = ok w) stages weights)
    (localRows : (stages.map (importedEdge p)).Perm (sent p r))
    (refs : List (Bool × Edge)) (hu : refs.Nodup) (ht : refs ⊆ exitRefs p r)
    (expected actual : U64) (he : expected.val = (weights.map (·.val)).sum)
    (ha : actual.val = refs.length) :
    validate.trees.complete_exit (some expected) actual = ok true ↔
      refs.Perm (exitRefs p r) := by
  apply complete_exit_iff p r refs hu ht expected actual _ ha
  rw [he, assigned_weights stages weights hs hw]
  exact (localRows.map _).sum_eq

/-! ## Dense predecessor storage -/

/-- Each non-inline run starts at the next free slot and consumes at
least two slots. The sum of two u32 offsets is representable in u64. -/
theorem advance_refines (first count : U32) (cursor : U64) :
    ∃ result, validate.trees.advance first count cursor = ok result ∧
      result.map (·.val) =
        if first.val = cursor.val ∧ 2 ≤ count.val then some (cursor.val + count.val) else none := by
  obtain ⟨next, hx, nv⟩ := success (U64.add_spec (x := UScalar.cast .U64 first)
    (y := UScalar.cast .U64 count) (by rw [widen, widen]; scalar_tac))
  rw [widen, widen] at nv
  have he : UScalar.cast .U64 first = cursor ↔ first.val = cursor.val := by
    rw [UScalar.eq_equiv, widen]
  have hl : count < 2#u32 ↔ count.val < 2 := Iff.rfl
  simp only [validate.trees.advance, lift, bind_ok, bne_iff_ne, ne_eq, he, hl, hx]
  by_cases h : first.val = cursor.val
  · by_cases hn : 2 ≤ count.val
    · exact ⟨some next, by simp [h, Nat.not_lt.mpr hn], by simp [h, hn, nv]⟩
    · exact ⟨none, by simp [h, Nat.lt_of_not_ge hn], by simp [hn]⟩
  · exact ⟨none, by simp [h], by simp [h]⟩

theorem advance_iff (first count : U32) (cursor next : U64) :
    validate.trees.advance first count cursor = ok (some next) ↔
      first.val = cursor.val ∧ 2 ≤ count.val ∧ next.val = cursor.val + count.val := by
  obtain ⟨result, hx, hv⟩ := advance_refines first count cursor
  rw [hx, Result.ok.injEq]
  split at hv
  · next h =>
    cases result with
    | none => contradiction
    | some x =>
      have he : x.val = cursor.val + count.val := Option.some.inj hv
      rw [Option.some.injEq, UScalar.eq_equiv, he]
      simp [h, eq_comm]
  · next h =>
    cases result
    · simp only [reduceCtorEq, false_iff]; omega
    · contradiction

end TreeProof
