import Proof.Collective.Expand
import LeanGuard.Days.CollectiveWitness
import Batteries.Tactic.OpenPrivate

/-!
# The collective checker's ring geometry is the spec's

`LeanGuard/Days/CollectiveWitness.lean` derives every message of a declared collective before it
compares them with `messages.csv`. For a ring it walks phases, channels, ranks and steps, and
computes each message from `GroupDecl.{nextRank,prevRank,ringChunk}`. `ring_stage` states that the
values it computes are exactly the fields of `CollectiveSpec.ringStage`, on every declared or
implicit ring, under both chunk policies.

`Reads g C` says that the parsed declaration `g` describes the spec's collective `C`. Its
`positions` field is the inverse of each channel, which `parseGroups` builds in the loop that
checks that the channel is a permutation. That loop is not restated here.
-/

namespace CollectiveGuard

open CollectiveSpec CollectiveProof
open private GroupDecl GroupDecl.hosts GroupDecl.totalBytes GroupDecl.channels GroupDecl.positions
  GroupDecl.chunk GroupDecl.numChannels GroupDecl.posOf GroupDecl.rankAt GroupDecl.prevRank
  GroupDecl.nextRank GroupDecl.ringChunk from LeanGuard.Days.CollectiveWitness

/-- The checker's name for a standard algorithm. -/
def named : Algorithm → LeanGuard.Days.Collective.Algorithm
  | .allGather => .allGather
  | .reduceScatter => .reduceScatter
  | .allReduce => .ringAllReduce
  | .allToAll => .allToAll
  | .sendRecv => .sendRecv
  | .treeAllReduce => .treeAllReduce
  | .recursive .allReduce => .recursiveAllReduce
  | .recursive .reduceScatter => .recursiveReduceScatter
  | .recursive .allGather => .recursiveAllGather
  | .hierarchy => .hierarchicalAllReduce
  | .broadcast => .broadcast
  | .nvls => .nvlsAllReduce

def phased : Phase → LeanGuard.Days.Collective.Phase
  | .reduceScatter => .reduceScatter
  | .allGather => .allGather
  | .allToAll => .allToAll
  | .sendRecv => .sendRecv
  | .reduce => .reduce
  | .broadcast => .broadcast

def policy : Chunk → LeanGuard.Days.Collective.ChunkPolicy
  | .equalRemainderLast => .equalRemainderLast
  | .uniformFloor => .uniformFloor
  | .seeded => .seeded

theorem chunk_bounds (S n o : Nat) : LeanGuard.Days.Collective.chunkBounds S n o = block S n o := rfl

theorem owner_offset {a : Algorithm} (ha : a.phases ≠ []) (ph : Phase) :
    LeanGuard.Days.Collective.ownerOffset (named a) (phased ph) = offset a ph := by
  cases a <;> cases ph <;> first | rfl | exact absurd rfl ha

private theorem in_order (n : Nat) : orders n (List.range n) := List.Perm.refl _

theorem range_rankAt (n p : Nat) : rankAt (List.range n) p = p := by
  by_cases h : p < n
  · rw [rankAt_eq (in_order n) h, List.getElem_range]
  · simp [rankAt, List.getD_eq_getElem?_getD, Nat.le_of_not_lt h]

theorem range_posOf {n r : Nat} (h : r < n) : posOf (List.range n) r = r := by
  have := posOf_rankAt (in_order n) h
  rwa [range_rankAt] at this

/-- The log checker's block owner on a ring in rank order. -/
theorem stage_owner {a : Algorithm} {ph : Phase} {n r s : Nat} (hp : ph ∈ a.phases) (hr : r < n)
    (h1 : 1 ≤ s) (hs : s < n) :
    LeanGuard.Days.Collective.stageOwner (named a) (phased ph) n r s =
      owner (List.range n) n a ph r s := by
  have ha := List.ne_nil_of_mem hp
  rw [owner_closed (in_order n) a ph ha hp hr h1 hs, range_rankAt, range_posOf hr,
    LeanGuard.Days.Collective.stageOwner, owner_offset ha]

/-- A complete, gated ring logs one release per stage of the spec. -/
theorem activation_count (C : Collective) (hC : C.algorithm.phases ≠ []) (hn : 2 ≤ C.n) :
    LeanGuard.Days.Collective.expectedActivationCountOf (named C.algorithm) C.n C.c true =
      (ringStages C).length := by
  rw [ringStages_length]
  obtain ⟨k, hk⟩ : ∃ k, C.n = k + 2 := ⟨C.n - 2, by omega⟩
  rw [hk]
  cases h : C.algorithm <;> rw [h] at hC <;> first
    | exact absurd rfl hC
    | (simp only [named, LeanGuard.Days.Collective.expectedActivationCountOf,
        LeanGuard.Days.Collective.expectedActivationCount,
        LeanGuard.Days.Collective.nonRootStagesPerRank, Algorithm.phases, List.length_cons,
        List.length_nil, ↓reduceIte, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega,
        show 2 * (k + 2) - 3 = 2 * k + 1 by omega]
       ring)

/-- The parsed declaration `g` describes the collective `C`. -/
structure Reads (g : GroupDecl) (C : Collective) : Prop where
  size : (GroupDecl.hosts g).size = C.n
  total : GroupDecl.totalBytes g = C.total
  chunk : GroupDecl.chunk g = some (policy C.chunk)
  channels : (GroupDecl.channels g).toList.map Array.toList = C.channels
  /-- Each channel's inverse. -/
  positions : ∀ (k : Nat) (ring : List Nat), C.channels[k]? = some ring → ∃ p : Array Nat, (GroupDecl.positions g)[k]? = some p ∧
    ∀ r < C.n, p.getD r r = posOf ring r
  /-- An undeclared channel has no inverse. -/
  bare : C.channels = [] → GroupDecl.positions g = #[]

variable {g : GroupDecl} {C : Collective}

private theorem ring_of {k : Nat} (hk : k < C.c) :
    (C.channels = [] ∧ C.rings.getD k [] = List.range C.n) ∨
    ∃ ring, C.channels[k]? = some ring ∧ C.rings.getD k [] = ring := by
  unfold Collective.c Collective.rings at *
  by_cases h : C.channels = []
  · rw [ite_eq_left h] at hk ⊢
    obtain rfl : k = 0 := by simpa using hk
    exact Or.inl ⟨h, rfl⟩
  · rw [ite_eq_right h] at hk ⊢
    exact Or.inr ⟨_, List.getElem?_eq_getElem hk, by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl⟩

theorem num_channels (h : Reads g C) : GroupDecl.numChannels g = C.c := by
  have hs : (GroupDecl.channels g).size = C.channels.length := by
    rw [← h.channels, List.length_map, Array.length_toList]
  rw [GroupDecl.numChannels, hs, Collective.c, Collective.rings]
  split
  · rename_i e; rw [e]; rfl
  · rename_i e
    have := List.length_pos_iff.mpr e
    omega

theorem rank_at (h : Reads g C) {k : Nat} (hk : k < C.c) (p : Nat) :
    GroupDecl.rankAt g k p = rankAt (C.rings.getD k []) p := by
  have look : (GroupDecl.channels g)[k]?.map Array.toList = C.channels[k]? := by
    rw [← h.channels, List.getElem?_map, Array.getElem?_toList]
  rw [GroupDecl.rankAt]
  rcases ring_of hk with ⟨e, hr⟩ | ⟨ring, hc, hr⟩
  · rw [e] at look
    cases hg : (GroupDecl.channels g)[k]? with
    | none => rw [hr, range_rankAt]
    | some _ => rw [hg] at look; cases look
  · rw [hc] at look
    obtain ⟨arr, hg, rfl⟩ := Option.map_eq_some_iff.mp look
    rw [hg, hr, rankAt]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem pos_of (h : Reads g C) {k r : Nat} (hk : k < C.c) (hr : r < C.n) :
    GroupDecl.posOf g k r = posOf (C.rings.getD k []) r := by
  rw [GroupDecl.posOf]
  rcases ring_of hk with ⟨e, hR⟩ | ⟨ring, hc, hR⟩
  · rw [h.bare e, hR, range_posOf hr]; rfl
  · obtain ⟨p, hp, hinv⟩ := h.positions k ring hc
    rw [hp, hR]
    exact hinv r hr

theorem prev_rank (h : Reads g C) {k r : Nat} (hk : k < C.c) (hr : r < C.n) :
    GroupDecl.prevRank g k r = prev (C.rings.getD k []) C.n r := by
  rw [GroupDecl.prevRank, h.size, rank_at h hk, pos_of h hk hr, prev,
    Nat.add_sub_assoc (by omega : 1 ≤ C.n)]

theorem next_rank (h : Reads g C) {k r : Nat} (hk : k < C.c) (hr : r < C.n) :
    GroupDecl.nextRank g k r = next (C.rings.getD k []) C.n r := by
  rw [GroupDecl.nextRank, h.size, rank_at h hk, pos_of h hk hr, next]

/-- Every ring of an admitted collective orders its ranks. -/
theorem ring_orders (hA : admits C) {k : Nat} (hk : k < C.c) : orders C.n (C.rings.getD k []) := by
  rcases ring_of hk with ⟨_, hR⟩ | ⟨ring, hc, hR⟩
  · rw [hR]; exact in_order C.n
  · rw [hR]
    have hne : C.channels ≠ [] := by intro e; rw [e] at hc; cases hc
    exact (hA.2.2.2.1 hne).2 ring (List.mem_of_getElem? hc)

theorem ring_chunk (h : Reads g C) (hA : admits C) {k r s : Nat} {ph : Phase}
    (hp : ph ∈ C.algorithm.phases) (hk : k < C.c) (hr : r < C.n) (h1 : 1 ≤ s) (hs : s < C.n) :
    GroupDecl.ringChunk g (named C.algorithm) (phased ph) k r s =
      slice C k (owner (C.rings.getD k []) C.n C.algorithm ph r s) := by
  have ha := List.ne_nil_of_mem hp
  rw [owner_closed (ring_orders hA hk) C.algorithm ph ha hp hr h1 hs, GroupDecl.ringChunk]
  simp only [h.size, h.total, h.chunk, num_channels h, rank_at h hk, pos_of h hk hr,
    owner_offset ha, slice]
  cases C.chunk <;> rfl

/-- The ring arm of the checker's `deriveStages` computes the spec's stage: the target, the
offset and size, and the two predecessors with the inbound size. `i` is the phase's index. -/
theorem ring_stage (h : Reads g C) (hA : admits C) {i k r s : Nat}
    (hi : i < C.algorithm.phases.length) (hk : k < C.c) (hr : r < C.n) (h1 : 1 ≤ s) (hs : s < C.n) :
    let ph := C.algorithm.phases.getD i .allGather
    let message := GroupDecl.ringChunk g (named C.algorithm) (phased ph) k r s
    ringStage C i k r s =
      { pos := ⟨ph, k, r, s⟩
        target := GroupDecl.nextRank g k r
        offset := message.1
        bytes := message.2
        waits :=
          if s > 1 then
            .previous ⟨ph, k, r, s - 1⟩ ⟨ph, k, GroupDecl.prevRank g k r, s - 1⟩ message.2
          else if i > 0 then
            .previous ⟨.reduceScatter, k, r, C.n - 1⟩
              ⟨.reduceScatter, k, GroupDecl.prevRank g k r, C.n - 1⟩ message.2
          else .entry } := by
  intro ph message
  have hp : ph ∈ C.algorithm.phases := by
    simp only [ph, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hm : message = slice C k (owner (C.rings.getD k []) C.n C.algorithm ph r s) :=
    ring_chunk h hA hp hk hr h1 hs
  have hBytes : (ringStage C i k r s).bytes = message.2 := by rw [hm]; rfl
  have hWaits : (ringStage C i k r s).waits =
      if s > 1 then
        .previous ⟨ph, k, r, s - 1⟩ ⟨ph, k, GroupDecl.prevRank g k r, s - 1⟩ message.2
      else if i > 0 then
        .previous ⟨.reduceScatter, k, r, C.n - 1⟩
          ⟨.reduceScatter, k, GroupDecl.prevRank g k r, C.n - 1⟩ message.2
      else .entry := by
    rw [prev_rank h hk hr, ← hBytes]
    by_cases hs1 : s > 1
    · rw [ite_eq_left hs1]; exact ringStage_later C _ _ _ _ hs1
    · obtain rfl : s = 1 := by omega
      rw [ite_eq_right hs1]
      by_cases hi0 : i > 0
      · rw [ite_eq_left hi0]
        cases ha : C.algorithm <;> rw [ha] at hi <;> simp [Algorithm.phases] at hi <;>
          first
            | omega
            | (obtain rfl : i = 1 := by omega
               exact ringStage_boundary C _ _ ha (by omega))
      · obtain rfl : i = 0 := by omega
        rw [ite_eq_right hi0]; exact ringStage_entry C _ _
  rw [← hWaits, next_rank h hk hr, hm]
  rfl

end CollectiveGuard
