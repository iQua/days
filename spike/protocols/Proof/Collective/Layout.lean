import Proof.Collective.Shape

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols
open RustCollective.days_executor.image RustCollective.scenario.compile LeanGuard.Days.Collective
open private GroupDecl GroupDecl.channels GroupDecl.hosts GroupDecl.positions GroupDecl.posOf
  GroupDecl.rankAt GroupDecl.numChannels GroupDecl.prevRank GroupDecl.nextRank
  from LeanGuard.Days.CollectiveWitness

abbrev Rows := alloc.vec.Vec (alloc.vec.Vec U32)

def table (rows : Rows) : _root_.Array (_root_.Array Nat) :=
  (rows.val.map fun row => (row.val.map UScalar.val).toArray).toArray

/-- The same data in the lowering tables and in the LeanGuard witness. -/
structure SameLayout (l : CollectiveLayout) (g : GroupDecl) : Prop where
  rings : GroupDecl.channels g = table l.rings
  positions : GroupDecl.positions g = table l.positions

/-- A missing row is the identity map. A present row uses direct indexing. -/
def HasIndex (rows : Rows) (channel : Usize) (i : Nat) : Prop :=
  ∀ row, rows.val[channel.val]? = some row → i < row.val.length

private theorem get_row (rows : Rows) (ch : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U32))
      (alloc.vec.Vec.deref rows) ch = ok rows.val[ch.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, alloc.vec.Vec.deref]

private def lookup (rows : Rows) (ch : Usize) (i : U32) : Result U32 :=
  match rows.val[ch.val]? with
  | none => ok i
  | some row => row.index_usize (UScalar.cast .Usize i)

private theorem lookup_refines (rows : Rows) (ch : Usize) (i : U32)
    (hi : HasIndex rows ch i.val) :
    ∃ x, lookup rows ch i = ok x ∧ x.val =
      match (table rows)[ch.val]? with
      | some row => row.getD i.val i.val
      | none => i.val := by
  simp only [lookup, table, List.getElem?_toArray, List.getElem?_map]
  cases h : rows.val[ch.val]? with
  | none => exact ⟨i, rfl, rfl⟩
  | some row =>
    have hidx : (UScalar.cast .Usize i).val < row.val.length := by
      rw [U32.cast_Usize_val_eq]
      exact hi _ h
    obtain ⟨x, ex, vx⟩ := success (alloc.vec.Vec.index_usize_spec row _ hidx)
    refine ⟨x, ex, ?_⟩
    simp [vx, Array.getD_eq_getD_getElem?, hi _ h]

theorem channels_refines (l : CollectiveLayout) (g : GroupDecl)
    (h : SameLayout l g) :
    ∃ c, l.channels = ok c ∧ c.val = GroupDecl.numChannels g ∧ 0 < c.val := by
  simp only [CollectiveLayout.channels, GroupDecl.numChannels, h.rings, table]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [core.cmp.impls.OrdUsize.max_val, Nat.max_comm]
  · rw [core.cmp.impls.OrdUsize.max_val]
    exact Nat.lt_of_lt_of_le (show 0 < (1#usize).val from by decide) (le_max_right _ _)

theorem position_refines (l : CollectiveLayout) (g : GroupDecl) (ch : Usize) (rank : U32)
    (h : SameLayout l g) (hi : HasIndex l.positions ch rank.val) :
    ∃ i, l.position ch rank = ok i ∧ i.val = GroupDecl.posOf g ch.val rank.val := by
  unfold GroupDecl.posOf
  rw [h.positions]
  have he : l.position ch rank = lookup l.positions ch rank := by
    simp only [CollectiveLayout.position, get_row, bind_ok, lookup]
    cases l.positions.val[ch.val]? with
    | none => rfl
    | some row =>
      simp only [RustCollective.core.option.Option.map_or,
        CollectiveLayout.position.closure.Insts.CoreOpsFunctionFnOnceTupleShared1VecU32U32.call_once,
        lift, bind_ok, alloc.vec.Vec.index_slice_index]
  rw [he]
  exact lookup_refines l.positions ch rank hi

theorem rank_at_refines (l : CollectiveLayout) (g : GroupDecl) (ch : Usize) (pos : U32)
    (h : SameLayout l g) (hi : HasIndex l.rings ch pos.val) :
    ∃ i, l.rank_at ch pos = ok i ∧ i.val = GroupDecl.rankAt g ch.val pos.val := by
  unfold GroupDecl.rankAt
  rw [h.rings]
  have he : l.rank_at ch pos = lookup l.rings ch pos := by
    simp only [CollectiveLayout.rank_at, get_row, bind_ok, lookup]
    cases l.rings.val[ch.val]? with
    | none => rfl
    | some row =>
      simp only [RustCollective.core.option.Option.map_or,
        CollectiveLayout.rank_at.closure.Insts.CoreOpsFunctionFnOnceTupleShared1VecU32U32.call_once,
        lift, bind_ok, alloc.vec.Vec.index_slice_index]
  rw [he]
  exact lookup_refines l.rings ch pos hi

theorem previous_refines (l : CollectiveLayout) (g : GroupDecl) (ch : Usize) (rank n : U32)
    (h : SameLayout l g) (hn : n.val = (GroupDecl.hosts g).size) (hnz : n.val ≠ 0)
    (hi : HasIndex l.positions ch rank.val)
    (hadd : GroupDecl.posOf g ch.val rank.val + n.val ≤ U32.max)
    (ho : HasIndex l.rings ch ((GroupDecl.posOf g ch.val rank.val + n.val - 1) % n.val)) :
    ∃ i, l.previous ch rank n = ok i ∧ i.val = GroupDecl.prevRank g ch.val rank.val := by
  obtain ⟨pos, ep, vp⟩ := position_refines l g ch rank h hi
  rw [← vp] at hadd
  obtain ⟨x, ex, vx⟩ := success (U32.add_spec hadd)
  have hsub : (1#u32).val ≤ x.val := by
    change 1 ≤ x.val
    omega
  obtain ⟨y, ey, vy, _⟩ := success (U32.sub_spec hsub)
  obtain ⟨z, ez, vz⟩ := success (U32.rem_spec y hnz)
  rw [vy, vx, vp, show (1#u32).val = 1 from rfl] at vz
  rw [← vz] at ho
  obtain ⟨i, ei, vi⟩ := rank_at_refines l g ch z h ho
  refine ⟨i, ?_, ?_⟩
  · simp only [CollectiveLayout.previous, ep, ex, ey, ez, ei, bind_ok]
  · rw [vi, vz, hn, GroupDecl.prevRank]

theorem next_refines (l : CollectiveLayout) (g : GroupDecl) (ch : Usize) (rank n : U32)
    (h : SameLayout l g) (hn : n.val = (GroupDecl.hosts g).size) (hnz : n.val ≠ 0)
    (hi : HasIndex l.positions ch rank.val)
    (hadd : GroupDecl.posOf g ch.val rank.val + 1 ≤ U32.max)
    (ho : HasIndex l.rings ch ((GroupDecl.posOf g ch.val rank.val + 1) % n.val)) :
    ∃ i, l.next ch rank n = ok i ∧ i.val = GroupDecl.nextRank g ch.val rank.val := by
  obtain ⟨pos, ep, vp⟩ := position_refines l g ch rank h hi
  rw [← vp] at hadd
  obtain ⟨x, ex, vx⟩ := success (U32.add_spec (x := pos) (y := 1#u32) hadd)
  obtain ⟨z, ez, vz⟩ := success (U32.rem_spec x hnz)
  rw [vx, vp, show (1#u32).val = 1 from rfl] at vz
  rw [← vz] at ho
  obtain ⟨i, ei, vi⟩ := rank_at_refines l g ch z h ho
  refine ⟨i, ?_, ?_⟩
  · simp only [CollectiveLayout.next, ep, ex, ez, ei, bind_ok]
  · rw [vi, vz, hn, GroupDecl.nextRank]

theorem stage_owner_refines (a : CollectiveAlgorithm) (p : CollectivePhase)
    (l : CollectiveLayout) (g : GroupDecl) (ch : Usize) (n : U64) (rank : U32) (step : U64)
    (h : SameLayout l g) (hn : n.val ≠ 0) (hsize : n.val ≤ 2 ^ 32)
    (hi : HasIndex l.positions ch rank.val)
    (hs : step.val ≤ GroupDecl.posOf g ch.val rank.val + n.val)
    (ho : HasIndex l.rings ch
      (stageOwner (algorithm a) (phase p) n.val (GroupDecl.posOf g ch.val rank.val) step.val)) :
    ∃ i, collective_stage_owner a p l ch (n, rank) step = ok i ∧
      i.val = GroupDecl.rankAt g ch.val
        (stageOwner (algorithm a) (phase p) n.val (GroupDecl.posOf g ch.val rank.val) step.val) := by
  obtain ⟨pos, ep, vp⟩ := position_refines l g ch rank h hi
  let q := core.convert.num.FromU64U32.from pos
  have vq : q.val = pos.val := core.convert.num.FromU64U32.from_val_eq _
  have hpos := U32.le_max pos
  have hadd : q.val + n.val ≤ U64.max := by rw [U64.max_eq]; omega
  obtain ⟨x, ex, vx⟩ := success (U64.add_spec hadd)
  have hsub : step.val ≤ x.val := by omega
  obtain ⟨y, ey, vy, _⟩ := success (U64.sub_spec hsub)
  obtain ⟨off, eo, vo⟩ := owner_offset_refines a p
  have bo : ownerOffset (algorithm a) (phase p) ≤ 2 := by
    cases a <;> cases p <;> decide
  have hplus : y.val + off.val ≤ U64.max := by rw [U64.max_eq]; omega
  obtain ⟨z, ez, vz⟩ := success (U64.add_spec hplus)
  obtain ⟨r, er, vr⟩ := success (U64.rem_spec z hn)
  have br := (Nat.mod_lt z.val (Nat.pos_of_ne_zero hn)).trans_le hsize
  have vcast : (UScalar.cast .U32 r).val =
      stageOwner (algorithm a) (phase p) n.val (GroupDecl.posOf g ch.val rank.val) step.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, vr, Nat.mod_eq_of_lt br, vz, vy, vx,
      vo, vq, vp, stageOwner]
  rw [← vcast] at ho
  obtain ⟨i, ei, vi⟩ := rank_at_refines l g ch _ h ho
  refine ⟨core.convert.num.FromU64U32.from i, ?_, ?_⟩
  · change Aeneas.Std.bind (l.position ch rank) _ = _
    dsimp [q] at ex
    simp only [ep, lift, bind_ok, ex, ey, eo, ez, er, ei]
  · rw [core.convert.num.FromU64U32.from_val_eq, vi, vcast]

end CollectiveProof
