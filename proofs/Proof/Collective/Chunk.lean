import Proof.Endpoints.Funs
import Proof.Collective.Ring
import Proof.Words

/-! One ring stage's words: the phase, the ring neighbours, the owner and the chunk, from a layout
whose channel agrees with a spec ring. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

abbrev Key := scenario.compile.CollectiveKey
abbrev Layout := scenario.compile.stages.CollectiveLayout

/-- The spec's name of a Rust algorithm. -/
def algOf : days_executor.image.CollectiveAlgorithm → Algorithm
  | .RingAllReduce => .allReduce
  | .AllGather => .allGather
  | .ReduceScatter => .reduceScatter
  | .AllToAll => .allToAll
  | .SendRecv => .sendRecv
  | .TreeAllReduce => .treeAllReduce
  | .RecursiveAllReduce => .recursive .allReduce
  | .RecursiveReduceScatter => .recursive .reduceScatter
  | .RecursiveAllGather => .recursive .allGather
  | .HierarchicalAllReduce => .hierarchy
  | .Broadcast => .broadcast
  | .NvlsAllReduce => .nvls

/-- The Rust name of a spec phase. -/
def phaseOf : Phase → days_executor.image.CollectivePhase
  | .reduceScatter => .ReduceScatter
  | .allGather => .AllGather
  | .allToAll => .AllToAll
  | .sendRecv => .SendRecv
  | .reduce => .Reduce
  | .broadcast => .Broadcast

/-- The spec's name of a Rust chunk policy. -/
def chunkOf : days_executor.image.CollectiveChunkPolicy → Chunk
  | .EqualRemainderLast => .equalRemainderLast
  | .UniformFloor => .uniformFloor
  | .Seeded => .seeded

/-- The explicit channels of a key, as rank orders. -/
def channelsOf (semantic : Key) : List (List Nat) :=
  match semantic.shape with
  | some (.Rings rings) => rings.val.map fun ring => ring.val.map (·.val)
  | _ => []

/-- Ring orders seen by the layout and the admission checks. Non-ring shapes
supply an empty slice. -/
theorem channels_view (semantic : Key) :
    ∃ sl, scenario.compile.CollectiveKey.channels semantic = ok sl ∧
      sl.val.map (fun ring => ring.val.map (·.val)) = channelsOf semantic := by
  cases h : semantic.shape with
  | none =>
    exact ⟨Array.to_slice (Std.Array.empty (alloc.vec.Vec U32)),
      by simp [scenario.compile.CollectiveKey.channels, h], by
        simp [channelsOf, h, Array.to_slice, Std.Array.empty]⟩
  | some shape =>
    cases shape with
    | Rings rings => exact ⟨alloc.vec.Vec.deref rings,
        by simp [scenario.compile.CollectiveKey.channels, h], by
          simp [channelsOf, h, alloc.vec.Vec.deref]⟩
    | Seeded _ | Trees _ _ | Recursive _ _ | Hierarchy _ | Broadcast _ _ | Nvls _ =>
      exact ⟨Array.to_slice (Std.Array.empty (alloc.vec.Vec U32)),
        by simp [scenario.compile.CollectiveKey.channels, h], by
          simp [channelsOf, h, Array.to_slice, Std.Array.empty]⟩

/-- The spec collective of a key declaring `S` bytes, with the pair sizes `pairs`. -/
def specOf (semantic : Key) (S : Nat) (pairs : List Nat) : Collective :=
  ⟨algOf semantic.algorithm, semantic.flow_count.val, S, chunkOf semantic.chunk,
    channelsOf semantic, pairs⟩

theorem total_bytes_eq (semantic : Key) (S : U64)
    (hS : semantic.traffic.termination = .Bytes S) :
    scenario.compile.stages.total_bytes semantic = ok S := by
  simp [scenario.compile.stages.total_bytes, hS]

/-- Channel `k` of a layout is `ring` on the ranks `0 … n − 1`. -/
def ChannelIs (layout : Layout) (k : Usize) (ring : List Nat) (n : Nat) : Prop :=
  (∀ r : U32, r.val < n → ∃ p, scenario.compile.stages.CollectiveLayout.position layout k r = ok p ∧
    p.val = posOf ring r.val) ∧
  (∀ p : U32, p.val < n → ∃ r, scenario.compile.stages.CollectiveLayout.rank_at layout k p = ok r ∧
    r.val = rankAt ring p.val)

private theorem u32_max : U32.max = 4294967295 := U32.max_eq

theorem previous_spec {layout : Layout} {k : Usize} {ring : List Nat} {n : U32}
    (hc : ChannelIs layout k ring n.val) (ho : orders n.val ring) (hn : n.val ≤ 2 ^ 31)
    {r : U32} (hr : r.val < n.val) :
    ∃ q, scenario.compile.stages.CollectiveLayout.previous layout k r n = ok q ∧
      q.val = prev ring n.val r.val := by
  obtain ⟨p, hp, pv⟩ := hc.1 r hr
  have plt : p.val < n.val := by rw [pv]; exact posOf_lt ho hr
  obtain ⟨i1, hi1, i1v⟩ := success (U32.add_spec (x := p) (y := n) (by rw [u32_max]; omega))
  obtain ⟨i2, hi2, i2v, _⟩ := success (U32.sub_spec (x := i1) (y := 1#u32) (by simp; omega))
  obtain ⟨i3, hi3, i3v⟩ := success (U32.rem_spec i2 (y := n) (by omega))
  have i3lt : i3.val < n.val := by rw [i3v]; exact Nat.mod_lt _ (by omega)
  obtain ⟨q, hq, qv⟩ := hc.2 i3 i3lt
  refine ⟨q, ?_, ?_⟩
  · simp only [scenario.compile.stages.CollectiveLayout.previous, hp, hi1, hi2, hi3, hq, bind_ok]
  · rw [qv, i3v, i2v, i1v, pv, prev]
    congr 2
    simp at *
    omega

theorem next_spec {layout : Layout} {k : Usize} {ring : List Nat} {n : U32}
    (hc : ChannelIs layout k ring n.val) (ho : orders n.val ring) (hn : n.val ≤ 2 ^ 31)
    {r : U32} (hr : r.val < n.val) :
    ∃ q, scenario.compile.stages.CollectiveLayout.next layout k r n = ok q ∧
      q.val = next ring n.val r.val := by
  obtain ⟨p, hp, pv⟩ := hc.1 r hr
  have plt : p.val < n.val := by rw [pv]; exact posOf_lt ho hr
  obtain ⟨i1, hi1, i1v⟩ := success (U32.add_spec (x := p) (y := 1#u32) (by simp; rw [u32_max]; omega))
  obtain ⟨i2, hi2, i2v⟩ := success (U32.rem_spec i1 (y := n) (by omega))
  have i2lt : i2.val < n.val := by rw [i2v]; exact Nat.mod_lt _ (by omega)
  obtain ⟨q, hq, qv⟩ := hc.2 i2 i2lt
  refine ⟨q, ?_, ?_⟩
  · simp only [scenario.compile.stages.CollectiveLayout.next, hp, hi1, hi2, hq, bind_ok]
  · rw [qv, i2v, i1v, pv, next]
    simp

theorem offset_eq (a : days_executor.image.CollectiveAlgorithm)
    (ph : days_executor.image.CollectivePhase) (sph : Phase) (h : phaseOf sph = ph) :
    ∃ o, scenario.compile.stages.owner_offset a ph = ok o ∧ o.val = offset (algOf a) sph := by
  subst h
  cases a <;> cases sph <;> simp [scenario.compile.stages.owner_offset, phaseOf, algOf, offset]

/-- The owner of the chunk a ring stage sends. -/
theorem owner_spec {layout : Layout} {k : Usize} {ring : List Nat}
    (a : days_executor.image.CollectiveAlgorithm) (sph : Phase) (n : U64) (r : U32) (s : U64)
    (hc : ChannelIs layout k ring n.val) (ho : orders n.val ring) (hn : n.val ≤ 2 ^ 31)
    (hph : sph ∈ (algOf a).phases) (hr : r.val < n.val) (hs1 : 1 ≤ s.val) (hs : s.val < n.val) :
    ∃ o, scenario.compile.stages.collective_stage_owner a (phaseOf sph) layout k (n, r) s = ok o ∧
      o.val = owner ring n.val (algOf a) sph r.val s.val := by
  have ha : (algOf a).phases ≠ [] := List.ne_nil_of_mem hph
  obtain ⟨p, hp, pv⟩ := hc.1 r hr
  have plt : p.val < n.val := by rw [pv]; exact posOf_lt ho hr
  obtain ⟨off, hoff, offv⟩ := offset_eq a (phaseOf sph) sph rfl
  have offle : off.val ≤ 2 := by rw [offv]; cases (algOf a) <;> cases sph <;> simp [offset]
  obtain ⟨i1, hi1, i1v⟩ := success (U64.add_spec (x := UScalar.cast .U64 p) (y := n) (by
    rw [U32.cast_U64_val_eq]; scalar_tac))
  obtain ⟨i2, hi2, i2v, _⟩ := success (U64.sub_spec (x := i1) (y := s) (by
    rw [i1v, U32.cast_U64_val_eq]; omega))
  obtain ⟨i4, hi4, i4v⟩ := success (U64.add_spec (x := i2) (y := off) (by
    rw [i2v, i1v, U32.cast_U64_val_eq]; scalar_tac))
  obtain ⟨w, hw, wv⟩ := success (U64.rem_spec i4 (y := n) (by omega))
  have wlt : w.val < n.val := by rw [wv]; exact Nat.mod_lt _ (by omega)
  have wcast : (UScalar.cast .U32 w).val = w.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
  obtain ⟨q, hq, qv⟩ := hc.2 (UScalar.cast .U32 w) (by rw [wcast]; exact wlt)
  refine ⟨UScalar.cast .U64 q, ?_, ?_⟩
  · simp [scenario.compile.stages.collective_stage_owner, hp, lift, hi1, hi2, hoff, hi4, hw, hq]
  · rw [U32.cast_U64_val_eq, qv, wcast, wv, i4v, i2v, i1v, U32.cast_U64_val_eq, pv, offv,
      owner_closed ho (algOf a) sph ha hph hr hs1 hs]

end CollectiveProof
