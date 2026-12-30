import Proof.Rendezvous.Messages
import Proof.Rendezvous.Timing

/-! Convert the wait of a lowered stage to actual keys. Intra-server messages keep
their algorithm position. Every other key has a physical task and connection. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec
open RustEndpoints.scenario.compile
open RustEndpoints.scenario.compile.rendezvous (Wait)
open CollectiveProof (PKeys SKey Stamp keysOf keys_push_spec u32 u32_of_val)

abbrev Positions := Nat → CollectiveStagePosition

def placeOf (pos : Positions) : Atom → rendezvous.StagePlace
  | .message i => .Message (pos i)
  | .chunk k t => .Chunk {
      connection := u32 k, chunk := u32 t.index,
      task := match t with
        | .cts _ => .Cts
        | .data _ => .Data
        | .copy _ => .Copy }

def address (stamp : Stamp) (pos : Positions) (a : Atom) : SKey :=
  .Collective stamp.collective stamp.duplicate_ordinal (placeOf pos a)

private theorem address_chunk (stamp : Stamp) (pos : Positions) (t : RTask) (k i : U32) :
    address stamp pos (.chunk k.val (taskOf t i.val)) =
      .Collective stamp.collective stamp.duplicate_ordinal
        (.Chunk { task := t, chunk := i, connection := k }) := by
  cases t <;> simp [address, placeOf, taskOf, RendezvousSpec.Task.index, u32_of_val]

theorem append_loop_spec (stamp : Stamp) (pos : Positions) (keys : PKeys)
    (t : RTask) (k stop i : U32)
    (room : (keysOf keys).length + (stop.val - i.val) < Usize.max) :
    ∃ out, rendezvous_join.Stamp.append_loop stamp keys t k stop i = ok out ∧
      keysOf out = keysOf keys ++
        (List.range' i.val (stop.val - i.val)).map
          (fun j => address stamp pos (.chunk k.val (taskOf t j))) := by
  rw [rendezvous_join.Stamp.append_loop.eq_def]
  by_cases lt : i < stop
  · have small : i.val < stop.val := lt
    obtain ⟨next, push, kv⟩ := keys_push_spec keys
      (address stamp pos (.chunk k.val (taskOf t i.val))) (by omega)
    rw [address_chunk] at push
    obtain ⟨j, add, jv⟩ := success (U32.add_spec (x := i) (y := 1#u32) (by
      have := stop.hBounds; simp at this; rw [U32.max_eq]; simp; omega))
    change j.val = i.val + 1 at jv
    obtain ⟨out, call, result⟩ := append_loop_spec stamp pos next t k stop j
      (by rw [kv, List.length_append, List.length_singleton]; omega)
    refine ⟨out, ?_, ?_⟩
    · simp only [lt, ite_true, stages.Stamp.key, bind_ok, push, add, call]
    · rw [result, kv, List.append_assoc, show stop.val - i.val = (stop.val - j.val) + 1 by omega,
        List.range'_succ, List.map_cons]
      simp [jv]
  · have done : stop.val ≤ i.val := Nat.le_of_not_lt lt
    exact ⟨keys, by rw [ite_eq_right lt], by simp [Nat.sub_eq_zero_of_le done]⟩
termination_by stop.val - i.val
decreasing_by omega

/-- The lookup used for a local message. No row is read for a routed wait. -/
def Present (rows : Slice FlowInput) (pos : Positions) (i : Nat) : Prop :=
  ∃ (h : i < rows.val.length) (s : CollectiveStageInput),
    rows.val[i].collective = some s ∧ s.position = pos i

theorem append_spec (stamp : Stamp) (pos : Positions) (keys : PKeys)
    (rows : Slice FlowInput) (w : Wait)
    (present : ∀ i, Atom.message i ∈ atomsOf w → Present rows pos i)
    (room : (keysOf keys).length + (atomsOf w).length < Usize.max) :
    ∃ out, rendezvous_join.Stamp.append stamp keys rows w = ok out ∧
      keysOf out = keysOf keys ++ (atomsOf w).map (address stamp pos) := by
  cases w with
  | Message i =>
    obtain ⟨lt, s, hit, pv⟩ := present i.val (by simp [atomsOf])
    have cv := cast_number i
    obtain ⟨row, read, rv⟩ := success (Slice.index_usize_spec rows (UScalar.cast .Usize i)
      (by rw [cv]; exact lt))
    have hc : row.collective = some s := by rw [rv]; simpa only [cv] using hit
    obtain ⟨out, push, result⟩ := keys_push_spec keys (address stamp pos (.message i.val))
      (by simpa [atomsOf] using room)
    refine ⟨out, ?_, by simpa [atomsOf] using result⟩
    simp only [rendezvous_join.Stamp.append, lift, bind_ok, read, hc, core.option.Option.as_ref,
      core.option.Option.unwrap, Result.ofOption, pv, stages.Stamp.message, stages.Stamp.key]
    exact push
  | Chunks t k first stop =>
    simpa only [rendezvous_join.Stamp.append, atomsOf, List.map_map, Function.comp_def] using
      append_loop_spec stamp pos keys t k stop first (by simpa [atomsOf] using room)

/-- Each pass over a wait slice appends all the named keys, in order. -/
private theorem append_from (stamp : Stamp) (pos : Positions) (keys : PKeys)
    (rows : Slice FlowInput) (v : Slice Wait) (i : Usize)
    (present : ∀ j, Atom.message j ∈ (v.val.drop i.val).flatMap atomsOf → Present rows pos j)
    (room : (keysOf keys).length + ((v.val.drop i.val).flatMap atomsOf).length < Usize.max) :
    ∃ out, rendezvous_join.Stamp.append_all_loop stamp keys rows v i = ok out ∧
      keysOf out = keysOf keys ++ ((v.val.drop i.val).flatMap atomsOf).map (address stamp pos) := by
  rw [rendezvous_join.Stamp.append_all_loop.eq_def]
  by_cases h : i.val < v.val.length
  · have lt : i < Slice.len v := by scalar_tac
    obtain ⟨w, hw, wv⟩ := success (Slice.index_usize_spec v i h)
    obtain ⟨j, add, jv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp at jv
    have cut : v.val.drop i.val = w :: v.val.drop j.val := by
      rw [wv, jv]; exact List.drop_eq_getElem_cons h
    simp only [cut, List.flatMap_cons, List.mem_append, List.length_append] at present room ⊢
    obtain ⟨ks, call, kv⟩ := append_spec stamp pos keys rows w
      (fun n hn => present n (.inl hn)) (by omega)
    have dec : v.val.length - j.val < v.val.length - i.val := by omega
    obtain ⟨out, tail, ov⟩ := append_from stamp pos ks rows v j (fun n hn => present n (.inr hn))
      (by rw [kv, List.length_append, List.length_map]; omega)
    exact ⟨out, by simp only [lt, ite_true, hw, bind_ok, call, add, tail],
      by rw [ov, kv, List.map_append, List.append_assoc]⟩
  · have ge : ¬ i < Slice.len v := by scalar_tac
    exact ⟨keys, by simp only [ge, ite_false], by simp [List.drop_of_length_le (Nat.le_of_not_lt h)]⟩
termination_by v.val.length - i.val
decreasing_by exact dec

theorem append_waits (stamp : Stamp) (pos : Positions) (keys : PKeys) (rows : Slice FlowInput)
    (v : alloc.vec.Vec Wait) (present : ∀ i, Atom.message i ∈ v.val.flatMap atomsOf → Present rows pos i)
    (room : (keysOf keys).length + (v.val.flatMap atomsOf).length < Usize.max) :
    ∃ out, rendezvous_join.Stamp.append_all stamp keys rows (alloc.vec.Vec.deref v) = ok out ∧
      keysOf out = keysOf keys ++ (v.val.flatMap atomsOf).map (address stamp pos) := by
  simpa [rendezvous_join.Stamp.append_all, deref_val] using
    append_from stamp pos keys rows (alloc.vec.Vec.deref v) 0#usize
      (by simpa [deref_val] using present) (by simpa [deref_val] using room)

/-- A rank in the specification names the same host in the compiler. -/
theorem host_at (key : CollectiveKey) (rank : U32) (i : Nat) (eq : rank.val = i)
    (lt : i < key.sources.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) key.sources
        (UScalar.cast .Usize rank) = ok key.sources.val[i]! := by
  have cast := U32.cast_Usize_val_eq rank
  rw [eq] at cast
  simpa only [cast] using CollectiveProof.vec_index_u64 key.sources (UScalar.cast .Usize rank)
    (by rw [cast]; exact lt)

/-- Only a stage that enters takes the parent's waits. The rank here is
the source of the physical stage, hence the receiver for a CTS. -/
def entryAt {G : Type} (GI : entries.Groups G) (plan : G) (key : CollectiveKey)
    (ranks : entries.AfterRanks) (o : Out) : Result (Answer CollectiveProof.Waits entries.Overflow) :=
  if o.entry then entries.entry GI plan key.after ranks (u32 o.source, key.sources.val[o.source]!)
  else ok (.Ok (.None, .None, 0#u64))

/-- An overflow from the parent group differs from an overflow of the combined sum. -/
def Joined (stamp : Stamp) (pos : Positions) (c : Config) (D : Exchange) (s : RStage)
    (start : Answer CollectiveProof.Waits entries.Overflow)
    (result : Answer CollectiveProof.Waits Refused) : Prop :=
  match start with
  | .Err _ => result = .Err .Join
  | .Ok (l, r, bytes) =>
    let n := bytes.val + load c D s.inbound.val
    match result with
    | .Ok (own, incoming, total) =>
      keysOf own = keysOf l ++ (s.local.val.flatMap atomsOf).map (address stamp pos) ∧
      keysOf incoming = keysOf r ++ (s.inbound.val.flatMap atomsOf).map (address stamp pos) ∧
      total.val = n
    | .Err .Bytes => 2 ^ 64 ≤ n
    | .Err _ => False

/-- Both wait lists follow the entry at the spec host. The byte check uses
the waits actually kept by the lowering, including any parent receipts. -/
theorem stage_waits {c : Config} {D : Exchange} (linked : Linked D) {s : RStage} {o : Out}
    (stage : Same c D s o) (mem : o ∈ D.outs c)
    (stamp : Stamp) (pos : Positions) (rows : Slice FlowInput)
    (present : ∀ i, D.Known c (.message i) → Present rows pos i)
    {G : Type} (GI : entries.Groups G) (plan : G) (key : CollectiveKey) (ranks : entries.AfterRanks)
    (source : o.source < key.sources.val.length) (start : Answer CollectiveProof.Waits entries.Overflow)
    (entry : entryAt GI plan key ranks o = ok start)
    (room : ∀ l r bytes, start = .Ok (l, r, bytes) →
      (keysOf l).length + (s.local.val.flatMap atomsOf).length < Usize.max ∧
      (keysOf r).length + (s.inbound.val.flatMap atomsOf).length < Usize.max) :
    ∃ result, rendezvous_join.Stamp.waits GI stamp rows s plan key ranks = ok result ∧
      Joined stamp pos c D s start result := by
  have host := host_at key s.source _ stage.ends.1 source
  have rank : u32 o.source = s.source := by rw [← stage.ends.1, u32_of_val]
  unfold entryAt at entry
  rw [rank] at entry
  cases start with
  | Err e =>
    have yes : o.entry = true := by
      cases h : o.entry <;> simp_all only [Bool.false_eq_true, ite_false, ok.injEq, reduceCtorEq]
    rw [ite_eq_left yes] at entry
    exact ⟨.Err .Join, by simp only [rendezvous_join.Stamp.waits, stage.entry, yes,
      ite_true, lift, bind_ok, host, entry], rfl⟩
  | Ok w =>
    obtain ⟨l, r, bytes⟩ := w
    obtain ⟨left, right⟩ := room l r bytes rfl
    obtain ⟨hl, hr⟩ := out_known linked mem
    obtain ⟨own, localCall, localKeys⟩ := append_waits stamp pos l rows s.local
      (fun i h => present i (hl _ (stage.own.sound _ h))) left
    obtain ⟨incoming, inboundCall, inboundKeys⟩ := append_waits stamp pos r rows s.inbound
      (fun i h => present i (hr _ (stage.incoming.sound _ h))) right
    rcases add_checked bytes s.inbound_bytes with ⟨total, add, value⟩ | ⟨add, value⟩
    · rw [stage.inboundBytes] at value
      refine ⟨.Ok (own, incoming, total), ?_, localKeys, inboundKeys, value⟩
      cases h : o.entry with
      | true =>
        rw [ite_eq_left h] at entry
        simp only [rendezvous_join.Stamp.waits, stage.entry, h, ite_true, lift, bind_ok, host,
          entry, uncurry_apply_pair, localCall, inboundCall, add, core.option.Option.ok_or, branch_ok]
      | false =>
        simp only [h, Bool.false_eq_true, ite_false, ok.injEq, core.result.Result.Ok.injEq,
          Prod.mk.injEq] at entry
        obtain ⟨rfl, rfl, rfl⟩ := entry
        simp only [rendezvous_join.Stamp.waits, stage.entry, h, Bool.false_eq_true, ite_false,
          lift, bind_ok, localCall, inboundCall, add, core.option.Option.ok_or, branch_ok]
    · rw [stage.inboundBytes] at value
      refine ⟨.Err .Bytes, ?_, value⟩
      have yes : o.entry = true := by
        cases h : o.entry with
        | true => rfl
        | false =>
          simp only [h, Bool.false_eq_true, ite_false, ok.injEq, core.result.Result.Ok.injEq,
            Prod.mk.injEq] at entry
          obtain ⟨rfl, rfl, rfl⟩ := entry
          have := s.inbound_bytes.hBounds
          rw [← stage.inboundBytes] at value
          simp at this value
          omega
      rw [ite_eq_left yes] at entry
      simp only [rendezvous_join.Stamp.waits, stage.entry, yes, ite_true, lift, bind_ok,
        host, entry, uncurry_apply_pair, localCall, inboundCall, add, core.option.Option.ok_or, branch_err, residual]

end RendezvousProof
