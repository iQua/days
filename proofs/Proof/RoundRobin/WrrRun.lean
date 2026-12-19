import Proof.RoundRobin.Class
import Proof.RoundRobin.Guard

/-! Every executable WRR visit, including resetting a class on a miss.
The bound comes from the eligible slice, even with exhausted quotas. -/

namespace RoundProof.Wrr

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.Semantics
open RustTime.image RustTime.model RustTime.scalar

/-- The compiler lifts the winning increment out of the loop. Carry
the read and addition equations to the final write. -/
def Win (xs : Slice PacketDescriptor) (result : Pick)
    (run : Result (Vec U64 × Usize × Usize)) : Prop :=
  ∃ v c rank x count next, run = ok (v, c, rank) ∧
    xs.val[rank.val]? = some x ∧ v.index_usize c = ok count ∧ count + 1#u64 = ok next ∧
    result = (packet x, c.val, values (v.set c next))

theorem loop_refines (xs : Slice PacketDescriptor) (weights : Vec U64) (result : Pick)
    (fuel : Nat) (sent : Vec U64) (c : Usize)
    (width : sent.len.val = weights.len.val) (lt : c.val < weights.len.val)
    (hit : visit (modelHeads xs weights.len) (values weights).toArray weights.len.val fuel
      (values sent).toArray c.val = some result) :
    Win xs result (round_robin.wrr_loop weights sent xs weights.len c) := by
  induction fuel generalizing sent c with
  | zero => contradiction
  | succ fuel ih =>
    have ls : c.val < sent.len.val := lt.trans_eq width.symm
    obtain ⟨q, qget, qval⟩ := word weights c lt
    obtain ⟨s, sget, sval⟩ := word sent c ls
    obtain ⟨next, add, step, _, _⟩ := cursor_step c weights.len lt
    obtain ⟨j, rem, mod⟩ :=
      Protocols.success (Usize.rem_spec next (y := weights.len) (by omega))
    have bound : j.val < weights.len.val := mod ▸ Nat.mod_lt _ (by omega)
    have advance (miss : visit (modelHeads xs weights.len) (values weights).toArray
        weights.len.val fuel ((values sent).toArray.set! c.val 0)
        ((c.val + 1) % weights.len.val) = some result) :
        Win xs result (round_robin.wrr_loop weights (sent.set c 0#u64) xs weights.len j) := by
      apply ih _ j (by rwa [same_length]) bound
      rw [array_set sent c _ ls, mod, step]
      exact miss
    rw [visit, qval, sval] at hit
    rw [round_robin.wrr_loop]
    simp only [Vec.index_slice_index, Vec.index_mut_slice_index, Vec.index_mut_usize, bind_tc_ok, uncurry,
      sget, qget, add, rem, bind_ok, UScalar.lt_equiv]
    by_cases quota : s.val < q.val
    · rw [ite_eq_left quota] at hit ⊢
      obtain ⟨rank, run, found⟩ := head_refines xs weights.len c lt
      rw [run, bind_ok]
      cases rank with
      | none =>
        change modelHeads xs weights.len c.val = none at found
        rw [found] at hit
        exact advance hit
      | some rank =>
        obtain ⟨x, pos, eq⟩ := found
        obtain ⟨more, plus, count⟩ := quota_step s q quota
        refine ⟨sent, c, rank, x, s, more, rfl, pos, sget, plus, ?_⟩
        rw [eq] at hit
        have res := (Option.some.inj hit).symm
        rw [← @List.toList_toArray _ (values (sent.set c more)), array_set _ _ _ ls, count]
        exact res
    · rw [ite_eq_right quota] at hit ⊢
      exact advance hit

theorem wrr_refines (weights sent : Vec U64) (cursor node : U64) (xs : Slice PacketDescriptor)
    (valid : Valid (values weights) (values sent) cursor.val) (live : xs.val ≠ []) :
    ∃ rank x after, round_robin.wrr ⟨weights, sent, cursor⟩ xs node =
      ok (.Ok (some (rank, 0#u128)), after) ∧
      after.weights = weights ∧ xs.val[rank.val]? = some x ∧
      LeanGuard.Days.Semantics.Wrr.schedule 0 (values weights) (values sent) cursor.val
        (xs.val.map packet) =
        .ok (packet x, after.current_class.val, values after.packets_sent_in_round) := by
  obtain ⟨result, hit⟩ := two_cycles _ _ _ (xs.val.map packet) valid (by simpa using live)
  have model := schedule_refines 0 _ _ _ (xs.val.map packet) valid
  rw [hit, output] at model
  have bound := valid.1
  have width := valid.2.1
  rw [length_eq] at bound
  rw [length_eq, length_eq] at width
  rw [length_eq, ← narrow bound] at hit
  obtain ⟨v, c, rank, x, s, more, run, pos, get, plus, eq⟩ :=
    loop_refines xs weights result _ sent (UScalar.cast .Usize cursor) width
      (by rwa [narrow bound]) hit
  refine ⟨rank, x, ⟨weights, v.set c more, UScalar.cast .U64 c⟩, ?_, rfl, pos, ?_⟩
  · simp only [round_robin.wrr, guard_pass valid, bind_ok, ↓reduceIte, run, lift,
      Vec.index_mut_slice_index, Vec.index_mut_usize, bind_tc_ok, uncurry, get, plus]
  · simpa only [widen, eq] using model

end RoundProof.Wrr
