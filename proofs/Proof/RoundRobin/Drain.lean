import Proof.RoundRobin.Choice
import Proof.Pfc.HostRoleQueue
import Proof.Pfc.Ring

/-! Physical drain uses every remaining descriptor, including packets
whose priority is still paused. The split need not be at the front. -/

namespace RoundProof

open Aeneas Aeneas.Std Result LeanGuard.Days.Semantics
open Aeneas.Std.alloc.vec (Vec)
open RustTime.event RustTime.scalar
open PfcControl.HostRole

abbrev Lookup (T : Type) := core.ops.function.Fn T PayloadId (Option FlowId)

/-- The immutable payload table returns a packet's flow identifier. -/
def Reads {T : Type} (find : Lookup T) (ctx : T) (xs : List Packet) : Prop :=
  ∀ x ∈ xs, ∀ id : PayloadId, id.val = x.id →
    ∃ flow, find.call ctx id = ok (some flow) ∧ flow.val = x.flow

theorem physical_nonempty (xs : List Packet) (i : Nat) (x : Packet) (n c : Nat)
    (found : xs[i]? = some x) (unique : (xs.map Packet.id).Nodup) :
    (xs.eraseIdx i).any (fun p => packetClass p n == c) = Drr.nonempty n c x xs := by
  induction xs generalizing i with
  | nil => simp at found
  | cons a xs ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp unique
    cases i with
    | zero =>
      obtain rfl : a = x := Option.some.inj found
      simp only [List.eraseIdx_zero, Drr.nonempty, List.any_cons, bne_self_eq_false, Bool.false_and,
        Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne]
      exact ⟨fun ⟨p, mem, hit⟩ =>
        ⟨p, mem, fun same => absent (List.mem_map.mpr ⟨p, mem, same⟩), hit⟩,
        fun ⟨p, mem, _, hit⟩ => ⟨p, mem, hit⟩⟩
    | succ j =>
      have get : xs[j]? = some x := found
      have diff : a.id ≠ x.id := fun eq =>
        absent (List.mem_map.mpr ⟨x, List.mem_of_getElem? get, eq.symm⟩)
      simp only [List.eraseIdx_cons_succ, List.any_cons, ih j get unique,
        Drr.nonempty, bne_iff_ne.mpr diff, Bool.true_and]

variable {T Q : Type} {ops : pfc.host.Queue Q} {contents : Q → List PayloadId}
  {find : Lookup T} {ctx : T}

private theorem scan (q d : Vec U64) (c : Usize) (inside : c.val < q.len.val)
    (width : d.len.val = q.len.val) {xs : List Packet} (read : Reads find ctx xs)
    (fit : xs.length ≤ Usize.max) (l r : Slice PayloadId)
    (pieces : (l.val ++ r.val).map UScalar.val = xs.map Packet.id)
    (i : Usize) (bound : i.val ≤ xs.length) :
    round_robin.drain_loop find ctx q d c l r i =
      ok (if (xs.drop i.val).any (fun p => packetClass p q.len.val == c.val) then d
          else d.set c 0#u64) := by
  rw [round_robin.drain_loop]
  have equal : (l.val ++ r.val).length = xs.length := by
    simpa only [List.length_map] using congrArg List.length pieces
  have len : l.len.val + r.len.val = xs.length := by
    rw [Slice.len_val, Slice.len_val, Slice.length, Slice.length, ← List.length_append, equal]
  obtain ⟨n, sum, eq⟩ :=
    Protocols.success (Usize.add_spec (x := l.len) (y := r.len) (len ▸ fit))
  rw [len] at eq
  simp only [sum, bind_ok, UScalar.lt_equiv, eq]
  split
  case isFalse =>
    obtain ⟨_, get, _⟩ := word d c (by omega)
    have empty := List.drop_eq_nil_of_le (show xs.length ≤ i.val by omega)
    simp only [Vec.index_mut_slice_index, Vec.index_mut_usize, bind_tc_ok, bind_ok, uncurry, get,
      empty, List.any_nil, Bool.false_eq_true, ↓reduceIte]
  case isTrue =>
    rename_i more
    have k : i.val < (l.val ++ r.val).length := equal.symm ▸ more
    have get := PfcControl.Switch.at_refines PayloadId.Insts.CoreMarkerCopy l r i k
    have same : (l.val ++ r.val)[i.val].val = xs[i.val].id := by
      have h := congrArg (fun ys => ys[i.val]?) pieces
      simp only [List.getElem?_map, List.getElem?_eq_getElem k,
        List.getElem?_eq_getElem more, Option.map_some, Option.some.injEq] at h
      exact h
    obtain ⟨flow, lookup, correct⟩ := read _ (List.getElem_mem more) _ same
    obtain ⟨j, add, step⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at step
    obtain ⟨found, cls, mod⟩ := class_mod flow q.len (by omega)
    rw [correct] at mod
    have test : packetClass xs[i.val] q.len.val = found.val := mod.symm
    rw [List.drop_eq_getElem_cons more, List.any_cons, test]
    simp only [get, lookup, cls, bind_ok, UScalar.eq_equiv, add]
    by_cases hit : found.val = c.val
    · simp [hit]
    · simpa only [hit, ↓reduceIte, beq_eq_false_iff_ne.mpr hit, Bool.false_or, ← step] using
        scan q d c inside width read fit l r pieces j (by omega)
termination_by xs.length - i.val
decreasing_by omega

theorem drain_refines (Fair : Type) (kind : RoundSpec.Kind) (q d : Vec U64) (u : U64)
    {xs : List Packet} {i : Nat} {x : Packet} {rest : Q} (live : Drainable kind q d u)
    (read : Reads find ctx xs) (unique : (xs.map Packet.id).Nodup) (found : xs[i]? = some x)
    (deque : Deque ops contents rest)
    (ids : (contents rest).map UScalar.val = (xs.eraseIdx i).map Packet.id) :
    ∃ d', round_robin.drain ops find (wrap Fair kind q d u) rest ctx =
      ok (wrap Fair kind q d' u) ∧ profile kind q d' u = afterDrain kind q d u x xs := by
  cases kind with
  | wrr => exact ⟨d, rfl, rfl⟩
  | drr =>
    obtain ⟨lt, width⟩ := live rfl
    let c := UScalar.cast .Usize u
    have eq : c.val = u.val := narrow lt
    obtain ⟨v, get, val⟩ := word d c (by omega)
    simp only [round_robin.drain, wrap, lift, bind_ok, Vec.index_slice_index,
      show UScalar.cast .Usize u = c from rfl, get]
    split
    case isTrue =>
      rename_i zero
      rw [eq, List.getElem!_toArray, getElem!_pos _ _ (by rw [length_eq]; omega), zero] at val
      rw [show (0#u64).val = 0 from rfl] at val
      refine ⟨d, rfl, ?_⟩
      simp only [afterDrain, profile, retained]
      split <;> simp [← val]
    case isFalse =>
      obtain ⟨l, r, slices, pieces⟩ := deque.slices
      have fit : (xs.eraseIdx i).length ≤ Usize.max := by
        have length := congrArg List.length ids
        simp only [List.length_map] at length
        rw [← length]
        exact deque.fits
      have reads : Reads find ctx (xs.eraseIdx i) :=
        fun p mem => read p (List.mem_of_mem_eraseIdx mem)
      have run := scan q d c (by omega) width reads fit l r (by rw [pieces, ids]) 0#usize (by simp)
      simp only [slices, bind_ok, uncurry, run]
      refine ⟨_, rfl, ?_⟩
      simp only [show (0#usize).val = 0 by simp, List.drop_zero, eq,
        physical_nonempty xs i x _ _ found unique, afterDrain, profile, retained]
      split <;> simp [values_set, eq]

end RoundProof
