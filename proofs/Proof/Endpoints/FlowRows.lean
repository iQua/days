import Proof.Endpoints.AssemblySpec
import Proof.Endpoints.Key
import Proof.Endpoints.Sample

namespace FlowProof

open Aeneas Aeneas.Std Result alloc.vec RustEndpoints.scenario.compile
  RustEndpoints.scenario.compile.flow_sets RustEndpoints.topos.build
  EndpointProof KeyProof FlowSpec

/-- The key, the independent descriptor fields and the two absent stage
sidecars are all part of the correspondence. -/
inductive Represents (rs : List RoceTrafficKey) : FlowInput → Row → Prop where
  | explicit {e k} (d : U64) : explicitKey rs e = some k →
      Represents rs ⟨.Explicit e d, e.source, e.target, e.priority, e.traffic, none, none⟩
        (.explicit k d.val)
  | member {e k} (d i x y : U64) : setKey rs e = some k →
      Represents rs ⟨.SetMember e d i x y, x, y, e.priority, e.traffic, none, none⟩
        (.member k d.val i.val (x.val, y.val))

/-- Publishing a batch preserves all earlier rows and their positions. -/
def Writes (rs : List RoceTrafficKey) (start finish : Vec FlowInput) (rows : List Row) : Prop :=
  ∃ added, finish.val = start.val ++ added ∧ List.Forall₂ (Represents rs) added rows

variable {rs : List RoceTrafficKey} {a b c : Vec FlowInput} {xs ys : List Row}

theorem Writes.empty : Writes rs a a [] := ⟨[], by simp, .nil⟩

theorem Writes.single {e row} (push : b.val = a.val ++ [e]) (r : Represents rs e row) :
    Writes rs a b [row] := ⟨[e], push, .cons r .nil⟩

theorem Writes.append (one : Writes rs a b xs) (two : Writes rs b c ys) :
    Writes rs a c (xs ++ ys) := by
  obtain ⟨l, left, rel⟩ := one
  obtain ⟨r, right, rel'⟩ := two
  refine ⟨l ++ r, by rw [right, left, List.append_assoc], ?_⟩
  clear left right
  induction rel with
  | nil => exact rel'
  | cons head _ ih => exact .cons head ih

theorem cast_host (i : Usize) : (UScalar.cast .U64 i).val = i.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 i
    (by rcases System.Platform.numBits_eq with h|h <;> simp [UScalarTy.numBits, h])

theorem read_at {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.length) :
    Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨_, run, rfl⟩ := Protocols.success (Slice.index_usize_spec v i h)
  exact run

private def remaining (k : SetKey) (d i : Nat) (pairs : List (Usize × Usize)) : List Row :=
  ((pairs.drop i).map fun p => (p.1.val, p.2.val)).mapIdx fun j p => .member k d (j+i) p

private theorem append_loop (semantic : FlowSetKey) (k : SetKey)
    (key : setKey rs semantic = some k) (d : U64) (pairs : Slice (Usize × Usize))
    (flows : Vec FlowInput) (i : Usize)
    (room : flows.length + (pairs.length - i.val) ≤ Usize.max) :
    ∃ out, append_members_loop flows semantic d pairs i = ok out ∧
      Writes rs flows out (remaining k d.val i.val pairs.val) := by
  rw [append_members_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val]
  by_cases h : i.val < pairs.length
  · let p := pairs.val[i.val]
    let x := UScalar.cast .U64 p.1
    let y := UScalar.cast .U64 p.2
    let j := UScalar.cast .U64 i
    let row : FlowInput :=
      ⟨.SetMember semantic d j x y, x, y, semantic.priority, semantic.traffic, none, none⟩
    have space : flows.length < Usize.max := by omega
    obtain ⟨a, push, pa⟩ := Protocols.success (Vec.push_spec flows row space)
    obtain ⟨next, add, hn⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize)
      (by scalar_tac))
    change next.val = i.val + 1 at hn
    have len : a.length = flows.length + 1 := by simp [pa]
    obtain ⟨out, run, tail⟩ := append_loop semantic k key d pairs a next (by omega)
    have head : Writes rs flows a [.member k d.val i.val (p.1.val, p.2.val)] := by
      have link : Represents rs row (.member k d.val j.val (x.val, y.val)) :=
        .member d j x y key
      simp only [x, y, j, cast_host] at link
      exact .single pa link
    refine ⟨out, ?_, ?_⟩
    · simp only [h, ↓reduceIte, read_at pairs i h, bind_ok, lift, add]
      change (do
        let a ← flows.push row
        append_members_loop a semantic d pairs next) = ok out
      rw [push, bind_ok]
      exact run
    · have both := head.append tail
      rw [hn] at both
      simp only [remaining, List.drop_eq_getElem_cons h, List.map_cons, List.mapIdx_cons,
        Nat.zero_add, List.singleton_append, p, Nat.add_assoc, Nat.add_comm 1] at both ⊢
      exact both
  · refine ⟨flows, by simp [h], ?_⟩
    have ge : pairs.val.length ≤ i.val := Nat.ge_of_not_lt h
    simpa only [remaining, List.drop_eq_nil_of_le ge, List.map_nil, List.mapIdx_nil] using
      (Writes.empty (rs := rs) (a := flows))
termination_by pairs.length - i.val
decreasing_by omega

/-- One dense member ordinal per actual pair, in exactly the order returned. -/
theorem append_refines (semantic : FlowSetKey) (k : SetKey)
    (key : setKey rs semantic = some k) (d : U64) (pairs : Vec (Usize × Usize))
    (flows : Vec FlowInput) (room : flows.length + pairs.length ≤ Usize.max) :
    ∃ out, append_members flows semantic d pairs.deref = ok out ∧
      Writes rs flows out (memberRows k d.val (members pairs)) := by
  have bound : flows.length + (pairs.deref.length - (0#usize).val) ≤ Usize.max := by
    change flows.length + (pairs.deref.val.length - 0) ≤ Usize.max
    rwa [Vec.deref, Slice.from_val, Nat.sub_zero]
  have result := append_loop semantic k key d pairs.deref flows 0#usize bound
  simp only [remaining, show (0#usize).val = 0 from rfl, List.drop_zero, Nat.add_zero,
    show pairs.deref.val = pairs.val by rw [Vec.deref, Slice.from_val]] at result
  exact result

end FlowProof
