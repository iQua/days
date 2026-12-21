import Proof.Broadcast.Volume
import Proof.Collective.DependencySpec

/-! The group dependency table stores the root followed by the channel
orders. Each row has exactly the rank count, which fixes the split. -/

namespace BroadcastCompiler

open BroadcastSpec DependencySpec

def parameters (p : Profile) : List Nat := p.root :: p.rings.flatten

private theorem rows_length (n : Nat) (rows : List (List Nat))
    (size : ∀ row ∈ rows, row.length = n) :
    rows.flatten.length = rows.length * n := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have head := size row List.mem_cons_self
    have tail := ih (fun r hr => size r (List.mem_cons_of_mem _ hr))
    simp only [List.flatten_cons, List.length_append, head, tail, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

private theorem row_at (n : Nat) (rows : List (List Nat))
    (size : ∀ row ∈ rows, row.length = n) (k : Nat) (hk : k < rows.length) :
    (rows.flatten.drop (k*n)).take n = rows[k] := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons row rows ih =>
    have head := size row List.mem_cons_self
    rw [List.flatten_cons]
    cases k with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      exact head ▸ List.take_left
    | succ k =>
      simp only [List.getElem_cons_succ]
      rw [Nat.succ_mul, Nat.add_comm, ← head, ← List.drop_drop, List.drop_left, head]
      exact ih (fun r hr => size r (List.mem_cons_of_mem _ hr)) k (by simpa using hk)

theorem broadcastProfile_eq {p : Profile} (h : p.valid = true)
    {C : CollectiveSpec.Collective} (n : C.n = p.ranks) (t : C.total = p.total)
    (ps : C.pairs = parameters p) : broadcastProfile C = p := by
  have size : ∀ row ∈ p.rings, row.length = p.ranks :=
    fun row hm => ring_length (((valid_iff p).mp h).2 row hm)
  have len : p.rings.flatten.length / p.ranks = p.rings.length := by
    rw [rows_length _ _ size, Nat.mul_div_cancel _ (ranks_pos h)]
  have rings : (List.range p.rings.length).map
      (fun k => (p.rings.flatten.drop (k*p.ranks)).take p.ranks) = p.rings := by
    apply List.ext_getElem (by simp)
    intro k _ hk
    simp only [List.getElem_map, List.getElem_range]
    exact row_at _ _ size k hk
  simp only [broadcastProfile, ps, parameters, List.tail_cons, List.headD_cons, n, t, len, rings]

end BroadcastCompiler
