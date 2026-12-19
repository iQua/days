import Proof.Endpoints.Spec

namespace EndpointSpec

private theorem rotation_perm (order : List Nat) :
    (order.drop (order.length / 2) ++ order.take (order.length / 2)).Perm order := by
  apply List.perm_append_comm.trans
  rw [List.take_append_drop]

theorem stride_length {order : List Nat} {k : Nat} (enough : k ≤ order.length) :
    (stride order k).length = k := by
  rw [stride, List.length_take, List.length_zip, (rotation_perm order).length_eq,
    Nat.min_self, Nat.min_eq_left enough]

/-- In the rotated column, the first segment has length n − ⌊n/2⌋ even when n is odd. -/
private theorem offset {i n : Nat} (h : i < n) :
    (i + n / 2) % n = if i < n - n / 2 then n / 2 + i else i - (n - n / 2) := by
  split
  · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem stride_get {order : List Nat} {k i : Nat} (enough : k ≤ order.length) (h : i < k) :
    (stride order k)[i]? = some (order[i]'(by omega),
      order[(i + order.length / 2) % order.length]'(Nat.mod_lt _ (by omega))) := by
  have hi := Nat.lt_of_lt_of_le h enough
  rw [stride, List.getElem?_take_of_lt h, List.getElem?_zip_eq_some]
  refine ⟨List.getElem?_eq_getElem hi, ?_⟩
  rw [← List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)), offset hi,
    List.getElem?_append, List.length_drop]
  split
  · exact List.getElem?_drop
  · exact List.getElem?_take_of_lt (by omega)

theorem stride_succ {order : List Nat} {k : Nat} (enough : k < order.length) :
    stride order (k + 1) = stride order k ++ [(order[k],
      order[(k + order.length / 2) % order.length]'(Nat.mod_lt _ (by omega)))] := by
  have last := stride_get (k := k + 1) enough (Nat.lt_succ_self k)
  rw [stride, List.getElem?_take_of_succ] at last
  rw [stride, List.take_add_one, last]
  rfl

theorem distinct_stride {hosts order : List Nat} {k : Nat}
    (ids : hosts.Nodup) (perm : order.Perm hosts) (two : 2 ≤ hosts.length)
    (enough : k ≤ hosts.length) : Distinct hosts order k (stride order k) := by
  rw [← perm.length_eq] at two enough
  have unique := ids.perm perm.symm
  have rotated := rotation_perm order
  refine ⟨⟨stride_length enough, ?_⟩, perm, rfl, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
    rw [stride_length enough] at lt
    rw [stride_get enough lt, Option.some.injEq] at hi
    subst p
    refine ⟨perm.mem_iff.mp (List.getElem_mem _), perm.mem_iff.mp (List.getElem_mem _), ?_⟩
    intro eq
    have same := unique.getElem_inj.mp eq
    rw [offset (Nat.lt_of_lt_of_le lt enough)] at same
    split at same <;> omega
  · rw [stride, List.map_take, List.map_fst_zip (Nat.le_of_eq rotated.length_eq.symm)]
    exact unique.sublist (List.take_sublist _ _)
  · rw [stride, List.map_take, List.map_snd_zip (Nat.le_of_eq rotated.length_eq)]
    exact (unique.perm rotated.symm).sublist (List.take_sublist _ _)

end EndpointSpec
