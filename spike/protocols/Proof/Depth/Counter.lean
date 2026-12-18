import Proof.Depth.Fold

namespace DepthProof

open Aeneas Aeneas.Std Result RustDepth.scalar
open LeanGuard.Shared.Witness (Packet)
open LeanGuard.Days.LinkReplay (Packets)

private def bump (bytes : Nat) : Except String Nat → Except String Nat
  | .error msg => .error msg
  | .ok n => .ok (n + bytes)

private theorem depth_shift (packets : Packets) (xs : List Entry) (total bytes : Nat) :
    depth packets xs (total + bytes) = bump bytes (depth packets xs total) := by
  induction xs generalizing total with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨id, hop⟩
    rw [depth_cons, depth_cons]
    split
    · rfl
    · rw [Nat.add_right_comm, ih]

private theorem depth_insert (packets : Packets) (id : U64) (hop total : Nat)
    (pre tail : List Entry) (p : Packet) (known : packets[id.val]? = some p) :
    depth packets (pre ++ (id, hop) :: tail) total =
      bump p.bytes (depth packets (pre ++ tail) total) := by
  rw [depth_append, depth_append]
  cases depth packets pre total with
  | error _ => rfl
  | ok n =>
    change depth packets ((id, hop) :: tail) n = bump p.bytes (depth packets tail n)
    rw [depth_cons, known]
    exact depth_shift packets tail n p.bytes

/-- Inline checked_add at scalar.rs:3297–3300,3622–3625 for admission
    at any position. A full rescan returns exactly the incremental word
    or the same overflow. -/
theorem admission (store : Store) (packets : Packets) (node total id bytes : U64)
    (hop : Nat) (pre tail : List Entry) (p : Packet)
    (known : packets[id.val]? = some p) (size : p.bytes = bytes.val)
    (aligned : Aligned store packets (pre ++ (id, hop) :: tail))
    (prior : run (ids (pre ++ tail)) store node 0#u64 = ok (.Ok total)) :
    let next := run (ids (pre ++ (id, hop) :: tail)) store node 0#u64
    match U64.checked_add total bytes with
    | none => next = ok (.Err (.CounterOverflow node))
    | some value => value.val = total.val + p.bytes ∧ next = ok (.Ok value) := by
  have priorAligned : Aligned store packets (pre ++ tail) := by
    simp only [Aligned, List.forall_mem_append, List.forall_mem_cons] at aligned ⊢
    exact ⟨aligned.1, aligned.2.2⟩
  rw [fold_iff store packets _ _ _ _ priorAligned] at prior
  have sum := depth_insert packets id hop (0#u64).val pre tail p known
  rw [prior, bump, size] at sum
  have spec := U64.checked_add_bv_spec total bytes
  cases add : U64.checked_add total bytes with
  | none =>
    rw [add] at spec
    exact (overflow_iff store packets node _ _ _ (aligned.reads _) sum).mpr spec
  | some a =>
    rw [add] at spec
    refine ⟨by omega, (fold_iff store packets node _ _ _ aligned).mpr ?_⟩
    rw [spec.2.1, sum]

/-- Inline checked_sub at scalar.rs:6476–6479,7722–7725. Any selected
    entry can be removed without underflow, and rescanning agrees. -/
theorem service (store : Store) (packets : Packets) (node total id bytes : U64)
    (hop : Nat) (pre tail : List Entry) (p : Packet)
    (known : packets[id.val]? = some p) (size : p.bytes = bytes.val)
    (aligned : Aligned store packets (pre ++ (id, hop) :: tail))
    (prior : run (ids (pre ++ (id, hop) :: tail)) store node 0#u64 = ok (.Ok total)) :
    ∃ value, U64.checked_sub total bytes = some value ∧
      value.val + p.bytes = total.val ∧
      run (ids (pre ++ tail)) store node 0#u64 = ok (.Ok value) := by
  rw [fold_iff store packets _ _ _ _ aligned, depth_insert packets id hop _ pre tail p known] at prior
  have nextAligned : Aligned store packets (pre ++ tail) := by
    simp only [Aligned, List.forall_mem_append, List.forall_mem_cons] at aligned ⊢
    exact ⟨aligned.1, aligned.2.2⟩
  cases smaller : depth packets (pre ++ tail) (0#u64).val with
  | error _ =>
    rw [smaller, bump] at prior
    contradiction
  | ok n =>
    simp only [smaller, bump, Except.ok.injEq] at prior
    have spec := U64.checked_sub_bv_spec total bytes
    cases sub : U64.checked_sub total bytes with
    | none => rw [sub] at spec; omega
    | some a =>
      rw [sub] at spec
      refine ⟨a, rfl, by omega, (fold_iff store packets node _ _ _ nextAligned).mpr ?_⟩
      rw [show a.val = n by omega, smaller]

end DepthProof
