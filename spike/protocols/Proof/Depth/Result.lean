import Proof.Depth.Ecn
import Proof.Depth.Service

namespace DepthProof

open Aeneas Aeneas.Std Result RustDepth.scalar
open LeanGuard.Shared.Witness (Packet)
open LeanGuard.Days.LinkReplay (Packets)

private theorem after_prefix (store : Store) (packets : Packets) (node total : U64)
    (pre tail : List Entry) (n : Nat) (read : Reads store packets (pre ++ tail) total.val)
    (sum : depth packets pre total.val = .ok n) (fits : n ≤ U64.max) :
    ∃ value : U64, value.val = n ∧ Reads store packets tail n ∧
      run (ids (pre ++ tail)) store node total = run (ids tail) store node value := by
  induction pre generalizing total with
  | nil =>
    change Except.ok total.val = (Except.ok n : Except String _) at sum
    cases sum
    exact ⟨total, rfl, read, rfl⟩
  | cons entry pre ih =>
    rcases entry with ⟨id, hop⟩
    rw [List.cons_append, Reads] at read
    rw [depth_cons] at sum
    split at sum
    · contradiction
    rename_i p lookup
    have room := (depth_lower packets pre _ _ sum).trans fits
    have next := read.2 p lookup room
    obtain ⟨o, get, same⟩ := read.1
    cases o with
    | none => simp [lookup] at same
    | some r =>
      simp [lookup] at same
      have spec := U64.checked_add_bv_spec total r.descriptor.size_bytes
      cases add : U64.checked_add total r.descriptor.size_bytes with
      | none => rw [add] at spec; omega
      | some a =>
        rw [add] at spec
        have hv : a.val = total.val + p.bytes := by omega
        rw [← hv] at sum next
        obtain ⟨v, value, rest, runTail⟩ := ih a next sum
        refine ⟨v, value, rest, ?_⟩
        change run (id :: ids (pre ++ tail)) store node total = _
        simp [run_cons, get, add, runTail]

/-- Missing wins precisely when a fitting, present prefix reaches the
    missing entry. The unvisited suffix may even contain invalid lookups. -/
theorem unknown_iff (store : Store) (packets : Packets) (node total id : U64)
    (xs : List Entry) (read : Reads store packets xs total.val) :
    run (ids xs) store node total = ok (.Err (.UnknownPacket id)) ↔
      ∃ pre hop tail n, xs = pre ++ (id, hop) :: tail ∧
        depth packets pre total.val = .ok n ∧ n ≤ U64.max ∧ packets[id.val]? = none := by
  constructor
  · intro missing
    rcases fold_exact store packets node total xs read with
        ⟨_, done, _⟩ | ⟨pre, i, hop, tail, n, eq, sum, fits, err⟩
    · simp [done] at missing
    rw [missing] at err
    split at err
    · rename_i absent
      simp only [ok.injEq, core.result.Result.Err.injEq, ExecutionError.UnknownPacket.injEq] at err
      subst i
      exact ⟨pre, hop, tail, n, eq, sum, fits, absent⟩
    · simp at err
  rintro ⟨pre, hop, tail, n, rfl, sum, fits, absent⟩
  obtain ⟨v, _, rest, result⟩ := after_prefix store packets node total pre _ n read sum fits
  rw [Reads] at rest
  obtain ⟨o, get, same⟩ := rest.1
  cases o with
  | some _ => simp [absent] at same
  | none =>
    rw [result]
    change run (id :: ids tail) store node v = _
    simp [run_cons, get]

/-- A later missing entry does not invalidate an earlier checked overflow. -/
theorem overflow_prefix_iff (store : Store) (packets : Packets) (node total : U64)
    (xs : List Entry) (read : Reads store packets xs total.val) :
    run (ids xs) store node total = ok (.Err (.CounterOverflow node)) ↔
      ∃ pre id hop tail n p, xs = pre ++ (id, hop) :: tail ∧
        depth packets pre total.val = .ok n ∧ n ≤ U64.max ∧
        packets[id.val]? = some p ∧ U64.max < n + p.bytes := by
  constructor
  · intro overflow
    rcases fold_exact store packets node total xs read with
        ⟨_, done, _⟩ | ⟨pre, i, hop, tail, n, eq, sum, fits, err⟩
    · simp [done] at overflow
    rw [overflow] at err
    split at err
    · simp at err
    · rename_i p found
      exact ⟨pre, i, hop, tail, n, p, eq, sum, fits, found, err.1⟩
  rintro ⟨pre, id, hop, tail, n, p, rfl, sum, fits, found, over⟩
  obtain ⟨v, val, rest, result⟩ := after_prefix store packets node total pre _ n read sum fits
  rw [Reads] at rest
  obtain ⟨o, get, same⟩ := rest.1
  cases o with
  | none => simp [found] at same
  | some r =>
    simp [found] at same
    have spec := U64.checked_add_bv_spec v r.descriptor.size_bytes
    cases add : U64.checked_add v r.descriptor.size_bytes with
    | some _ => rw [add] at spec; omega
    | none =>
      rw [result]
      change run (id :: ids tail) store node v = _
      simp [run_cons, get, add]

end DepthProof
