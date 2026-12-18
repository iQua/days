import Proof.Depth.Step
import LeanGuard.Days.LinkReplay

namespace DepthProof

open Aeneas Aeneas.Std Result RustDepth.scalar
open LeanGuard.Shared.Witness (Packet)
open LeanGuard.Days.LinkReplay (Queue Packets Position lookup)

/-- A word payload and its witness hop. The hop plays no role in the sum. -/
abbrev Entry := U64 × Nat

def positions (xs : List Entry) : List Position := xs.map fun (id, hop) => (id.val, hop)

def ids (xs : List Entry) : List U64 := xs.map Prod.fst

/-- The exact inner fold from LinkReplay.replay, lines 331–334. -/
def depth (packets : Packets) (xs : List Entry) (total : Nat) : Except String Nat :=
  (positions xs).foldlM (fun n (i, _) =>
    return n + (← lookup packets i "queue packet").bytes) total

/-- Only per-lookup presence and byte counts matter. In particular, absence
    in both tables is allowed. The store lookup itself must terminate. -/
def Agrees (store : Store) (packets : Packets) (id : U64) : Prop :=
  ∃ o, fetch store id = ok o ∧
    o.map (fun p => p.descriptor.size_bytes.val) = (packets[id.val]?).map Packet.bytes

abbrev Aligned (store : Store) (packets : Packets) (xs : List Entry) : Prop :=
  ∀ x ∈ xs, Agrees store packets x.1

/-- Agreement up to the first failing step. Nothing is required from
    a store lookup after an absent descriptor or checked overflow. -/
def Reads (store : Store) (packets : Packets) : List Entry → Nat → Prop
  | [], _ => True
  | (id, _) :: rest, n =>
    Agrees store packets id ∧ ∀ p, packets[id.val]? = some p →
      n + p.bytes ≤ U64.max → Reads store packets rest (n + p.bytes)

theorem Aligned.reads {store : Store} {packets : Packets} {xs : List Entry}
    (h : Aligned store packets xs) (n : Nat) : Reads store packets xs n := by
  induction xs generalizing n with
  | nil => trivial
  | cons pair xs ih =>
    rcases pair with ⟨id, hop⟩
    rw [Aligned, List.forall_mem_cons] at h
    exact ⟨h.1, fun _ _ _ => ih h.2 _⟩

theorem small_agrees_iff (xs : alloc.vec.Vec ResidentPacket) (packets : Packets) (id : U64) :
    Agrees (.Small xs) packets id ↔
      (xs.val.find? fun r => r.descriptor.id = id).map (fun r => r.descriptor.size_bytes.val) =
        (packets[id.val]?).map Packet.bytes := by
  simp only [Agrees, small_lookup, ok.injEq, exists_eq_left']

theorem large_agrees_iff (s : RustDepth.packet_store.Slab ResidentPacket)
    (packets : Packets) (id : U64) {answer : Option Nat}
    (shift : s.shift.val < 64)
    (path : DepthStoreProof.Probe s.buckets.val id (DepthStoreProof.home id s.shift) answer) :
    Agrees (.Large s) packets id ↔
      ∃ o, DepthStoreProof.resolve s answer = ok o ∧
        o.map (fun r => r.descriptor.size_bytes.val) = (packets[id.val]?).map Packet.bytes := by
  rw [Agrees, large_lookup s id shift path]

theorem depth_cons (packets : Packets) (id : U64) (hop : Nat) (xs : List Entry) (total : Nat) :
    depth packets ((id, hop) :: xs) total =
      match packets[id.val]? with
      | none => .error s!"missing queue packet {repr id.val}"
      | some p => depth packets xs (total + p.bytes) := by
  cases h : packets[id.val]? <;>
    simp [depth, positions, List.foldlM_cons, lookup, h, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  rfl

theorem depth_append (packets : Packets) (pre rest : List Entry) (total : Nat) :
    depth packets (pre ++ rest) total =
      (do let n ← depth packets pre total; depth packets rest n) := by
  simp only [depth, positions, List.map_append, List.foldlM_append]

theorem depth_lower (packets : Packets) (xs : List Entry) (total n : Nat)
    (done : depth packets xs total = .ok n) : total ≤ n := by
  induction xs generalizing total with
  | nil =>
    change Except.ok total = (Except.ok n : Except String Nat) at done
    cases done
    exact Nat.le_refl _
  | cons entry rest ih =>
    rcases entry with ⟨id, hop⟩
    rw [depth_cons] at done
    split at done
    · contradiction
    · exact (Nat.le_add_right _ _).trans (ih _ done)

/-- First-error semantics with an exact successful prefix. Missing entries
    and overflow can occur in the same input, in either order. -/
theorem fold_exact (store : Store) (packets : Packets) (node total : U64) (xs : List Entry)
    (aligned : Reads store packets xs total.val) :
    let result := run (ids xs) store node total
    (∃ n, result = ok (.Ok n) ∧ depth packets xs total.val = .ok n.val) ∨
      ∃ pre id hop rest n, xs = pre ++ (id, hop) :: rest ∧
        depth packets pre total.val = .ok n ∧ n ≤ U64.max ∧
        match packets[id.val]? with
        | none => result = ok (.Err (.UnknownPacket id))
        | some p => U64.max < n + p.bytes ∧ result = ok (.Err (.CounterOverflow node)) := by
  dsimp only
  induction xs generalizing total with
  | nil => exact .inl ⟨total, rfl, rfl⟩
  | cons entry xs ih =>
    rcases entry with ⟨id, hop⟩
    rw [Reads] at aligned
    obtain ⟨o, fetchId, same⟩ := aligned.1
    change fetch store id = ok o at fetchId
    change o.map (fun p => p.descriptor.size_bytes.val) =
      (packets[id.val]?).map Packet.bytes at same
    have head : ids ((id, hop) :: xs) = id :: ids xs := rfl
    rw [head, run_cons, fetchId, bind_ok]
    have bound : total.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max total
    cases lookupId : packets[id.val]? with
    | none =>
      cases o with
      | some p => simp [lookupId] at same
      | none =>
        right
        refine ⟨[], id, hop, xs, total.val, rfl, rfl, bound, ?_⟩
        rw [lookupId]
    | some p =>
      cases o with
      | none => simp [lookupId] at same
      | some packet =>
        dsimp only
        simp [lookupId] at same
        have spec := U64.checked_add_bv_spec total packet.descriptor.size_bytes
        cases add : U64.checked_add total packet.descriptor.size_bytes with
        | none =>
          rw [add] at spec
          right
          refine ⟨[], id, hop, xs, total.val, rfl, rfl, bound, ?_⟩
          rw [lookupId]
          exact ⟨by omega, rfl⟩
        | some a =>
          rw [add] at spec
          have val : a.val = total.val + p.bytes := by omega
          have more := aligned.2 p lookupId (by omega)
          rw [← val] at more
          rcases ih a more with ⟨n, result, done⟩ | ⟨pre, i, h, rest, n, eq, ok, fits, err⟩
          · exact .inl ⟨n, result, by simpa only [depth_cons, lookupId, ← val] using done⟩
          · right
            refine ⟨(id, hop) :: pre, i, h, rest, n, by simp [eq], ?_, fits, err⟩
            simpa only [depth_cons, lookupId, ← val] using ok

/-- For each successful machine word, the unbounded witness fold has
    exactly that value, and conversely. -/
theorem reads_iff (store : Store) (packets : Packets) (node total n : U64)
    (xs : List Entry) (aligned : Reads store packets xs total.val) :
    run (ids xs) store node total = ok (.Ok n) ↔ depth packets xs total.val = .ok n.val := by
  rcases fold_exact store packets node total xs aligned with
      ⟨word, run, done⟩ | ⟨pre, id, hop, tail, before, eq, prior, _, err⟩
  · simp [run, done, UScalar.eq_equiv]
  constructor
  · intro result
    rw [result] at err
    split at err <;> simp at err
  · intro done
    rw [eq, depth_append, prior] at done
    change depth packets ((id, hop) :: tail) before = .ok n.val at done
    rw [depth_cons] at done
    split at err <;> rename_i present <;> rw [present] at done
    · contradiction
    · have lower := depth_lower packets tail _ _ done
      have bound : n.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max n
      omega

theorem fold_iff (store : Store) (packets : Packets) (node total n : U64)
    (xs : List Entry) (aligned : Aligned store packets xs) :
    run (ids xs) store node total = ok (.Ok n) ↔ depth packets xs total.val = .ok n.val :=
  reads_iff store packets node total n xs (aligned.reads _)

/-- Agreement with the exact initialization expression used for a
    queue at LinkReplay.lean:331–334. -/
theorem replay_iff (store : Store) (packets : Packets) (node n : U64) (xs : List Entry)
    (q : Queue) (queue : q.waiting = positions xs) (aligned : Reads store packets xs 0) :
    run (ids xs) store node 0#u64 = ok (.Ok n) ↔
      q.waiting.foldlM (fun depth (i, _) =>
        return depth + (← lookup packets i "queue packet").bytes) 0 = .ok n.val := by
  rw [queue]
  exact reads_iff store packets node 0#u64 n xs aligned

theorem unknown_packet (store : Store) (packets : Packets) (node total id : U64)
    (xs : List Entry) (aligned : Reads store packets xs total.val)
    (missing : run (ids xs) store node total = ok (.Err (.UnknownPacket id))) :
    depth packets xs total.val = .error s!"missing queue packet {repr id.val}" := by
  rcases fold_exact store packets node total xs aligned with
      ⟨word, run, _⟩ | ⟨pre, i, hop, tail, before, eq, prior, _, err⟩
  · simp [run] at missing
  rw [missing] at err
  split at err
  · rename_i absent
    simp only [ok.injEq, core.result.Result.Err.injEq, ExecutionError.UnknownPacket.injEq] at err
    rw [eq, depth_append, prior]
    change depth packets ((i, hop) :: tail) before = _
    rw [depth_cons, absent, err]
  · simp at err

/-- If all witness lookups succeed, exceeding the word bound is exactly
    the domain on which the Rust closure reports this node's overflow. -/
theorem overflow_iff (store : Store) (packets : Packets) (node total : U64)
    (xs : List Entry) (n : Nat) (aligned : Reads store packets xs total.val)
    (known : depth packets xs total.val = .ok n) :
    run (ids xs) store node total = ok (.Err (.CounterOverflow node)) ↔ U64.max < n := by
  rcases fold_exact store packets node total xs aligned with
      ⟨word, run, done⟩ | ⟨pre, id, hop, tail, before, eq, prior, _, err⟩
  · rw [done, Except.ok.injEq] at known
    have bound : word.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max word
    simp [run, ← known, Nat.not_lt_of_le bound]
  rw [eq, depth_append, prior] at known
  change depth packets ((id, hop) :: tail) before = .ok n at known
  rw [depth_cons] at known
  split at err <;> rename_i present <;> rw [present] at known
  · contradiction
  · have lower := depth_lower packets tail _ _ known
    exact iff_of_true err.2 (by omega)

end DepthProof
