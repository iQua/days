import Proof.Depth.Counter
import Batteries.Tactic.OpenPrivate

namespace DepthProof

open Aeneas Aeneas.Std Result RustDepth.scalar
open LeanGuard.Shared.Witness (Packet)
open LeanGuard.Days.LinkReplay (Queue Packets Position Pauses)
open LeanGuard.Days.MechanismEventLog.EcmpLog (Network)
open private LeanGuard.Days.LinkReplay.select LeanGuard.Days.LinkReplay.eligible
  from LeanGuard.Days.LinkReplay

private theorem find_mem (test : Position → Except String Bool) (xs : List Position)
    (pos : Position) (found : xs.findM? test = .ok (some pos)) : pos ∈ xs := by
  induction xs with
  | nil => simp [List.findM?, Pure.pure, Except.pure] at found
  | cons head tail ih =>
    rw [List.findM?.eq_2] at found
    cases h : test head with
    | error _ => rw [h] at found; contradiction
    | ok b =>
      rw [h] at found
      cases b with
      | false => exact List.mem_cons_of_mem head (ih found)
      | true =>
        change Except.ok (some head) = (Except.ok (some pos) : Except String _) at found
        cases found
        exact List.mem_cons_self

private theorem erase_split (xs : List Entry) (pos : Position) (mem : pos ∈ positions xs) :
    ∃ pre id hop tail, xs = pre ++ (id, hop) :: tail ∧ pos = (id.val, hop) ∧
      (positions xs).erase pos = positions (pre ++ tail) := by
  induction xs with
  | nil => contradiction
  | cons pair xs ih =>
    rcases pair with ⟨id, hop⟩
    change pos ∈ (id.val, hop) :: positions xs at mem
    by_cases hit : (id.val, hop) = pos
    · subst pos
      exact ⟨[], id, hop, xs, rfl, rfl, List.erase_cons_head ..⟩
    obtain ⟨pre, i, h, tail, eq, posEq, erased⟩ := ih ((List.mem_cons.mp mem).resolve_left
      (Ne.symm hit))
    refine ⟨(id, hop) :: pre, i, h, tail, by simp [eq], posEq, ?_⟩
    change ((id.val, hop) :: positions xs).erase pos = (id.val, hop) :: positions (pre ++ tail)
    rw [List.erase_cons_tail (by simpa using hit), erased]

private theorem selected (net : Network) (packets : Packets) (ps : Pauses)
    (id line : Nat) (q next : Queue) (pos : Position) (fifo : q.scheduler = .fifo)
    (chosen : LeanGuard.Days.LinkReplay.select net packets ps id line q = .ok (next, some pos)) :
    pos ∈ q.waiting ∧ next.waiting = q.waiting.erase pos := by
  simp only [LeanGuard.Days.LinkReplay.select, fifo] at chosen
  cases found : q.waiting.findM? (LeanGuard.Days.LinkReplay.eligible net packets ps id) with
  | error msg => rw [found] at chosen; contradiction
  | ok o =>
    rw [found] at chosen
    cases o with
    | none => simp [Bind.bind, Except.bind, Pure.pure, Except.pure] at chosen
    | some x =>
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq, Option.some.injEq] at chosen
      obtain ⟨rfl, rfl⟩ := chosen
      exact ⟨find_mem _ _ _ found, rfl⟩

/-- The waiting-list representation, prior sum and selected position
    suffice to recover the selected descriptor and a safe subtraction.
    The selected packet need not be at the head when a controller pauses
    a priority. This is a conditional result about the actual replay choice. -/
theorem fifo_service_refines (net : Network) (packets : Packets) (ps : Pauses)
    (store : Store) (node total : U64) (line : Nat) (q next : Queue)
    (pos : Position) (xs : List Entry) (waiting : q.waiting = positions xs)
    (fifo : q.scheduler = .fifo) (aligned : Aligned store packets xs)
    (prior : run (ids xs) store node 0#u64 = ok (.Ok total))
    (chosen : LeanGuard.Days.LinkReplay.select net packets ps node.val line q =
      .ok (next, some pos)) :
    ∃ pre id hop tail r p n, xs = pre ++ (id, hop) :: tail ∧ pos = (id.val, hop) ∧
      next.waiting = positions (pre ++ tail) ∧ fetch store id = ok (some r) ∧
      packets[id.val]? = some p ∧ p.bytes = r.descriptor.size_bytes.val ∧
      U64.checked_sub total r.descriptor.size_bytes = some n ∧
      n.val = total.val - p.bytes ∧ n.val + p.bytes = total.val ∧
      run (ids (pre ++ tail)) store node 0#u64 = ok (.Ok n) ∧
      depth packets (pre ++ tail) 0 = .ok n.val := by
  obtain ⟨mem, removed⟩ := selected net packets ps _ _ q next pos fifo chosen
  rw [waiting] at mem removed
  obtain ⟨pre, id, hop, tail, eq, posEq, erased⟩ := erase_split xs pos mem
  subst xs
  obtain ⟨o, get, sizes⟩ := aligned (id, hop) (by simp)
  change fetch store id = ok o at get
  change o.map (fun r => r.descriptor.size_bytes.val) = (packets[id.val]?).map Packet.bytes at sizes
  have known : ∃ p, packets[id.val]? = some p := by
    have done := (fold_iff _ _ _ _ _ _ aligned).mp prior
    rw [depth_append] at done
    cases partialSum : depth packets pre (0#u64).val with
    | error msg => rw [partialSum] at done; contradiction
    | ok n =>
      rw [partialSum] at done
      change depth packets ((id, hop) :: tail) n = .ok total.val at done
      rw [depth_cons] at done
      split at done
      · contradiction
      · exact ⟨_, by assumption⟩
  obtain ⟨p, hp⟩ := known
  rw [hp] at sizes
  cases o with
  | none => contradiction
  | some r =>
    have size : p.bytes = r.descriptor.size_bytes.val := (Option.some.inj sizes).symm
    obtain ⟨n, sub, balance, rerun⟩ :=
      service store packets node total id r.descriptor.size_bytes hop pre tail p hp size aligned prior
    have remaining : Aligned store packets (pre ++ tail) := by
      simp only [Aligned, List.forall_mem_append, List.forall_mem_cons] at aligned ⊢
      exact ⟨aligned.1, aligned.2.2⟩
    exact ⟨pre, id, hop, tail, r, p, n, rfl, posEq, removed.trans erased, get, hp, size,
      sub, by omega, balance, rerun, (fold_iff _ _ _ _ _ _ remaining).mp rerun⟩

end DepthProof
