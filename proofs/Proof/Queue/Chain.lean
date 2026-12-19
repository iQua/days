import Proof.Queue.Step

namespace EcnProof

open LeanGuard.Shared LeanGuard.Days.AqmEventLog

private def chain (prev : Option α) (rel : α → α → Prop) (xs : List α) :=
  (prev.toList ++ xs).IsChain rel

private theorem chain_cons (prev : Option α) (rel : α → α → Prop) (x : α) (xs : List α) :
    chain prev rel (x :: xs) ↔ follows prev rel x ∧ chain (some x) rel xs := by
  cases prev <;> simp [chain, follows, List.isChain_cons_cons]

private theorem chain_nil (prev : Option α) (rel : α → α → Prop) : chain prev rel [] := by
  cases prev <;> simp [chain]

def history [BEq α] (index : Row → α) (id : α) (rs : List Row) :=
  rs.filter (fun r => index r == id)

private def keyed [BEq α] (index : Row → α) (prev : α → Option Row) (rel : Row → Row → Prop)
    (rs : List Row) := ∀ id, chain (prev id) rel (history index id rs)

private theorem keyed_cons [BEq α] [LawfulBEq α] (index : Row → α) (prev : α → Option Row)
    (rel : Row → Row → Prop) (r : Row) (rs : List Row) :
    keyed index prev rel (r :: rs) ↔ follows (prev (index r)) rel r ∧
      keyed index (fun id => if index r == id then some r else prev id) rel rs := by
  constructor
  · intro h
    have same := h (index r)
    simp only [history, List.filter_cons, beq_self_eq_true, ite_true, chain_cons] at same
    refine ⟨same.1, ?_⟩
    intro id
    by_cases eq : index r = id
    · subst id
      simpa only [history, beq_self_eq_true, ite_true] using same.2
    · simpa [history, eq] using h id
  · rintro ⟨next, tail⟩ id
    by_cases eq : index r = id
    · subst id
      simp only [history, List.filter_cons, beq_self_eq_true, ite_true, chain_cons]
      exact ⟨next, by simpa only [history, beq_self_eq_true, ite_true] using tail (index r)⟩
    · simpa [history, eq] using tail id

def compatible (s : ReplayState) (rs : List Row) : Prop :=
  chain s.lastKey (· < ·) (rs.map key) ∧
  chain s.seed (· = ·) (rs.map Row.seed) ∧
  keyed port (fun id => s.lastQueue[id]?) (fun a b => a.config = b.config) rs ∧
  keyed Row.payloadId (fun id => s.seenPayloads[id]?.map Prod.snd) continues rs

theorem compatible_cons (s : ReplayState) (r : Row) (rs : List Row) :
    compatible s (r :: rs) ↔ ready s r ∧ compatible (advance s r) rs := by
  have pushed : ∀ i, (advance s r).seenPayloads[i]?.map Prod.snd =
      (if r.payloadId == i then some r else s.seenPayloads[i]?.map Prod.snd) := by
    intro i
    by_cases eq : r.payloadId = i <;> simp [advance, Std.HashMap.getElem?_insert, eq]
  unfold compatible
  simp only [List.map_cons, chain_cons, keyed_cons, pushed, ready]
  simp only [advance,
    Std.HashMap.getElem?_insert, and_assoc, and_left_comm]

def passes (s : ReplayState) (rs : List Row) : Prop :=
  ∃ out, TraceSpec.replayM traceSpec s rs = .ok out

theorem passes_iff (s : ReplayState) (rs : List Row) :
    passes s rs ↔ compatible s rs ∧ ∀ r ∈ rs, checkRow decision r = .ok () := by
  induction rs generalizing s with
  | nil =>
    have empty : passes s [] := ⟨s, rfl⟩
    simp [empty, compatible, keyed, history, chain_nil]
  | cons r rs ih =>
    have split : passes s (r :: rs) ↔ ∃ out, stepRow s r = .ok out ∧ passes out rs := by
      simp only [passes, TraceSpec.replayM, traceSpec]
      cases stepRow s r <;> simp
    rw [split, compatible_cons, List.forall_mem_cons]
    simp only [step_iff, ih]
    constructor
    · rintro ⟨_, ⟨ok, ready, rfl⟩, order, rest⟩
      exact ⟨⟨ready, order⟩, ok, rest⟩
    · rintro ⟨⟨ready, order⟩, ok, rest⟩
      exact ⟨_, ⟨ok, ready, rfl⟩, order, rest⟩

def consistent (rs : List Row) : Prop :=
  rs.IsChain (fun a b => key a < key b) ∧
  rs.IsChain (fun a b => a.seed = b.seed) ∧
  (∀ id, (history port id rs).IsChain (fun a b => a.config = b.config)) ∧
  ∀ id, (history Row.payloadId id rs).IsChain continues

theorem fresh_iff (rs : List Row) : compatible {} rs ↔ consistent rs := by
  simp [compatible, consistent, chain, keyed, List.isChain_map]

end EcnProof
