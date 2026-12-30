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

private theorem config_cons (s : ReplayState) (r : Row) (rs : List Row) :
    keyed port (fun i => s.lastQueue[i]?) (fun a b => a.config = b.config) (r :: rs) ↔
    follows s.lastQueue[port r]? (fun a b => a.config = b.config) r ∧
    keyed port (fun i => (advance s r).lastQueue[i]?) (fun a b => a.config = b.config) rs := by
  rw [keyed_cons]
  refine and_congr_right fun h => forall_congr' fun i => ?_
  let before := if port r == i then some r else s.lastQueue[i]?
  let after := (advance s r).lastQueue[i]?
  have eq : before.map Row.config = after.map Row.config := by
    by_cases hi : port r = i
    · subst i
      cases hp : s.lastQueue[port r]? with
      | none => simp [before, after, advance, hp]
      | some p =>
        have hc := h p hp
        change p.config = r.config at hc
        by_cases drop : r.action.ramp = .drop <;>
          simp [before, after, advance, hp, drop, hc]
    · by_cases drop : r.action.ramp = .drop <;> cases hp : s.lastQueue[port r]? <;>
        simp [before, after, advance, Std.HashMap.getElem?_insert, hi, hp, drop]
  change chain before _ _ ↔ chain after _ _
  cases hb : before <;> cases ha : after <;> simp [hb, ha] at eq
  · rfl
  · cases history port i rs <;> simp [chain_cons, chain_nil, follows, eq]

private theorem point_cons (s : ReplayState) (r : Row) (rs : List Row) :
    keyed port (fun i => s.lastQueue[i]?.filter isSample) samePoint ((r :: rs).filter isSample) ↔
    (isSample r → follows (s.lastQueue[port r]?.filter isSample) samePoint r) ∧
    keyed port (fun i => (advance s r).lastQueue[i]?.filter isSample) samePoint (rs.filter isSample) := by
  by_cases h : r.action.ramp = .drop
  · have same (i : Nat × Nat) : (advance s r).lastQueue[i]?.filter isSample = s.lastQueue[i]?.filter isSample := by
      by_cases hi : port r = i
      · subst i
        cases hp : s.lastQueue[port r]? <;> simp [advance, hp, isSample, h]
      · cases hp : s.lastQueue[port r]? <;> simp [advance, hp, h, Std.HashMap.getElem?_insert, hi]
    have hk : isSample r = false := by simp [isSample, h]
    simp [hk, same]
  · have hk : isSample r = true := by simp [isSample, h]
    have pushed (i : Nat × Nat) : (advance s r).lastQueue[i]?.filter isSample =
        if port r == i then some r else s.lastQueue[i]?.filter isSample := by
      by_cases hi : port r = i <;> simp [advance, h, Std.HashMap.getElem?_insert, hi, hk]
    simp only [List.filter_cons, hk, ite_true, keyed_cons, pushed, forall_true_left]

def compatible (s : ReplayState) (rs : List Row) : Prop :=
  chain s.lastKey (· < ·) (rs.map key) ∧
  chain s.seed (· = ·) (rs.map Row.seed) ∧
  keyed port (fun id => s.lastQueue[id]?) (fun a b => a.config = b.config) rs ∧
  keyed port (fun id => s.lastQueue[id]?.filter isSample) samePoint (rs.filter isSample) ∧
  keyed Row.payloadId (fun id => s.seenPayloads[id]?.map Prod.snd) continues rs

theorem compatible_cons (s : ReplayState) (r : Row) (rs : List Row) :
    compatible s (r :: rs) ↔ ready s r ∧ compatible (advance s r) rs := by
  have pushed : ∀ i, (advance s r).seenPayloads[i]?.map Prod.snd =
      (if r.payloadId == i then some r else s.seenPayloads[i]?.map Prod.snd) := by
    intro i
    by_cases eq : r.payloadId = i <;> simp [advance, Std.HashMap.getElem?_insert, eq]
  unfold compatible
  rw [config_cons, point_cons]
  simp only [List.map_cons, chain_cons, keyed_cons, pushed, ready]
  constructor
  · rintro ⟨⟨k, ks⟩, ⟨z, zs⟩, ⟨c, cs⟩, ⟨p, ps⟩, h, hs⟩
    exact ⟨⟨k, z, c, p, h⟩, ks, zs, cs, ps, hs⟩
  · rintro ⟨⟨k, z, c, p, h⟩, ks, zs, cs, ps, hs⟩
    exact ⟨⟨k, ks⟩, ⟨z, zs⟩, ⟨c, cs⟩, ⟨p, ps⟩, h, hs⟩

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
  (∀ id, (history port id (rs.filter isSample)).IsChain samePoint) ∧
  ∀ id, (history Row.payloadId id rs).IsChain continues

theorem fresh_iff (rs : List Row) : compatible {} rs ↔ consistent rs := by
  simp [compatible, consistent, chain, keyed, List.isChain_map]

end EcnProof
