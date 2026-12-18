import Proof.Tcp.Decode

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

def snapshotState (r : Row) : FlowState :=
  ⟨r.nodeId, r.algorithm, r.mssBytes, r.after⟩

def continues (old : Option FlowState) (r : Row) : Prop :=
  match old with
  | none => r.before = initialSnapshot r.algorithm r.mssBytes
  | some p => p.owner = r.nodeId ∧ p.algorithm = r.algorithm ∧
    p.mssBytes = r.mssBytes ∧ p.snapshot = r.before

def allowed (old : Option FlowState) (r : Row) : Prop :=
  continues old r ∧ checkRowDomain r = .ok () ∧
  checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.before = .ok () ∧
  checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.after = .ok () ∧ totalTransition r

def logged (old : Option FlowState) : List Row → Prop
  | [] => True
  | r :: rs => allowed old r ∧ logged (some (snapshotState r)) rs

def flowRows (id : Nat) (rs : List Row) : List Row :=
  rs.filter (fun r => r.flowId == id)

def ordered (last : Option CanonicalEventKey) : List Row → Prop
  | [] => True
  | r :: rs =>
    (∀ k, last = some k → eventKeyLt k (key r) = true) ∧ ordered (some (key r)) rs

def passes (s : ReplayState) (rows : List Row) : Prop :=
  ∃ x, TraceSpec.replayM Total.traceSpec s rows = .ok x

theorem passes_cons (s : ReplayState) (r : Row) (rs : List Row) :
    passes s (r :: rs) ↔
      (∀ k, s.lastKey = some k → eventKeyLt k (key r) = true) ∧
      allowed s.flows[r.flowId]? r ∧ passes (advance s r) rs := by
  have step : Total.stepRow s r = .ok (advance s r) ↔
      (∀ k, s.lastKey = some k → eventKeyLt k (key r) = true) ∧ allowed s.flows[r.flowId]? r := by
    rw [total_row_iff]
    simp only [ready, allowed, continues, true_and, and_assoc, and_left_comm, and_comm]
    rfl
  have run : passes s (r :: rs) ↔ ∃ u, Total.stepRow s r = .ok u ∧ passes u rs := by
    simp only [passes, TraceSpec.replayM]
    simp only [Total.traceSpec]
    cases Total.stepRow s r <;> simp
  rw [run, ← and_assoc, ← step]
  constructor
  · rintro ⟨u, ok, tail⟩
    have eq := ((total_row_iff _ _ _).mp ok).2.2.2.2
    exact ⟨eq.symm ▸ ok, eq.symm ▸ tail⟩
  · exact fun ⟨ok, tail⟩ => ⟨_, ok, tail⟩

theorem by_flow (s : ReplayState) (rs : List Row) :
    passes s rs ↔ ordered s.lastKey rs ∧ ∀ id, logged s.flows[id]? (flowRows id rs) := by
  induction rs generalizing s with
  | nil =>
    simp only [ordered, flowRows, List.filter_nil, logged, implies_true, and_self, iff_true]
    exact ⟨s, rfl⟩
  | cons r rs ih =>
    rw [passes_cons, ih, ordered]
    constructor
    · rintro ⟨key, head, next, tail⟩
      refine ⟨⟨key, next⟩, ?_⟩
      intro id
      have rest := tail id
      by_cases same : r.flowId = id
      · subst id
        simp only [flowRows, List.filter_cons, beq_self_eq_true, ite_true, logged]
        exact ⟨head, by simpa [advance, snapshotState, flowRows] using rest⟩
      · simpa [flowRows, advance, Std.HashMap.getElem?_insert, same] using rest
    · rintro ⟨⟨key, next⟩, works⟩
      have here := works r.flowId
      simp only [flowRows, List.filter_cons, beq_self_eq_true, ite_true, logged] at here
      refine ⟨key, here.1, next, ?_⟩
      intro id
      by_cases same : r.flowId = id
      · subst id
        simpa [advance, snapshotState, flowRows] using here.2
      · simpa [flowRows, advance, Std.HashMap.getElem?_insert, same] using works id

end TcpProof
