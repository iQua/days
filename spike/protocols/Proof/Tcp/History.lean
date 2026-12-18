import Proof.Tcp.Streams

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

def live (owner : Nat) (s : TcpCongestionControl) : FlowState :=
  ⟨owner, algorithm s, mss s, view s⟩

def executes (owner : Nat) (s : TcpCongestionControl) (r : Row) (x : TcpCongestionControl) : Prop :=
  r.nodeId = owner ∧ checkRowDomain r = .ok () ∧
  ∃ e : Input, e.positive ∧ e.row r s = r ∧ e.run s = ok (e.flag s, x) ∧ r.after = view x

def localRows (owner : Nat) (s : TcpCongestionControl) : List Row → Prop
  | [] => True
  | r :: rs => ∃ x, executes owner s r x ∧ localRows owner x rs

theorem accepted_step (owner : Nat) (s : TcpCongestionControl) (r : Row)
    (valid : Valid s) (ok : allowed (some (live owner s)) r) :
    ∃ x, executes owner s r x := by
  simp only [allowed, continues, live] at ok
  obtain ⟨⟨node, alg, m, before⟩, d, _, _, step⟩ := ok
  obtain ⟨e, pos, row⟩ := decode s r d step alg.symm m.symm before.symm
  obtain ⟨x, run, _, _, _, finishes⟩ := local_step e r s valid pos
  rw [row] at finishes
  exact ⟨x, node.symm, d, e, pos, row, run, finishes.mp step⟩

theorem executed_step (owner : Nat) (s x : TcpCongestionControl) (r : Row)
    (valid : Valid s) (step : executes owner s r x) :
    allowed (some (live owner s)) r ∧ Valid x ∧ snapshotState r = live owner x := by
  obtain ⟨node, d, e, pos, row, run, after⟩ := step
  obtain ⟨y, runs, good, width, alg, finishes⟩ := local_step e r s valid pos
  rw [run] at runs
  have same := (Prod.mk.inj (Result.ok_injective runs)).2
  subst y
  rw [row] at finishes
  have fields := row_data e r s
  rw [row] at fields
  obtain ⟨pre, _, a, m⟩ := fields
  have eq : snapshotState r = live owner x := by
    simp only [snapshotState, live, node, a, m, after, width, alg]
  refine ⟨⟨⟨node.symm, a.symm, m.symm, pre.symm⟩, d, ?_, ?_, finishes.mpr after⟩, good, eq⟩
  · rw [a, m, pre]
    exact valid_shape s _ valid
  · rw [a, m, after, ← width, ← alg]
    exact valid_shape x _ good

theorem logged_iff (owner : Nat) (s : TcpCongestionControl) (rows : List Row)
    (valid : Valid s) :
    logged (some (live owner s)) rows ↔ localRows owner s rows := by
  induction rows generalizing s with
  | nil => simp only [logged, localRows]
  | cons r rs ih =>
    rw [logged, localRows]
    constructor
    · rintro ⟨ok, rest⟩
      obtain ⟨x, run⟩ := accepted_step owner s r valid ok
      obtain ⟨_, good, eq⟩ := executed_step owner s x r valid run
      rw [eq] at rest
      exact ⟨x, run, (ih x good).mp rest⟩
    · rintro ⟨x, run, rest⟩
      obtain ⟨ok, good, eq⟩ := executed_step owner s x r valid run
      exact ⟨ok, by rw [eq]; exact (ih x good).mpr rest⟩

def fromStart : List Row → Prop
  | [] => True
  | r :: rs => ∃ (raw : U64) (s : TcpCongestionControl),
    raw.val = r.mssBytes ∧ 0 < raw.val ∧ initialControl r.algorithm raw = ok s ∧
      localRows r.nodeId s (r :: rs)

theorem fresh_iff (r : Row) (rs : List Row) (raw : U64) (s : TcpCongestionControl)
    (same : raw.val = r.mssBytes) (pos : 0 < raw.val)
    (init : initialControl r.algorithm raw = ok s) :
    logged none (r :: rs) ↔ localRows r.nodeId s (r :: rs) := by
  obtain ⟨x, run, good, a, m, v⟩ := initialize_refines r.algorithm raw
  rw [init] at run
  have eq := Result.ok_injective run
  subst x
  rw [max_eq_left pos, same] at m v
  rw [← logged_iff _ _ _ good, logged, logged]
  simp only [allowed, continues, live, a, m, v, true_and, eq_comm]

theorem logged_fresh_iff (rs : List Row) :
    logged none rs ↔ fromStart rs := by
  cases rs with
  | nil => simp only [logged, fromStart]
  | cons r rs =>
    rw [fromStart]
    constructor
    · intro passed
      have head := passed
      rw [logged, allowed] at head
      obtain ⟨⟨_, d, shape, _⟩, _⟩ := head
      obtain ⟨raw, same⟩ := word_exists _ (row_words _ d).2.1
      simp only [checkSnapshotShape, RoceProof.require_iff, decide_eq_true_eq] at shape
      have pos : 0 < raw.val := same.symm ▸ shape.1
      obtain ⟨s, init, _⟩ := initialize_refines r.algorithm raw
      exact ⟨raw, s, same, pos, init, (fresh_iff r rs raw s same pos init).mp passed⟩
    · rintro ⟨raw, s, same, pos, init, passed⟩
      exact (fresh_iff r rs raw s same pos init).mpr passed

theorem passes_iff (rs : List Row) :
    passes {} rs ↔ ordered none rs ∧ ∀ id, fromStart (flowRows id rs) := by
  rw [by_flow]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro id
  simpa using logged_fresh_iff (flowRows id rs)

end TcpProof
