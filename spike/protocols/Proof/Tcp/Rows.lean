import Proof.Tcp.Profile
import Proof.Tcp.RenoAck

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

private theorem inWord (x : U64) : x.val ≤ maxU64 := U64.le_max x
private theorem byteWord (x m : Nat) : bytesToScaled x m ≤ maxU64 := min_le_right _ _
private theorem scaledWord (x m : Nat) : scaledToBytes x m ≤ maxU64 := min_le_right _ _

private theorem epochWord (x : U64) : (encodedEpoch x.val).all (· < maxU64) = true := by
  unfold encodedEpoch
  split
  · rfl
  · rename_i ne
    exact decide_eq_true (lt_of_le_of_ne (inWord x) ne)

theorem reno_shape (s : TcpReno) (line : Nat) (hm : 0 < s.mss_bytes.val) :
    checkSnapshotShape line .reno s.mss_bytes.val (reno s) = .ok () := by
  simp only [checkSnapshotShape, reno, RoceProof.require_iff, RoceProof.require_last_iff,
    List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hm, ⟨inWord _, inWord _, inWord _, inWord _, inWord _, byteWord _ _, byteWord _ _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, trivial⟩, rfl, ?_⟩
  trivial

theorem cubic_shape (s : TcpCubic) (line : Nat) (hm : 0 < s.mss_bytes.val)
    (credit : s.w_est_scaled.val ≤ maxCubicWindow) :
    checkSnapshotShape line .cubic s.mss_bytes.val (cubic s) = .ok () := by
  simp only [checkSnapshotShape, cubic, RoceProof.require_iff, RoceProof.require_last_iff,
    List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hm, ⟨scaledWord _ _, scaledWord _ _, inWord _, inWord _, inWord _, inWord _, inWord _,
    inWord _, inWord _, inWord _, inWord _, trivial⟩, epochWord _, trivial, trivial, decide_eq_true credit⟩

def ready (s : ReplayState) (r : Row) : Prop :=
  (∀ k, s.lastKey = some k → eventKeyLt k (key r) = true) ∧
  checkRowDomain r = .ok () ∧
  match s.flows.get? r.flowId with
  | none => r.before = initialSnapshot r.algorithm r.mssBytes
  | some old => old.owner = r.nodeId ∧ old.algorithm = r.algorithm ∧
    old.mssBytes = r.mssBytes ∧ old.snapshot = r.before

def advance (s : ReplayState) (r : Row) : ReplayState :=
  { flows := s.flows.insert r.flowId ⟨r.nodeId, r.algorithm, r.mssBytes, r.after⟩,
    lastKey := some (key r) }

def transition (r : Row) : Prop :=
  match r.algorithm with
  | .reno => renoExpected r = .ok r.after
  | .cubic => checkCubic r = .ok ()

/-- The only changed call in this predicate is the totalized Reno credit loop.
    The CUBIC predicate is the original checker throughout. -/
def totalTransition (r : Row) : Prop :=
  match r.algorithm with
  | .reno => Total.renoExpected r = .ok r.after
  | .cubic => checkCubic r = .ok ()

private theorem unit_bind {α : Type} (x : Except String Unit) (f : Unit → Except String α)
    (z : α) : (x >>= f) = .ok z ↔ x = .ok () ∧ f () = .ok z := by
  cases x with
  | error e => simp [Bind.bind, Except.bind]
  | ok t => cases t; simp [Bind.bind, Except.bind]

private theorem pure_eq {α : Type} (x y : α) :
    (pure x : Except String α) = .ok y ↔ x = y := by
  change Except.ok x = (Except.ok y : Except String α) ↔ _
  exact Except.ok.injEq .. |>.to_iff

private theorem reno_finish (r : Row) (expected : Except String Snapshot) (msg : String) (x out : ReplayState) :
    ((do
      let b ← expected
      require r.srcLine (r.after = b) msg
      pure x) = .ok out ↔ expected = .ok r.after ∧ x = out) := by
  cases expected with
  | error e => simp [Bind.bind, Except.bind]
  | ok b =>
    change (require r.srcLine (r.after = b) msg >>= fun _ => pure x) = .ok out ↔ _
    rw [unit_bind, RoceProof.require_last_iff, decide_eq_true_iff, Except.ok.injEq, eq_comm, pure_eq]

theorem row_iff (s out : ReplayState) (r : Row) :
    stepRow s r = .ok out ↔ ready s r ∧
      checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.before = .ok () ∧
      checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.after = .ok () ∧
      transition r ∧ advance s r = out := by
  cases last : s.lastKey <;> cases flow : s.flows.get? r.flowId <;> cases alg : r.algorithm <;>
    simp only [stepRow, ready, advance, transition, last, flow, alg, unit_bind, reno_finish,
      RoceProof.require_last_iff, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, pure_eq] <;>
    simp [and_assoc, and_left_comm, and_comm]

theorem total_row_iff (s out : ReplayState) (r : Row) :
    Total.stepRow s r = .ok out ↔ ready s r ∧
      checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.before = .ok () ∧
      checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.after = .ok () ∧
      totalTransition r ∧ advance s r = out := by
  cases last : s.lastKey <;> cases flow : s.flows.get? r.flowId <;> cases alg : r.algorithm <;>
    simp only [Total.stepRow, ready, advance, totalTransition, last, flow, alg, unit_bind, reno_finish,
      RoceProof.require_last_iff, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, pure_eq] <;>
    simp [and_assoc, and_left_comm, and_comm]

end TcpProof
