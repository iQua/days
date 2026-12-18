import Proof.DcqcnHost.Merge
import Batteries.Tactic.OpenPrivate

namespace DcqcnHostProof

open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open private DcqcnHostProof.bind_success from Proof.DcqcnHost.Caller

def itemStep (stop : Option Nat) (p : SenderTrack) (i : SenderItem) (q : SenderTrack) : Prop :=
  match i with
  | .sender w d => ∃ a b, p.flows = a.flows ∧ checkSenderItem stop a w d = .ok b ∧
      b.flows = q.flows
  | .pfc _ => p.flows = q.flows
  | .dcqcn _ => False

def stream (stop : Option Nat) (p : SenderTrack) : List SenderItem → Prop
  | [] => True
  | i :: tail => ∃ q, itemStep stop p i q ∧ stream stop q tail

private theorem owners_keep {f : SenderRow → Std.HashMap Nat Nat →
    Except String (ForInStep (Std.HashMap Nat Nat))}
    (inserts : ∀ w p a, f w p = .ok a → a = .yield (p.insert w.flowId w.nodeId))
    (rows : List SenderRow) (p q : Std.HashMap Nat Nat) (ok : forIn rows p f = .ok q) :
    (∀ w ∈ rows, q.contains w.flowId) ∧ (∀ id, p.contains id → q.contains id) := by
  induction rows generalizing p with
  | nil => cases ok; simp
  | cons w ws ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨a, step, tail⟩ := DcqcnHostProof.bind_success ok
    rw [inserts _ _ _ step] at tail
    obtain ⟨later, keep⟩ := ih (p.insert w.flowId w.nodeId) tail
    rw [List.forall_mem_cons]
    exact ⟨⟨keep w.flowId (by simp), later⟩, fun id mem => keep id (by simp [mem])⟩

private theorem loop_stream {f : SenderItem → SenderTrack → Except String (ForInStep SenderTrack)}
    (stop : Option Nat) (items : List SenderItem) (p q : SenderTrack)
    (ok : forIn items p f = .ok q)
    (next : ∀ i t a, f i t = .ok a → ∃ u, a = .yield u ∧ itemStep stop t i u) :
    stream stop p items := by
  induction items generalizing p with
  | nil => trivial
  | cons i items ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨a, step, tail⟩ := DcqcnHostProof.bind_success ok
    obtain ⟨u, rfl, check⟩ := next i p a step
    exact ⟨u, check, ih u tail⟩

private theorem expectation (p q : SenderTrack) (k : Option DaysExecutor.EventKey)
    (ok : settleExpectation p k = .ok q) : p.flows = q.flows := by
  unfold settleExpectation at ok
  repeat' first | (cases ok; rfl) | contradiction | split at ok

private theorem pfc_unchanged (p q : SenderTrack) (w : LeanGuard.Days.MechanismEventLog.PfcLog.Row)
    (ok : checkPfcItem p w = .ok q) : p.flows = q.flows := by
  unfold checkPfcItem at ok
  obtain ⟨u, before, ok⟩ := DcqcnHostProof.bind_success ok
  rw [expectation p u _ before]
  extract_lets at ok
  split at ok <;> injection ok with h <;> rw [← h]

private theorem warrant (p q : SenderTrack) (w : SenderRow)
    (ok : checkWarrant p w = .ok q) : p.flows = q.flows := by
  unfold checkWarrant at ok
  extract_lets at ok
  cases h : w.kind <;> rw [h] at ok <;>
    repeat' first
      | (cases ok; rfl)
      | contradiction
      | obtain ⟨_, _, ok⟩ := DcqcnHostProof.bind_success ok
      | split at ok

/-- Successful sender logs replay all merged rows. The data-dependent filter
    selecting pair controllers retains every flow present in the sender log. -/
theorem checked_stream (stop horizon : Option Nat) (rows : List SenderRow)
    (dc : List Row) (pfc : Option (List LeanGuard.Days.MechanismEventLog.PfcLog.Row)) (latest : Nat)
    (ok : checkSenderRows stop horizon rows dc pfc latest = .ok ()) :
    ∃ keep : Nat → Bool, (∀ w ∈ rows, keep w.flowId) ∧ ∃ host,
      stream stop {} (mergePfc host (mergeLogs rows (dc.filter (fun d => keep d.flowId)) []) []) := by
  -- Follow the real do-block through its key checks, owner table and time
  -- bounds. The loop invariant projects only the flow table.
  unfold checkSenderRows at ok
  obtain ⟨_, _, ok⟩ := DcqcnHostProof.bind_success ok
  extract_lets _ _ _ _ start read at ok
  have inputs : ∃ rows, start rows = .ok () := by
    clear_value start
    unfold read at ok
    split at ok
    · obtain ⟨_, impossible, _⟩ := DcqcnHostProof.bind_success ok
      contradiction
    split at ok
    · obtain ⟨u, _, ok⟩ := DcqcnHostProof.bind_success ok
      exact ⟨u, ok⟩
    · obtain ⟨_, _, ok⟩ := DcqcnHostProof.bind_success ok
      obtain ⟨u, _, ok⟩ := DcqcnHostProof.bind_success ok
      exact ⟨u, ok⟩
  clear ok read
  obtain ⟨pfcRows, run⟩ := inputs
  unfold start at run
  obtain ⟨owners, found, run⟩ := DcqcnHostProof.bind_success run
  have kept := owners_keep (rows := rows) (p := _) (q := owners) (ok := found)
  have includes : ∀ w ∈ rows, owners.contains w.flowId := by
    refine (kept ?_).1
    intro w p a check
    obtain ⟨_, _, check⟩ := DcqcnHostProof.bind_success check
    cases check
    rfl
  extract_lets _ pairRows _ host loop bounded at run
  have stopped : bounded () = .ok () := by
    split at run
    · iterate 3 obtain ⟨_, _, run⟩ := DcqcnHostProof.bind_success run
      exact run
    · exact run
  unfold bounded at stopped
  have merged : loop () = .ok () := by
    split at stopped
    · iterate 3 obtain ⟨_, _, stopped⟩ := DcqcnHostProof.bind_success stopped
      exact stopped
    · exact stopped
  unfold loop at merged
  obtain ⟨q, replay, _⟩ := DcqcnHostProof.bind_success merged
  refine ⟨owners.contains, includes, host, loop_stream stop _ _ q replay ?_⟩
  intro i t a step
  cases i with
  | dcqcn => contradiction
  | pfc ctrl =>
    obtain ⟨u, checked, result⟩ := DcqcnHostProof.bind_success step
    cases result
    exact ⟨u, rfl, pfc_unchanged t u ctrl checked⟩
  | sender w d =>
    simp only at step
    split at step
    · obtain ⟨v, before, step⟩ := DcqcnHostProof.bind_success step
      obtain ⟨u, checked, step⟩ := DcqcnHostProof.bind_success step
      obtain ⟨q, after, step⟩ := DcqcnHostProof.bind_success step
      cases step
      exact ⟨q, rfl, v, u, expectation t v _ before, checked, warrant u q w after⟩
    · obtain ⟨u, checked, step⟩ := DcqcnHostProof.bind_success step
      obtain ⟨q, after, step⟩ := DcqcnHostProof.bind_success step
      cases step
      exact ⟨q, rfl, t, u, rfl, checked, warrant u q w after⟩

end DcqcnHostProof
