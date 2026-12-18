import Proof.DcqcnHost.Caller

namespace DcqcnHostProof

open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)

/-- Project the two logs from the sender checker's actual merged stream. -/
def senderOf : SenderItem → Option SenderRow
  | .sender w _ => some w
  | _ => none

def controllerOf : SenderItem → Option Row
  | .sender _ d => d
  | .dcqcn d => some d
  | .pfc _ => none

def paired : SenderItem → Prop
  | .sender w (some d) => d.key = w.key ∧ d.flowId = w.flowId
  | _ => True

private theorem match_same (d : Row) (w : SenderRow)
    (left : ¬keyFlowLt (d.key, d.flowId) (w.key, w.flowId))
    (right : ¬keyFlowLt (w.key, w.flowId) (d.key, d.flowId)) :
    paired (.sender w (some d)) := by
  simp only [keyFlowLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or] at left right
  have eq := ((DaysExecutor.EventKey.lt_trichotomy d.key w.key).resolve_left left.1).resolve_right right.1
  exact ⟨eq, Nat.le_antisymm (Nat.le_of_not_lt (fun h => right.2 ⟨eq.symm, h⟩))
    (Nat.le_of_not_lt (fun h => left.2 ⟨eq, h⟩))⟩

private theorem projected (senders : List SenderRow) (controllers : List Row)
    (acc : List SenderItem) (ok : ∀ i ∈ acc, paired i) :
    let xs := mergeLogs senders controllers acc
    xs.filterMap senderOf = acc.reverse.filterMap senderOf ++ senders ∧
    xs.filterMap controllerOf = acc.reverse.filterMap controllerOf ++ controllers ∧
    ∀ i ∈ xs, paired i := by
  fun_induction mergeLogs
  · simpa using ok
  all_goals
    rename_i ih
    simpa [List.filterMap_cons, senderOf, controllerOf] using ih
      (List.forall_mem_cons.mpr ⟨by first | trivial | apply match_same <;> assumption, ok⟩)

private theorem host_projection {α : Type} (f : SenderItem → Option α)
    (clear : ∀ p, f (.pfc p) = none)
    (controls : List LeanGuard.Days.MechanismEventLog.PfcLog.Row) (items acc : List SenderItem) :
    (mergePfc controls items acc).filterMap f = acc.reverse.filterMap f ++ items.filterMap f := by
  fun_induction mergePfc <;> simp [*, List.filterMap_cons] <;> split <;> rfl

private theorem host_pairs (controls : List LeanGuard.Days.MechanismEventLog.PfcLog.Row)
    (items acc : List SenderItem) (before : ∀ i ∈ acc, paired i)
    (rest : ∀ i ∈ items, paired i) :
    ∀ i ∈ mergePfc controls items acc, paired i := by
  fun_induction mergePfc
  · simpa using before
  all_goals
    rename_i ih
    first
      | exact ih (List.forall_mem_cons.mpr ⟨trivial, before⟩) rest
      | obtain ⟨head, tail⟩ := List.forall_mem_cons.mp rest
        exact ih (List.forall_mem_cons.mpr ⟨head, before⟩) tail

theorem merge_projects (senders : List SenderRow) (controllers : List Row)
    (host : List LeanGuard.Days.MechanismEventLog.PfcLog.Row) :
    let xs := mergePfc host (mergeLogs senders controllers []) []
    xs.filterMap senderOf = senders ∧ xs.filterMap controllerOf = controllers ∧
    ∀ i ∈ xs, paired i := by
  obtain ⟨s, d, ok⟩ := projected senders controllers [] (by simp)
  refine ⟨?_, ?_, host_pairs _ _ _ (by simp) ok⟩
  · simpa [host_projection senderOf (fun _ => rfl)] using s
  · simpa [host_projection controllerOf (fun _ => rfl)] using d

end DcqcnHostProof
