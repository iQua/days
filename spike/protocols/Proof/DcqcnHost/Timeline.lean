import Proof.DcqcnHost.Stream

namespace DcqcnHostProof

open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row checkRow)
open LeanGuard.Days.Dcqcn (State maxU64)

abbrev Entry := SenderRow × Option Row

def senderAt (z : SenderRow) (rows : List SenderRow) : List SenderRow :=
  rows.filter (fun w => decide ((w.nodeId, w.flowId) = (z.nodeId, z.flowId)))

def controllersAt (z : SenderRow) (rows : List Row) : List Row :=
  rows.filter (fun d => decide ((d.nodeId, d.flowId) = (z.nodeId, z.flowId)))

private def pick (z : SenderRow) : SenderItem → Option Entry
  | .sender w d => if (w.nodeId, w.flowId) = (z.nodeId, z.flowId) then some (w, d) else none
  | _ => none

/-- The phase, pairing and independent join checks the sender replay
    actually performs at one queue pair, including events with no record. -/
def timeline (previous : Option State) : List Entry → Prop
  | [] => True
  | (w, d) :: tail =>
    paired (.sender w d) ∧ (∃ x, AtSender w x previous) ∧
    ∃ known low high updated next,
      checkControllerJoin w d previous known low high = .ok (updated, next) ∧
      w.controllerDueNs = nextDue next ∧ timeline next tail

private theorem slice (stop : Option Nat) (p : SenderTrack) (items : List SenderItem)
    (z : SenderRow) (accepted : stream stop p items) (linked : ∀ i ∈ items, paired i)
    (bounds : ∀ w ∈ items.filterMap senderOf, senderWidths w)
    (records : ∀ d ∈ items.filterMap controllerOf, checkRow d = .ok () ∧ d.boundNs ≤ maxU64) :
    let es := items.filterMap (pick z)
    es.map Prod.fst = senderAt z (items.filterMap senderOf) ∧
    es.filterMap Prod.snd = controllersAt z (items.filterMap controllerOf) ∧
    timeline (priorState p z) es := by
  induction items generalizing p with
  | nil => simp [senderAt, controllersAt, timeline]
  | cons i tail ih =>
    obtain ⟨q, step, later⟩ := accepted
    obtain ⟨pair, pairs⟩ := List.forall_mem_cons.mp linked
    have limits : ∀ w ∈ tail.filterMap senderOf, senderWidths w := by
      intro w hw
      exact bounds _ (by cases i <;> simp [List.filterMap_cons, senderOf, hw])
    have receipts : ∀ d ∈ tail.filterMap controllerOf, checkRow d = .ok () ∧ d.boundNs ≤ maxU64 := by
      intro d hd
      exact records d (by rw [List.filterMap_cons]; cases controllerOf i <;> simp [hd])
    obtain ⟨first, second, more⟩ := ih q later pairs limits receipts
    cases i with
    | dcqcn => exact False.elim step
    | pfc =>
      have unchanged : priorState p z = priorState q z := by
        simp only [priorState, show p.flows = q.flows from step]
      simpa [List.filterMap_cons, senderOf, controllerOf, pick, unchanged] using
        And.intro first (And.intro second more)
    | sender w d =>
      obtain ⟨a, b, pre, ok, post⟩ := step
      obtain ⟨shape, live, passive, others, known, low, high, updated, join, due⟩ :=
        sender_step stop a w d b ok
      have valid := bounds w (by simp [senderOf])
      have fits := requested_width join (by
        rintro row rfl
        exact ⟨pair.1, records row (by simp [controllerOf])⟩)
      have owner : ∀ row, d = some row → (row.nodeId, row.flowId) = (w.nodeId, w.flowId) := by
        rintro row rfl
        exact Prod.ext ((present_iff _ _ _ _ _ _ _).mp join).1 pair.2
      have first' :
          ((.sender w d :: tail).filterMap (pick z)).map Prod.fst =
          senderAt z ((.sender w d :: tail).filterMap senderOf) := by
        by_cases same : (w.nodeId, w.flowId) = (z.nodeId, z.flowId) <;>
          simp only [List.filterMap_cons, senderOf, pick, senderAt, List.filter_cons, same,
            decide_eq_true_eq, ite_false, ite_true, List.map_cons] <;>
          simp only [first, senderAt]
      have second' :
          ((.sender w d :: tail).filterMap (pick z)).filterMap Prod.snd =
          controllersAt z ((.sender w d :: tail).filterMap controllerOf) := by
        cases d with
        | none =>
          by_cases same : (w.nodeId, w.flowId) = (z.nodeId, z.flowId) <;>
            simpa only [List.filterMap_cons, controllerOf, pick, same, ite_false, ite_true] using second
        | some row =>
          by_cases same : (w.nodeId, w.flowId) = (z.nodeId, z.flowId) <;>
            simp only [List.filterMap_cons, controllerOf, pick, controllersAt, List.filter_cons,
              decide_eq_true_eq, owner row rfl, same, ite_true, ite_false] <;>
            simp only [second, controllersAt]
      refine ⟨first', second', ?_⟩
      by_cases same : (w.nodeId, w.flowId) = (z.nodeId, z.flowId)
      · have start : priorState p z = priorState a w := by simp only [priorState, pre, same]
        have final : priorState q z = priorState b w := by simp only [priorState, post, same]
        simp only [List.filterMap_cons, pick, same, ite_true, start]
        rw [final] at more
        exact ⟨pair, sender_event w _ shape live passive valid fits, known, low, high, updated, _, join, due, more⟩
      · have stable : priorState q z = priorState p z := by
          simpa only [priorState, ← pre, post] using others z same
        simpa only [List.filterMap_cons, pick, same, ite_false, stable] using more

private theorem retain (z : SenderRow) (dc : List Row) (keep : Nat → Bool)
    (included : keep z.flowId) :
    controllersAt z (dc.filter (fun d => keep d.flowId)) = controllersAt z dc := by
  simp only [controllersAt, List.filter_filter]
  congr 1
  funext d
  by_cases same : d.flowId = z.flowId <;> simp [same, included]

private theorem checked_headers {p : LeanGuard.Days.DcqcnEventLog.ReplayState} {rows : List Row}
    (ok : runRows p rows) : ∀ d ∈ rows, checkRow d = .ok () ∧ d.boundNs ≤ maxU64 := by
  induction rows generalizing p with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨_, machine, later⟩ := ok
    obtain ⟨checked, widths⟩ := (row_iff _).mpr machine
    exact List.forall_mem_cons.mpr ⟨⟨checked, widths.1⟩, ih later⟩

/-- Every pair's timeline retains every one of its controller records and
    every one of its sender events, in order, even across PFC records. -/
theorem sender_timeline (stop horizon : Option Nat) (rows : List SenderRow)
    (dc : List Row) (pfc : Option (List LeanGuard.Days.MechanismEventLog.PfcLog.Row))
    (latest : Nat) (ok : checkSenderRows stop horizon rows dc pfc latest = .ok ())
    (controller : runRows {} dc) (bounds : ∀ w ∈ rows, senderWidths w)
    (z : SenderRow) (present : z ∈ rows) :
    ∃ es : List Entry, es.map Prod.fst = senderAt z rows ∧
      es.filterMap Prod.snd = controllersAt z dc ∧ timeline none es := by
  obtain ⟨keep, selected, host, checked⟩ := checked_stream stop horizon rows dc pfc latest ok
  obtain ⟨senders, ctrls, pairs⟩ := merge_projects rows (dc.filter (fun d => keep d.flowId)) host
  obtain ⟨s, d, chronological⟩ := slice stop {} _ z checked pairs (by rw [senders]; exact bounds)
    (by
      rw [ctrls]
      intro d selected
      exact checked_headers controller d (List.mem_filter.mp selected).1)
  rw [senders] at s
  rw [ctrls, retain z dc keep (selected z present)] at d
  exact ⟨_, s, d, by simpa [priorState] using chronological⟩

end DcqcnHostProof
