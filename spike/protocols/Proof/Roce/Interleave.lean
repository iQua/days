import Proof.Roce.Sequence

namespace RoceProof

open RustRoce.image LeanGuard.Days.RoceEventLog

/-- One queue pair, stripped of the target-wide payload allocator and
    the ordering of events belonging to other flows. -/
def runReceiver (previous : Option (Nat × RoceReceiverState)) : List ReceiverRow → Prop
  | [] => True
  | row :: rows => ∃ s t, follows previous row s ∧ receiverStep row s t ∧
      runReceiver (some (row.nodeId, t)) rows

def flowRows (id : Nat) (rows : List ReceiverRow) : List ReceiverRow :=
  rows.filter (fun row => row.flowId == id)

def feedbackAt (node : Nat) (rows : List ReceiverRow) : List Nat :=
  rows.filterMap (fun row => if row.nodeId = node then row.feedbackPayload else none)

private def ordered (issued : Std.HashMap Nat Nat) : List ReceiverRow → Prop
  | [] => True
  | row :: rows => payloadOrdered issued row ∧ ordered (advancePayload issued row) rows

private theorem partition_replay (live : ReceiverTable) (issued : Std.HashMap Nat Nat)
    (rows : List ReceiverRow) :
    replayReceivers live issued rows ↔ ordered issued rows ∧
      ∀ id, runReceiver live[id]? (flowRows id rows) := by
  induction rows generalizing live issued with
  | nil => simp [replayReceivers, ordered, flowRows, runReceiver]
  | cons row rows ih =>
    rw [replayReceivers, ordered]
    constructor
    · rintro ⟨ord, s, t, ready, step, tail⟩
      obtain ⟨later, runs⟩ := (ih _ _).mp tail
      refine ⟨⟨ord, later⟩, ?_⟩
      intro id
      by_cases same : row.flowId = id
      · subst id
        have split : flowRows row.flowId (row :: rows) = row :: flowRows row.flowId rows := by
          simp [flowRows]
        rw [split, runReceiver]
        exact ⟨s, t, ready, step, by simpa using runs row.flowId⟩
      · simpa [flowRows, Std.HashMap.getElem?_insert, same] using runs id
    · rintro ⟨⟨ord, later⟩, runs⟩
      have head := runs row.flowId
      simp only [flowRows, List.filter_cons, beq_self_eq_true, ite_true, runReceiver] at head
      obtain ⟨s, t, ready, step, tail⟩ := head
      refine ⟨ord, s, t, ready, step, (ih _ _).mpr ⟨later, ?_⟩⟩
      intro id
      by_cases same : row.flowId = id
      · subst id
        simpa [flowRows] using tail
      · simpa [flowRows, Std.HashMap.getElem?_insert, same] using runs id

private theorem next_payload (issued : Std.HashMap Nat Nat) (row : ReceiverRow)
    (rows : List ReceiverRow) (node : Nat) :
    (issued[node]?.toList ++ feedbackAt node (row :: rows)).IsChain (· < ·) ↔
      (row.nodeId = node → payloadOrdered issued row) ∧
      ((advancePayload issued row)[node]?.toList ++ feedbackAt node rows).IsChain (· < ·) := by
  by_cases same : row.nodeId = node
  · subst node
    cases hp : row.feedbackPayload <;> cases hi : issued[row.nodeId]? <;>
      simp [feedbackAt, hp, hi, advancePayload, payloadOrdered, List.isChain_cons_cons]
  · cases hp : row.feedbackPayload <;>
      simp [feedbackAt, same, hp, advancePayload, Std.HashMap.getElem?_insert]

private theorem ordered_iff (issued : Std.HashMap Nat Nat) (rows : List ReceiverRow) :
    ordered issued rows ↔
      ∀ node, (issued[node]?.toList ++ feedbackAt node rows).IsChain (· < ·) := by
  induction rows generalizing issued with
  | nil =>
    rw [ordered]
    simp only [true_iff, feedbackAt, List.filterMap_nil, List.append_nil]
    intro node
    cases issued[node]? <;> simp
  | cons row rows ih =>
    rw [ordered, ih]
    constructor
    · rintro ⟨head, tail⟩ node
      exact (next_payload issued row rows node).mpr ⟨fun _ => head, tail node⟩
    · intro chain
      exact ⟨((next_payload issued row rows row.nodeId).mp (chain row.nodeId)).1 rfl,
        fun node => ((next_payload issued row rows node).mp (chain node)).2⟩

/-- The complete receiver checker separates into event order, per-host
    payload order, and independent executions of the extracted receiver
    on each flow's subsequence. -/
theorem check_receiver_by_flow_iff (rows : List ReceiverRow)
    (w : ∀ row ∈ rows, receiverWidths row) :
    checkReceiverRows rows = .ok () ↔
      rows.IsChain (fun a b => a.key < b.key) ∧
      (∀ node, (feedbackAt node rows).Pairwise (· < ·)) ∧
      ∀ id, runReceiver none (flowRows id rows) := by
  rw [check_receiver_rows_iff rows w, partition_replay, ordered_iff]
  simp only [Std.HashMap.getElem?_empty, Option.toList_none, List.nil_append]
  exact and_congr_right (fun _ => and_congr_left (fun _ => forall_congr' (fun _ =>
    List.isChain_iff_pairwise)))

end RoceProof
