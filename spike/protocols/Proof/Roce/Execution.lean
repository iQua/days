import Proof.Roce.ReceiverCsv

namespace RoceProof

open Aeneas Aeneas.Std Result RustRoce.image
open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog

private theorem executes (rows : List ReceiverRow) (node : Nat) (s : RoceReceiverState)
    (h : runReceiver (some (node, s)) rows) :
    ∃ (xs : List Arrival) (t : RoceReceiverState),
      xs.map (fun x => (x.now.val, x.packet)) = rows.map (fun row => (row.key.timeNs, row.packet)) ∧
      receiveAll s xs = ok (rows.map receiverOutput, t) ∧
      ∀ row ∈ rows, row.nodeId = node ∧ row.config = receiverConfig s := by
  induction rows generalizing node s with
  | nil => exact ⟨[], s, rfl, rfl, by simp⟩
  | cons row rows ih =>
    rw [runReceiver] at h
    obtain ⟨s', u, before, step, tail⟩ := h
    obtain ⟨atNode, rfl⟩ := before
    have after := step_after row _ u step
    obtain ⟨_, start, x, packet, time, a, send, run, feedback, _, out⟩ := step
    obtain ⟨xs, t, inputs, outputs, same⟩ := ih _ _ tail
    refine ⟨x :: xs, t, ?_, ?_, ?_⟩
    · simp only [List.map_cons, packet, time, inputs]
    · simp [receiveAll, run, feedback, outputs, out]
    · rw [List.forall_mem_cons]
      refine ⟨⟨atNode.symm, start.2.1⟩, ?_⟩
      intro next hn
      obtain ⟨host, cfg⟩ := same next hn
      exact ⟨host.trans atNode.symm, cfg.trans (after.2.1.symm.trans start.2.1)⟩

/-- Select any nonempty flow in a checked CSV. One actual run from its
    initial receiver produces every logged result in subsequence order,
    with no other flow's state or packets as inputs. -/
theorem checked_flow_execution (csv : String) (allowEmpty : Bool) (rows : List ReceiverRow)
    (parsed : parseReceiverCsv csv allowEmpty = .ok rows)
    (checked : checkReceiverRows rows = .ok ()) (id : Nat) (present : flowRows id rows ≠ []) :
    ∃ (node : Nat) (s : RoceReceiverState) (xs : List Arrival) (t : RoceReceiverState),
      s.flow.val = id ∧ receiverState s = initialReceiver ∧
      (∀ row ∈ flowRows id rows, row.nodeId = node ∧ row.config = receiverConfig s) ∧
      xs.map (fun x => (x.now.val, x.packet)) =
        (flowRows id rows).map (fun row => (row.key.timeNs, row.packet)) ∧
      receiveAll s xs = ok ((flowRows id rows).map receiverOutput, t) := by
  have widths := parsed_receiver_widths _ _ _ parsed
  have run := ((check_receiver_by_flow_iff _ widths).mp checked).2.2 id
  cases h : flowRows id rows with
  | nil => contradiction
  | cons row rest =>
    have belongs : row ∈ flowRows id rows := by simp [h]
    have key : row.flowId = id := beq_iff_eq.mp (List.mem_filter.mp belongs).2
    rw [h, runReceiver] at run
    obtain ⟨s, u, initial, step, tail⟩ := run
    have all : runReceiver (some (row.nodeId, s)) (row :: rest) :=
      ⟨s, u, ⟨rfl, rfl⟩, step, tail⟩
    obtain ⟨xs, t, inputs, outputs, same⟩ := executes _ _ _ all
    exact ⟨row.nodeId, s, xs, t, step.2.1.1.symm.trans key, initial, same, inputs, outputs⟩

end RoceProof
