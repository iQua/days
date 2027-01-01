import Proof.Dispatch.PortAddress
import Proof.Dispatch.SwitchAdmit
import Proof.Dispatch.Recording
import Proof.Dispatch.HostChoice

/-! # The steps of an arrival at a switch around its decision

`queued_arrival` (`executor/src/scalar/switch.rs`) finds the port, decides, records the decision, and either publishes the
ready event or ends the packet. `arrival_steps` splits one successful call into these steps, for every port without credits. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime
open Model Completion SwitchArm SwitchReady

variable {HPCC SPRAY TRIM : Bool} {x y : Rust}

/-- **One successful call at a port without credits, step by step.** `w` is the state after the decision `o`, `z` after the
    trace rows, `z'` after the record of the arrival. -/
theorem arrival_steps_at {node : image.NodeDescriptor} {a : event.Event} {packet : image.PacketDescriptor}
    {before out : alloc.vec.Vec event.Event} (whole : x.local_node = none)
    (run : scalar.switch.TransitionState.queued_arrival HPCC SPRAY TRIM x node a packet before = ok (.Ok (), y, out)) :
    ∃ slot index s q, slot.val = node.state_slot.val ∧
      scalar.TransitionState.switch_port x node a.payload = ok (.Ok (slot, index)) ∧
      x.switch_states.val[slot.val]? = some s ∧ s.queues.val[index.val]? = some q ∧
      ∃ credit, image.SwitchLinkControl.credit_in HPCC q.pfc = ok credit ∧
        (credit.isSome = true → ∃ mark, scalar.switch.TransitionState.switch_credit_remote_arrival HPCC SPRAY x node a packet slot index before =
          ok (.Ok mark, y, out)) ∧
        (credit = none → ∃ o w full w1 z z',
          scalar.switch.TransitionState.decide_arrival HPCC SPRAY TRIM x node a packet slot index = ok (.Ok o, w) ∧
          scalar.pfc.egress.record scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink w o.update.2 = ok (full, w1) ∧
          Traced w1 z ∧ scalar.switch.TransitionState.record_admission TRIM z node.id a packet o = ok (.Ok (), z') ∧
          (o.kept = true → scalar.switch.TransitionState.publish_switch_children z' slot a o.update.1 (.Wake o.token) before =
            ok (.Ok (), y, out)) ∧
          (o.kept = false → ∃ z4, scalar.switch.TransitionState.drop_arrival HPCC SPRAY TRIM z' slot index packet = ok (.Ok (), z4) ∧
            scalar.switch.TransitionState.publish_switch_children z4 slot a o.update.1 (.Wake o.token) before = ok (.Ok (), y, out))) := by
  unfold scalar.switch.TransitionState.queued_arrival at run
  obtain ⟨r, port, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨slot, index⟩, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  have slotted := port_address whole port
  obtain ⟨s, readState, run⟩ := bound run
  obtain ⟨q, readQueue, run⟩ := bound run
  have read := looked readState
  have found := looked readQueue
  obtain ⟨credit, look, run⟩ := bound run
  refine ⟨slot, index, s, q, slotted, port, read, found, credit, look, fun is => ?_, fun is => ?_⟩
  · simp only [core.option.Option.is_some, is, ite_true] at run
    obtain ⟨⟨r, y', out'⟩, step, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    cases same run
    exact ⟨_, step⟩
  subst is
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨depth, _, run⟩ := bound run
  obtain ⟨⟨r, w⟩, decide', run⟩ := bound run
  replace run := passed run
  rcases run with ⟨o, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨full, w1⟩, row, run⟩ := bound run
  obtain ⟨⟨z, packet'⟩, ramp, run⟩ := bound run
  have traced : Traced w1 z ∧ packet' = packet := by
    try dsimp only at ramp
    cases full
    · cases same ramp; exact ⟨.refl _, rfl⟩
    simp only [ite_true] at ramp
    obtain ⟨t, inner, ramp⟩ := bound ramp
    cases same ramp
    cases TRIM
    · simp only [Bool.false_eq_true, ite_false] at inner
      obtain ⟨w2, step, inner⟩ := bound inner
      cases same inner
      exact ⟨ramped step, rfl⟩
    simp only [ite_true] at inner
    obtain ⟨data, _, inner⟩ := bound inner
    obtain ⟨t2, inner2, inner⟩ := bound inner
    cases same inner
    cases data
    · simp only [Bool.false_eq_true, ite_false] at inner2
      obtain ⟨_, _, inner2⟩ := bound inner2
      obtain ⟨_, _, inner2⟩ := bound inner2
      obtain ⟨port, _, inner2⟩ := bound inner2
      split at inner2
      · obtain ⟨w2, step, inner2⟩ := bound inner2
        cases same inner2
        exact ⟨ramped step, rfl⟩
      · cases same inner2; exact ⟨.refl _, rfl⟩
    · simp only [ite_true] at inner2
      obtain ⟨w2, step, inner2⟩ := bound inner2
      cases same inner2
      exact ⟨ramped step, rfl⟩
  obtain ⟨traced, eq⟩ := traced
  try dsimp only at run
  rw [eq] at run
  obtain ⟨⟨r, z'⟩, record, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  refine ⟨o, w, full, w1, z, z', decide', row, traced, record, fun hold => ?_, fun hold => ?_⟩
  · simp only [hold, ite_true] at run
    exact run
  · simp only [hold, Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r, z4⟩, drop, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    exact ⟨z4, drop, run⟩

theorem arrival_steps {node : image.NodeDescriptor} {a : event.Event} {packet : image.PacketDescriptor}
    {before out : alloc.vec.Vec event.Event} (whole : x.local_node = none)
    (single : ∀ s ∈ x.switch_states.val, s.queues.val.length = 1)
    (run : scalar.switch.TransitionState.queued_arrival HPCC SPRAY TRIM x node a packet before = ok (.Ok (), y, out)) :
    ∃ slot zero s q, slot.val = node.state_slot.val ∧ zero.val = 0 ∧ x.switch_states.val[slot.val]? = some s ∧ s.queues.val = [q] ∧
      ∃ credit, image.SwitchLinkControl.credit_in HPCC q.pfc = ok credit ∧
        (credit.isSome = true → ∃ mark, scalar.switch.TransitionState.switch_credit_remote_arrival HPCC SPRAY x node a packet slot zero before =
          ok (.Ok mark, y, out)) ∧
        (credit = none → ∃ o w full w1 z z',
          scalar.switch.TransitionState.decide_arrival HPCC SPRAY TRIM x node a packet slot zero = ok (.Ok o, w) ∧
          scalar.pfc.egress.record scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink w o.update.2 = ok (full, w1) ∧
          Traced w1 z ∧ scalar.switch.TransitionState.record_admission TRIM z node.id a packet o = ok (.Ok (), z') ∧
          (o.kept = true → scalar.switch.TransitionState.publish_switch_children z' slot a o.update.1 (.Wake o.token) before =
            ok (.Ok (), y, out)) ∧
          (o.kept = false → ∃ z4, scalar.switch.TransitionState.drop_arrival HPCC SPRAY TRIM z' slot zero packet = ok (.Ok (), z4) ∧
            scalar.switch.TransitionState.publish_switch_children z4 slot a o.update.1 (.Wake o.token) before = ok (.Ok (), y, out))) := by
  obtain ⟨slot, index, s, q, at', _, read, found, rest⟩ := arrival_steps_at whole run
  obtain ⟨first, queues⟩ := SwitchArm.lone (single s (List.mem_of_getElem? read)) found
  exact ⟨slot, index, s, q, at', first, read, queues, rest⟩

/-- A packet that is not cut has the record of a decision. -/
theorem admission_decided {node : event.NodeId} {a : event.Event} {packet : image.PacketDescriptor} {o : scalar.pfc.egress.Admission}
    (whole : o.choice ≠ some .Trim) (run : scalar.switch.TransitionState.record_admission TRIM x node a packet o = ok (.Ok (), y)) :
    scalar.record.decided sink x node a packet o.kept o.mark = ok (.Ok (), y) := by
  unfold scalar.switch.TransitionState.record_admission at run
  cases TRIM
  · exact run
  simp only [ite_true] at run
  obtain ⟨b, which, run⟩ := bound run
  obtain rfl : b = false := by
    split at which
    · exact (same which).symm
    · rename_i act chosen
      cases act <;> first | exact (same which).symm | exact absurd chosen whole
  exact run

/-- The row of a cut packet names the size that the store has now. -/
theorem trimmed_logged {node : event.NodeId} {packet : image.PacketDescriptor} {key : event.EventKey} {size : U64}
    {status : core.result.Result Unit scalar.ExecutionError} (run : scalar.record.trimmed sink x node packet key size = ok (status, y)) :
    Logged x y := by
  unfold scalar.record.trimmed at run
  simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.totals, bind_ok] at run
  obtain ⟨⟨r, i, j⟩, _, run⟩ := bound run
  have first : ∀ s, Logged x { x with summary := s } := fun s => .of ⟨_, _, _, _, rfl⟩
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · obtain ⟨_, _, run⟩ := bound run; cases same run; exact first _
  obtain ⟨⟨r, z⟩, arrival, run⟩ := bound run
  have step := (first _).trans (logged arrival)
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · obtain ⟨_, _, run⟩ := bound run; cases same run; exact step
  obtain ⟨full, _, run⟩ := bound run
  cases full
  · cases same run; exact step
  simp only [ite_true] at run
  obtain ⟨⟨r, z2⟩, log, run⟩ := bound run
  have last := step.trans (.of (enqueued log).recorded)
  replace run := passed run
  rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
  · cases same run; exact last
  · obtain ⟨_, _, run⟩ := bound run; cases same run; exact last

/-- **The record of a cut packet**: the packet as it came, with the size of the entry `e` in the table. -/
theorem admission_cut {node : event.NodeId} {a : event.Event} {packet : image.PacketDescriptor} {o : scalar.pfc.egress.Admission}
    {e : StoreSpec.Entry image.PacketDescriptor} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (off : TRIM = true)
    (cut : o.choice = some .Trim) (stored : packets x packet.id.val = some e)
    (run : scalar.switch.TransitionState.record_admission TRIM x node a packet o = ok (.Ok (), y)) :
    Completion.Wrote [.cut packet a.key e.descriptor.size_bytes] x y ∧ Logged x y := by
  subst off
  unfold scalar.switch.TransitionState.record_admission at run
  simp only [cut, ite_true, bind_ok] at run
  obtain ⟨r, read, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨d, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  obtain rfl : d = e.descriptor := by
    obtain ⟨e', stored', rfl⟩ := HostArm.packet_read store read
    rw [Option.some.inj (stored'.symm.trans stored)]
  exact ⟨trimmed_wrote run, trimmed_logged run⟩

end DispatchProof.SwitchArrive
