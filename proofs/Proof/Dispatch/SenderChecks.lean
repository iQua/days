import Proof.Dispatch.HostReady
import Proof.Dispatch.Started

/-! # The validator's checks of pending packets and stage timers

The five predicates of `executor/src/validate/senders.rs` that the validator calls for each
pending input, each notice on its way, the timer of each compute stage, and the packet of
each pending stage timer. Each theorem says what a return of `true` means. -/

namespace DispatchProof.Start.Check

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same)

private theorem both {a b : Result Bool} (run : (do let x ← a; if x then b else ok false) = ok true) :
    a = ok true ∧ b = ok true := by
  obtain ⟨x, first, run⟩ := bound run
  cases x with
  | false => simp at run
  | true => exact ⟨first, by simpa using run⟩

private theorem node {a b : event.NodeId} (run : event.NodeId.Insts.CoreCmpPartialEqNodeId.eq a b = ok true) : a = b := by
  simpa [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, core.cmp.impls.PartialEqU64.eq] using run

private theorem flowId {a b : event.FlowId} (run : event.FlowId.Insts.CoreCmpPartialEqFlowId.eq a b = ok true) : a = b := by
  simpa [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, core.cmp.impls.PartialEqU64.eq] using run

/-- A pending input is data at the source of its flow. -/
theorem input {q : image.PacketDescriptor} {source target : event.NodeId} (run : validate.senders.input q source target = ok true) :
    HostArm.kindOf q.kind = .data ∧ target = source := by
  obtain ⟨data, at'⟩ := both run
  refine ⟨?_, node at'⟩
  cases kind : q.kind <;> simp_all [image.PacketKind.is_data, HostArm.kindOf]

/-- A stage notice on its way goes from the source of its flow to the target. -/
theorem notice {f : image.FlowDescriptor} {origin target : event.NodeId} (run : validate.senders.notice f origin target = ok true) :
    origin = f.source ∧ target = f.target := by
  obtain ⟨from', to'⟩ := both run
  exact ⟨node from', node to'⟩

/-- The timer of a compute stage is a constant sender of no bytes. -/
theorem compute {g : image.FlowGeneratorState} {duration : U64} (run : validate.senders.compute_timer g duration = ok true) :
    ∃ c, g.kind = .Constant c ∧ c.packet_size_bytes.val = 0 := by
  unfold validate.senders.compute_timer at run
  cases kind : g.kind <;> rw [kind] at run <;> simp only at run
  case Constant c =>
    refine ⟨c, rfl, ?_⟩
    split at run
    · next zero => simp [zero]
    · simp at run
  all_goals simp at run

/-- The packet of a compute stage's timer is unmarked data. -/
theorem token {q : image.PacketDescriptor} {flow : event.FlowId} (run : validate.senders.compute_token q flow = ok true) :
    q.flow = flow ∧ q.kind = .Data ∧ q.ecn_marked = false := by
  obtain ⟨own, run⟩ := both run
  split at run
  · obtain ⟨b, kind, run⟩ := bound run
    refine ⟨flowId own, ?_⟩
    cases is : q.kind <;> rw [is] at kind <;> cases same kind <;> simp_all
  · simp at run

/-- The packet of a notice's timer is an unmarked notice. -/
theorem stageNotice {q : image.PacketDescriptor} {flow : event.FlowId} {chunk : U64}
    (run : validate.senders.stage_notice q flow chunk = ok true) : q.flow = flow ∧ q.kind = .StageNotify ∧ q.ecn_marked = false := by
  obtain ⟨own, run⟩ := both run
  split at run
  · obtain ⟨b, kind, run⟩ := bound run
    refine ⟨flowId own, ?_⟩
    cases is : q.kind <;> rw [is] at kind <;> cases same kind <;> simp_all
  · simp at run

end DispatchProof.Start.Check
