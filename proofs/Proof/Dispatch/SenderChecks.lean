import Proof.Dispatch.HostReady
import Proof.Dispatch.Started

/-! # The validator's checks of pending packets and stage timers

The predicates of `executor/src/validate/senders.rs` that the validator calls for each
pending input, each notice on its way, the timer of each compute stage, the packet of each
pending stage timer, and the ids of a TCP timer. Each theorem says what a return of `true` means. -/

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

/-- A pacing timer fires at the host that owns it. -/
theorem ticks_at {f : image.FlowDescriptor} {q : image.PacketDescriptor} {target : event.NodeId} (run : validate.senders.ticks_at f q target = ok true) :
    target = match q.kind with | .SwiftDrainTimer | .FalconAckTimer => f.target | _ => f.source := by
  unfold validate.senders.ticks_at validate.senders.tick_owner at run
  cases kind : q.kind <;> rw [kind] at run <;> exact node (by simpa using run)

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

attribute [local irreducible] U64.checked_sub in
/-- **An issued id is one that its owner made**: its number is below the owner's counter for packets. -/
theorem allocated {p : event.PayloadId} {owner : event.NodeId} {nodes next : U64}
    (run : validate.senders.allocated p owner nodes next = ok true) (low : owner.val < nodes.val) :
    p.val % nodes.val = owner.val ∧ p.val / nodes.val < next.val := by
  unfold validate.senders.allocated at run
  obtain ⟨o, sub, run⟩ := bound run
  have spec := U64.checked_sub_bv_spec p owner
  cases o with
  | none => simp at run
  | some offset =>
    rw [same sub] at spec
    obtain ⟨le, eq, _⟩ := spec
    have eq : p.val = owner.val + offset.val := by omega
    have positive : 0 < nodes.val := by omega
    simp only at run
    split at run
    · obtain ⟨r, rem, run⟩ := bound run
      obtain ⟨r', rem', remVal⟩ := Protocols.success (UScalar.rem_spec offset (show nodes.val ≠ 0 by omega))
      cases same (rem.symm.trans rem')
      split at run
      · next zero =>
        obtain ⟨d, div, run⟩ := bound run
        obtain ⟨d', div', divVal⟩ := UScalar.div_spec offset (show nodes.val ≠ 0 by omega)
        cases same (div.symm.trans div')
        have zero : offset.val % nodes.val = 0 := by rw [← remVal]; simp [zero]
        have less : d.val < next.val := by simpa [UScalar.lt_equiv] using run
        obtain ⟨k, multiple⟩ := Nat.dvd_of_mod_eq_zero zero
        rw [eq, multiple]
        rw [divVal, multiple, Nat.mul_div_cancel_left _ positive] at less
        exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low],
          by rw [Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt low]; omega⟩
      · simp at run
    · simp at run

end DispatchProof.Start.Check
