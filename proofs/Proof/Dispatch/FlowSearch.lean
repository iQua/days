import Proof.Dispatch.AttemptSize
import Proof.Dispatch.Sizes
import Proof.Dispatch.SwitchReady

/-! # The search for the row of a flow

The tables of a host are in the order of the flows. The engine finds the row of a flow by bisection. If it finds
one, the row is of this flow. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

/-- The loop hands the flow back unchanged. -/
private theorem loop_flow {T : Type} (inst : scalar.OfFlow T) (items : Slice T) (flow : event.FlowId) :
    ∀ low high, Sizes.Holds (scalar.flow_position_loop inst items flow low high) fun res => res.1 = flow := by
  refine scalar.flow_position_loop.fixpoint_induct inst items flow
    (fun loop => ∀ low high, Sizes.Holds (loop low high) fun res => res.1 = flow) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Sizes.Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop step low high res run
    beta_reduce at run
    split at run
    · obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      split at run
      · obtain ⟨_, _, run⟩ := bound run
        exact step _ _ _ run
      · exact step _ _ _ run
    · cases same run; rfl

/-- **The search finds an entry of the flow.** -/
theorem position_flow {T : Type} {inst : scalar.OfFlow T} {items : Slice T} {flow : event.FlowId} {position : Usize}
    (run : scalar.flow_position inst items flow = ok (some position)) :
    ∃ t, items.val[position.val]? = some t ∧ inst.flow t = ok flow := by
  unfold scalar.flow_position at run
  obtain ⟨⟨flow1, low⟩, loop, run⟩ := bound run
  have whole : flow1 = flow := loop_flow _ _ _ _ _ _ loop
  change (if low < items.len then _ else _) = _ at run
  split at run
  · obtain ⟨t, read, run⟩ := bound run
    obtain ⟨fi, called, run⟩ := bound run
    obtain ⟨b, test, run⟩ := bound run
    cases b with
    | true =>
      cases same run
      simp only [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, ok.injEq, decide_eq_true_eq] at test
      exact ⟨t, DispatchProof.Route.slice_at read, by rw [called, test, whole]⟩
    | false => cases same run
  · cases same run

/-- **A record that the engine finds is one of the flow.** So the flow has a selective sender. -/
theorem record_found {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {sender : roce_selective.RoceSelectiveSenderState} (run : scalar.selective.find_sender sel flow = ok (some sender)) :
    ¬Edges.Unrecorded sel flow := by
  intro none'
  cases sel with
  | none => cases same run
  | some state =>
    simp only [scalar.selective.find_sender, SelectiveProof.deref_refines, bind_ok] at run
    obtain ⟨o, search, run⟩ := bound run
    cases o with
    | none => cases same run
    | some position =>
      obtain ⟨t, at', named⟩ := position_flow search
      exact none' _ rfl (same named ▸ List.mem_map_of_mem (List.mem_of_getElem? at'))

end DispatchProof.HostArm
