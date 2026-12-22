import Proof.Dispatch.SourceMade

/-! # A DCQCN tick does not read the trace flag -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime Sizes
open Completion

set_option maxHeartbeats 1000000 in
/-- **The tick with and without a trace record is the same tick.** -/
theorem dcqcn_quiet {node : event.NodeId} {count stop next sourced : U64} {full : Bool} {a : event.Event}
    {d : image.PacketDescriptor} {g : image.FlowGeneratorState} {record : Option dcqcn.DcqcnTransitionRecord} :
    Holds (scalar.dcqcn.tick node count stop full a d g next sourced record) fun res =>
      ∀ o, res.1 = .Ok o → scalar.dcqcn.tick node count stop false a d g next sourced none =
        ok (.Ok o, res.2.1, res.2.2.1, res.2.2.2.1, none) := by
  conv => arg 1; unfold scalar.dcqcn.tick
  unwind
  all_goals intro o eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       unfold scalar.dcqcn.tick
       simp only [Bool.not_eq_true] at *
       subst_vars
       dsimp only [uncurry] at *
       simp only [*, bind_ok, Bool.false_eq_true, ite_false, ite_true, uncurry])

end DispatchProof.HostArm
