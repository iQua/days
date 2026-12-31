import Proof.Local.HostSack

/-! # A TCP sender with BBR at a host

BBR keeps its row beside the scoreboard of SACK. A step reads and writes only the host, so both engines get the same result.
The packets of a step belong to the flow of the sender. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

@[agree] theorem bbr_endpoint_agree {flow} (T : Twin n A o g l) :
    Agree (Both Eq) (scalar.host.bbr.TransitionState.bbr_endpoint g n flow) (scalar.host.bbr.TransitionState.bbr_endpoint l n flow) := by
  unfold scalar.host.bbr.TransitionState.bbr_endpoint
  walk

/-- A step of a sender with BBR leaves the queue of its host as it was, and its packets belong to the flow of the sender. -/
theorem bbr_step_own {src} {host host' : image.HostState} {position input step} (run : scalar.host.bbr.step src host position input = ok (.Ok step, host')) :
    host'.queue = host.queue ∧ Flowed src.flow step.plan.packets.val := by
  have both : Agree (Step fun a _ x _ => x.queue = host.queue ∧ Flowed src.flow a.plan.packets.val)
      (scalar.host.bbr.step src host position input) (scalar.host.bbr.step src host position input) := by
    unfold scalar.host.bbr.step
    walk <;> exact attempts_own ‹_›
  exact both _ _ run run _ _ rfl rfl

@[agree] theorem bbr_step_agree {flow now input} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Planned n o (alloc.vec.Vec.deref a.plan.packets).val ∧ Twin n A o x y)
      (scalar.host.bbr.TransitionState.bbr_step g n flow now input) (scalar.host.bbr.TransitionState.bbr_step l n flow now input) := by
  unfold scalar.host.bbr.TransitionState.bbr_step
  have push := @grew scalar.SupersededTimer
  walk
  all_goals first
    | exact (bbr_step_own ‹scalar.host.bbr.step _ _ _ _ = _›).1
    | (have own := ‹∀ p, _ = some p → owns _ _ _ = true›
       have s := bbr_step_own ‹scalar.host.bbr.step _ _ _ _ = _›
       exact fun q mem => (s.2 q (by simpa using mem)).symm ▸ own _ rfl)
    | (have same' := (Logged.refl ‹Twin n A o _ _›).cut; exact same')

end LocalProof
