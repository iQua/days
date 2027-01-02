import Proof.Dispatch.SwitchPaused

/-! # The addressed PFC port after a control arrival -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (Commands firstClear)

/-- A successful reception names a port on the controlled link.
    Neither the data queue nor its saved packets change in this case. -/
theorem pause_effect {content : Nat → Nat → Option Content} {k : Kept} {wake : Bool}
    {busy queue : List Nat} {line : List Seen} {a : Raw} {seq : U64} {l : Landing Kept}
    (run : pauseOn content k wake busy queue line a seq = some l) :
    ∃ time d q h p change sets, content a.payload.val a.target.val = some (time, d) ∧ k.queues = [q] ∧
      d.kind = image.PacketKind.Pfc h ∧ pfcOf q.pfc = some p ∧ q.egress_link = some h.controlled_link ∧
      Commands a h p.paused_by_controller change sets ∧
      let next := if change.released = true ∧ busy = [] ∧ wake = false
        then (firstClear k.net change.paused queue line).map tokenOf else none
      l = rung { k with
          queues := [{ q with pfc := withPfc q.pfc { p with paused_by_controller := sets } }]
          order := ordered h.pause q.scheduler k.net k.order line }
        (wake || next.isSome) next a seq := by
  unfold pauseOn at run
  split at run
  rotate_left
  · cases run
  rename_i time d q came one
  split at run
  rotate_left
  · cases run
  rename_i h p kind which
  split at run
  · rename_i link
    obtain ⟨⟨change, sets⟩, cmd, rfl⟩ := Option.map_eq_some_iff.mp run
    refine ⟨time, d, q, h, p, change, sets, came, one, kind, which, link, ?_, rfl⟩
    unfold commanded at cmd
    split at cmd
    · rename_i exists'
      have spec := exists'.choose_spec
      rw [Option.some.inj cmd] at spec
      exact spec
    · cases cmd
  · cases run

end DispatchProof.SwitchReady
