import Proof.Accept.FalconState

/-! # Checking the transport rows and the two initial tokens -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem flow : HostArm.flowOf compiled 1#u64 = some flows[1] := by
  unfold HostArm.flowOf
  compute [flows]

theorem falcon_rows : FalconRows compiled where
  pairs := by
    each []
    · rintro (_ | i) g at' h tag <;> simp at at'
      subst g
      cases tag
    · rintro (_ | i) g at' h tag <;> simp at at'
      subst g
      cases tag
      exact ⟨flows[1], tx, rx, flow, rfl, rfl, initial⟩
    · simp
  counts := ⟨1#usize, 1#usize, 1#usize, rfl, rfl, rfl⟩
  packets := by
    each [SwitchArm.falconPacket]
    · nofun
    all_goals exact fun _ => ⟨flows[1], tx, rx, flow, rfl, rfl, rfl⟩
  feedback := by look []

/-- This image has no TCP attempt, no PFC frame and no selective RoCE packet. -/
theorem falcon_checked : FalconChecks compiled where
  selectiveReplies _ := by look []
  falcons := falcon_rows
  attempts _ := by
    refine ⟨⟨_, _, .empty, ?_⟩, ?_⟩
    · intro s ms i g t e waits
      have kind := waits.kind
      have mem := List.mem_of_getElem? waits.at'
      look [] at ms
      rcases ms with rfl | rfl | rfl <;> simp [vec_val] at mem <;> subst g <;> cases kind
    · unfold TcpClaims.ControlRows
      look [HostArm.kindOf]

end DispatchProof.Accept.Falcon
