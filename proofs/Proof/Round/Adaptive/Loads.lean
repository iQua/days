import Proof.Round.Adaptive.Seven

/-! # Load seen on both uplinks

The two candidates are spines 3 and 2 of the fabric, on LPs 5 and 4
respectively. Only the packet in service distinguishes their loads. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small
open DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def fabric : spray.SprayFabric := (compiled.spray.get (by rfl)).fabric

evaluation before₃ := scalar.adaptive.TransitionState.uplink_load five.state fabric ⟨0#u32, 0#usize⟩ 3#u32 2#u64 using [five.state, fabric]
evaluation before₂ := scalar.adaptive.TransitionState.uplink_load five.state fabric ⟨0#u32, 0#usize⟩ 2#u32 2#u64 using [five.state, fabric]
evaluation during₃ := scalar.adaptive.TransitionState.uplink_load seven.state fabric ⟨0#u32, 0#usize⟩ 3#u32 2#u64 using [seven.state, fabric]
evaluation during₂ := scalar.adaptive.TransitionState.uplink_load seven.state fabric ⟨0#u32, 0#usize⟩ 2#u32 2#u64 using [seven.state, fabric]

theorem loads : before₃ = .Ok 0#u64 ∧ before₂ = .Ok 0#u64 ∧ during₃ = .Ok 1000#u64 ∧ during₂ = .Ok 0#u64 :=
  ⟨rfl, rfl, rfl, rfl⟩

end DispatchProof.Accept.Adaptive.Whole
