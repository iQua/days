import Proof.Round.Adaptive.Draw
import Proof.Round.Adaptive.Five

/-! # The first call of the leaf, before the queue update -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Accept
open scoped DispatchProof.Accept.SprayTcp.Whole

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

def leaf : image.NodeDescriptor := ⟨2#u64, .Switch, 0#u32⟩

evaluation pick := scalar.adaptive.TransitionState.adaptive_choice five.state leaf 0#u64 using [five.state, leaf]

end DispatchProof.Accept.Adaptive.Whole
