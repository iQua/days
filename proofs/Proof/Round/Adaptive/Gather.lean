import Proof.Round.Adaptive.Worker
import Proof.Round.End.CaseGather

/-! # The coordinator collects the six LPs

It starts with the four memories of the image. Each switch supplies its
own final entry, including both decisions at the first leaf. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (v gathers gather_ends taken₁)
open LocalCase (run_bind)
open scoped ThreadCase

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

worker_call hosts₁ := cpu.end.absent image.HostState (alloc.vec.Vec.len compiled.host_states) using [Reno.Whole.solo]
worker_call ports₁ := cpu.end.absent image.SwitchState (alloc.vec.Vec.len compiled.switch_states) using [Reno.Whole.solo]
worker_call none₄ := scalar.RunSummary.Insts.CoreDefaultDefault.default using [Reno.Whole.solo]

def cold : adaptive.AdaptiveState := ⟨none, 0#u64⟩

noncomputable def empty₀ : cpu.end.GatheredLps :=
  ⟨hosts₁, ports₁, none₄, v [], v [], ⟨[]⟩, v [], v [], v [], v [], v [], v [], none, v [cold, cold, cold, cold]⟩

worker_call first₀ := cpu.end.gather_lp heap timers hostDone.2 empty₀ (v []) using [hostDone, empty₀, hosts₁, ports₁, none₄, cold]

value gathered := cpu.end.gather heap timers took₄.2.1.lps empty₀ (v []) by
  unfold cpu.end.gather
  apply run_bind (a := (took₄.2.1.lps : alloc.vec.into_iter.IntoIter _)) rfl
  simp only [took₄]
  apply Reno.Whole.gathers rfl
  · exact first₀_eq
  iterate 5
    apply Reno.Whole.gathers rfl
    · outside [heap, timers, place_cons, place_nil, ↓taken₁, List.resize]
  exact gather_ends

end DispatchProof.Accept.Adaptive.Whole
