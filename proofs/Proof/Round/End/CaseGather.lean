import Proof.Round.End.CaseLead

/-! # `gather` on the LPs of the Reno case

Lean evaluates the loop over the six LPs that the worker returned. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open LocalCase (run_bind)
open SetupProof (over taken ended)
open scoped ThreadCase

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

theorem taken₁ {α : Type} (x : α) : alloc.vec.into_iter.IteratorIntoIter.next ((⟨lit [x]⟩ : alloc.vec.Vec α) : alloc.vec.into_iter.IntoIter α) = ok (some x, ((⟨lit []⟩ : alloc.vec.Vec α) : alloc.vec.into_iter.IntoIter α)) := taken rfl

/-! ## The loop -/

calls hosts₁ := cpu.end.absent image.HostState (alloc.vec.Vec.len compiled.host_states) using [solo]
calls ports₁ := cpu.end.absent image.SwitchState (alloc.vec.Vec.len compiled.switch_states) using [solo]
calls none₄ := scalar.RunSummary.Insts.CoreDefaultDefault.default using [solo]
/-- The gathered parts before the first LP. -/
noncomputable def empty₀ : cpu.end.GatheredLps := ⟨hosts₁, ports₁, none₄, v [], v [], ⟨[]⟩, v [], v [], v [], v [], v [], v [], none, v []⟩

section
variable {x : cpu.CpuLp L L} {l : List (cpu.CpuLp L L)} {all all' : cpu.end.GatheredLps} {s s' : alloc.vec.Vec scalar.SprayRuntime} {result}
/-- One turn of the loop over the LPs. -/
theorem gathers (few : Nat.ble (x :: l).length 4294967295 = true) (lp : cpu.end.gather_lp heap timers x all s = ok (.Ok (), all', s'))
    (rest : cpu.end.gather_loop heap timers (over l) all' s' = ok result) : cpu.end.gather_loop heap timers (over (x :: l)) all s = ok result := by
  rw [cpu.end.gather_loop.eq_def]
  apply run_bind (taken few)
  apply run_bind lp
  refine run_bind (a := .Continue ()) rfl ?_
  exact rest
theorem gather_ends : cpu.end.gather_loop heap timers (over []) all s = ok (.Ok (), all, s) := by
  rw [cpu.end.gather_loop.eq_def]
  exact run_bind ended rfl
end
calls first₀ := cpu.end.gather_lp heap timers next₂.2 empty₀ (v []) using [next₂, empty₀, hosts₁, ports₁, none₄]
value gathered := cpu.end.gather heap timers took₂.2.1.lps empty₀ (v []) by
  unfold cpu.end.gather
  apply run_bind (a := (took₂.2.1.lps : alloc.vec.into_iter.IntoIter _)) rfl
  simp only [took₂]
  apply gathers rfl
  · exact first₀_eq
  apply gathers rfl
  · outside [heap, timers, place_cons, place_nil, ↓taken₁]
  apply gathers rfl
  · outside [heap, timers, place_cons, place_nil, ↓taken₁]
  apply gathers rfl
  · outside [heap, timers, place_cons, place_nil, ↓taken₁]
  apply gathers rfl
  · outside [heap, timers, place_cons, place_nil, ↓taken₁]
  apply gathers rfl
  · outside [heap, timers, place_cons, place_nil, ↓taken₁]
  exact gather_ends
end DispatchProof.Accept.Reno.Whole
