import Proof.Round.End.CaseLead

/-! # `gather` on the LPs of the Reno case

Lean evaluates the loop over the six LPs that the worker returned. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open LocalCase (run_bind)
open scoped ThreadCase

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

/-- The iterator over a list that is written out. -/
def over {α : Type} (l : List α) : alloc.vec.into_iter.IntoIter α := (⟨lit l⟩ : alloc.vec.Vec α)
theorem taken {α : Type} {x : α} {l : List α} (few : Nat.ble (x :: l).length 4294967295 = true) : alloc.vec.into_iter.IteratorIntoIter.next (over (x :: l)) = ok (some x, over l) := by
  have val : (⟨lit (x :: l)⟩ : alloc.vec.Vec α).val = x :: l := lit_val _ few
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · next none' => exact absurd (val.symm.trans none') (by simp)
  · next y rest eq =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (val.symm.trans eq)
    rw [vslice]; rfl
theorem ended {α : Type} : alloc.vec.into_iter.IteratorIntoIter.next (over ([] : List α)) = ok (none, over []) := by
  have val : (⟨lit []⟩ : alloc.vec.Vec α).val = [] := lit_val _ rfl
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · next y rest eq => exact absurd (val.symm.trans eq) (by simp)
theorem taken₁ {α : Type} (x : α) : alloc.vec.into_iter.IteratorIntoIter.next ((⟨lit [x]⟩ : alloc.vec.Vec α) : alloc.vec.into_iter.IntoIter α) = ok (some x, ((⟨lit []⟩ : alloc.vec.Vec α) : alloc.vec.into_iter.IntoIter α)) := taken rfl

/-! ## The loop -/

calls hosts₁ := cpu.end.absent image.HostState (alloc.vec.Vec.len compiled.host_states) using [solo]
calls ports₁ := cpu.end.absent image.SwitchState (alloc.vec.Vec.len compiled.switch_states) using [solo]
calls none₄ := scalar.RunSummary.Insts.CoreDefaultDefault.default using [solo]
/-- The gathered parts before the first LP. -/
noncomputable def empty₀ : cpu.end.GatheredLps := ⟨hosts₁, ports₁, none₄, v [], v [], ⟨[]⟩, v [], v [], v [], v [], v [], v [], none⟩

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
