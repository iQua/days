import Proof.Round.End.Gives
import Proof.Accept.AdaptiveChecks

/-! # Assembly of the switch memories

The coordinator begins with the rows of the image. A host contributes
nothing. Each switch replaces its own row with the worker's copy. The
argument is independent of the order in which workers report. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live
open DispatchProof LocalProof RoundProof

variable {H M A : Type} {c : Containers H M A} {P : fel.PendingHeap H} {F : fel.TimerMap M}
  {lps : List (cpu.CpuLp H M)} {a b : cpu.end.GatheredLps} {u v : List scalar.SprayRuntime}

theorem AddsAll.memory_size (adds : AddsAll P F lps a b u v) :
    b.switches.val.length = a.switches.val.length := by
  induction adds with
  | nil => rfl
  | cons one _ ih =>
    rw [ih, one.memory, addMemory]
    split <;> simp

/-- A write to a different slot preserves this one. A write here
    supplies the final row, whether or not another LP has reported yet. -/
theorem AddsAll.memory_row (adds : AddsAll P F lps a b u v)
    (i : Nat) (row : adaptive.AdaptiveState) (inside : i < a.switches.val.length)
    (own : ∀ lp ∈ lps, lp.transitions.local_node = some lp.node ∧
      ((home lp.node).val = i → ∀ st, memoryAt lp.transitions.spray 0 = some st → st = row))
    (held : a.switches.val[i]? = some row ∨
      ∃ lp ∈ lps, (home lp.node).val = i ∧ memoryAt lp.transitions.spray 0 = some row) :
    b.switches.val[i]? = some row := by
  induction adds with
  | nil => exact held.resolve_right (by simp)
  | @cons lp lps a b c u v w n s es one more ih =>
    obtain ⟨node, correct⟩ := own lp List.mem_cons_self
    obtain rfl : n = lp.node := Option.some.inj (one.node.symm.trans node)
    have write : b.switches.val = match memoryAt lp.transitions.spray 0 with
        | none => a.switches.val
        | some st => a.switches.val.set (home lp.node).val st := by
      rw [one.memory]
      simp only [addMemory, List.head?_eq_getElem?, memoryAt]
      cases lp.transitions.spray.bind (fun r => r.switches.val[0]?) <;> rfl
    refine ih ?_ (fun lp' mem => own lp' (List.mem_cons_of_mem _ mem)) ?_
    · rw [write]; split <;> simpa
    rcases held with old | ⟨lp', mem, at', has⟩
    · left
      rw [write]
      cases eq : memoryAt lp.transitions.spray 0 with
      | none => exact old
      | some st =>
        by_cases slot : (home lp.node).val = i
        · simp only [slot, correct slot st eq, List.getElem?_set_self inside]
        · rw [List.getElem?_set_ne slot]; exact old
    · rcases List.mem_cons.mp mem with rfl | mem
      · left
        rw [write, has, at']
        exact List.getElem?_set_self inside
      · exact .inr ⟨lp', mem, at', has⟩

variable {left : Nat → Prop} {pin : Node → Nat → Prop} {o : State × (Node → State)}
  {g : State} {pending : List Event} {z : Node → Seat}

/-- Every physical switch contributes exactly its final memory. At
    indices beyond the table the serial state still agrees with the image. -/
theorem Last.memories (L : Last c left pin o g pending z lps) (adds : AddsAll P F lps a b u v)
    {plan : spray.SprayImage} {runtime : scalar.SprayRuntime}
    (checked : AdaptiveProof.Initial.Passed g.image plan) (remember : Completion.Remembers g)
    (present : g.spray = some runtime) (start : a.switches.val = plan.switches.val) :
    b.switches.val = runtime.switches.val := by
  have size := checked.switches.2.1.trans L.sizes.2
  have placed (lp : cpu.CpuLp H M) (mem : lp ∈ lps) :
      lp.transitions.local_node = some lp.node ∧ OwnMemory lp.node g.spray lp.transitions.spray := by
    rw [← (L.lps lp mem).1]
    have part := L.whole.part _ (L.node mem)
    exact ⟨part.mine, part.sprays.memory⟩
  apply List.ext_getElem?
  intro i
  by_cases low : i < g.switch_states.val.length
  · obtain ⟨n, mem, role, eq⟩ := slot_node L.switches low
    have kind : n.kind = .Switch := by cases h : n.kind <;> rw [h] at role <;> first | rfl | cases role
    have slot : (home n).val = n.state_slot.val := StoreProof.cast_u32 _
    have idx : n.state_slot.val = i := slot.symm.trans eq
    have bound : n.state_slot.val < g.image.switch_states.val.length := by rw [idx, L.sizes.2]; exact low
    obtain ⟨st, here, _⟩ := remember plan runtime n.state_slot _ checked present (List.getElem?_eq_getElem bound)
    rw [idx] at here
    have serial : memoryAt g.spray i = some st := by rw [present]; exact here
    rw [here]
    refine adds.memory_row _ _ (by rw [start, size]; exact low) (fun lp inside => ?_) (.inr ?_)
    · obtain ⟨mine, own⟩ := placed lp inside
      refine ⟨mine, fun at' state has => ?_⟩
      rw [own, at', serial] at has
      split at has
      · exact (Option.some.inj has).symm
      · cases has
    · obtain ⟨lp, inside, same⟩ := L.lp mem
      refine ⟨lp, inside, by rw [same, eq], ?_⟩
      have own := (placed lp inside).2
      rw [own, same, ite_eq_left kind, eq, serial]
  · have out := L.whole.unowned i fun n mem switch eq => by
      apply low
      rw [eq, show (home n).val = _ from StoreProof.cast_u32 n.state_slot]
      exact (L.switches.2 _).mp (List.mem_filterMap.mpr ⟨n, mem, by simp [switch]⟩)
    rw [memoryAt, present, checked.present, Option.bind_some, Option.bind_some] at out
    rw [out, List.getElem?_eq_none (by rw [adds.memory_size, start, size]; exact Nat.le_of_not_gt low)]
    symm
    exact List.getElem?_eq_none (by rw [size]; exact Nat.le_of_not_gt low)

end EndCode
