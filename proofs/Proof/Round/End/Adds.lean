import Proof.Round.End.Code

/-! # What `gather` has at its end

`AddsAll` says what the LPs add, one after the other. Here are its results for the whole list: each list of `GatheredLps` has the entries of all LPs, and each state is at the place of its node. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchProof LocalProof
open DispatchProof.Completion (retainedIn)
open DispatchProof.Resumed (segments)
open StoreProof (StoreInv storeMap payloadOf)

variable {H M : Type} {P : fel.PendingHeap H} {F : fel.TimerMap M} {lps : List (cpu.CpuLp H M)} {a b : cpu.end.GatheredLps} {u v : List scalar.SprayRuntime}

/-- A list of `GatheredLps` grows by what each LP has. -/
theorem AddsAll.list {α : Type} {f : cpu.end.GatheredLps → List α} {out : cpu.CpuLp H M → List α} (all : AddsAll P F lps a b u v)
    (one : ∀ {lp n s es a b u v}, Adds P F lp n s es a b u v → f b = f a ++ out lp) : f b = f a ++ lps.flatMap out := by
  induction all with
  | nil => simp
  | cons first _ ih => rw [ih, one first, List.flatMap_cons, List.append_assoc]

theorem AddsAll.sprays (all : AddsAll P F lps a b u v) : v = u ++ lps.flatMap (·.transitions.spray.toList) := by
  induction all with
  | nil => simp
  | cons first _ ih => rw [ih, first.spray, List.flatMap_cons, List.append_assoc]

theorem AddsAll.apart (all : AddsAll P F lps a b u v) : b.spray = a.spray := by
  induction all with
  | nil => rfl
  | cons first _ ih => rw [ih, first.apart]

open Classical in
/-- The pending events of an LP, in the order in which the code returns them. -/
noncomputable def drained (P : fel.PendingHeap H) (F : fel.TimerMap M) (lp : cpu.CpuLp H M) : List event.Event :=
  if h : ∃ es, fel.FutureEvents.into_events P F lp.futures = ok es then h.choose.val else []

theorem drained_is {lp : cpu.CpuLp H M} {es : alloc.vec.Vec event.Event} (run : fel.FutureEvents.into_events P F lp.futures = ok es) : drained P F lp = es.val := by
  unfold drained
  split
  · next h => exact congrArg _ (ok_injective (h.choose_spec.symm.trans run))
  · next h => exact absurd ⟨es, run⟩ h

theorem AddsAll.events (all : AddsAll P F lps a b u v) : b.pending_events.val = a.pending_events.val ++ lps.flatMap (drained P F) :=
  all.list (f := (·.pending_events.val)) fun one => by rw [one.events, drained_is one.drained]

/-- A number that a run counts. -/
structure Counts (f : DaysExecutor.RunSummary → Nat) : Prop where
  zero : f .zero = 0
  add : ∀ x y, f (x.add y) = f x + f y

theorem AddsAll.counts {f : DaysExecutor.RunSummary → Nat} (count : Counts f) (all : AddsAll P F lps a b u v) :
    f (EndCode.counts b.summary) = f (EndCode.counts a.summary) + (lps.map fun lp => f (EndCode.counts lp.transitions.summary)).sum := by
  induction all with
  | nil => simp
  | cons first _ ih => rw [ih, first.summary, count.add, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem AddsAll.observed (all : AddsAll P F lps a b u v) (none' : ∀ lp ∈ lps, lp.transitions.observed_packets.entries = []) :
    retainedIn b.observed_packets = retainedIn a.observed_packets := by
  induction all with
  | nil => rfl
  | cons first _ ih =>
    rw [ih fun lp mem => none' lp (List.mem_cons_of_mem _ mem), first.observed, none' _ List.mem_cons_self]; rfl

/-! ## The states -/

/-- The state `s` of node `n` is at its place. -/
def Stands (n : Node) (b : cpu.end.GatheredLps) : scalar.LocalNodeState → Prop
  | .Host h => b.host_states.val[(home n).val]? = some (some h)
  | .Switch w => b.switch_states.val[(home n).val]? = some (some w)

private theorem put_keeps {α : Type} {l : List (Option α)} {i j : Nat} {x y : α} (free : l[i]? = some none) (at' : l[j]? = some (some y)) : (l.set i (some x))[j]? = some (some y) := by
  rw [List.getElem?_set_ne]; · exact at'
  rintro rfl; cases free.symm.trans at'

theorem Placed.keeps {n k : Node} {s t : scalar.LocalNodeState} (put : Placed n a b s) (stands : Stands k a t) : Stands k b t := by
  cases s <;> obtain ⟨free, now, same⟩ := put <;> cases t <;> simp only [Stands] at stands ⊢ <;> simp only [now, same]
  · exact put_keeps free stands
  · exact stands
  · exact stands
  · exact put_keeps free stands

theorem Placed.stands {n : Node} {s : scalar.LocalNodeState} (put : Placed n a b s) : Stands n b s := by
  cases s <;> obtain ⟨free, now, _⟩ := put <;> simp only [Stands, now] <;> exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp free).1

theorem Placed.sizes {n : Node} {s : scalar.LocalNodeState} (put : Placed n a b s) :
    b.host_states.val.length = a.host_states.val.length ∧ b.switch_states.val.length = a.switch_states.val.length := by
  cases s <;> obtain ⟨_, now, same⟩ := put <;> simp [now, same]

theorem AddsAll.sizes (all : AddsAll P F lps a b u v) : b.host_states.val.length = a.host_states.val.length ∧ b.switch_states.val.length = a.switch_states.val.length := by
  induction all with
  | nil => exact ⟨rfl, rfl⟩
  | cons first _ ih => exact ⟨ih.1.trans first.placed.sizes.1, ih.2.trans first.placed.sizes.2⟩

theorem AddsAll.stays (all : AddsAll P F lps a b u v) {k : Node} {t : scalar.LocalNodeState} (stands : Stands k a t) : Stands k b t := by
  induction all with
  | nil => exact stands
  | cons first _ ih => exact ih (first.placed.keeps stands)

theorem AddsAll.keeps (all : AddsAll P F lps a b u v) {d : image.PacketDescriptor} (mem : d ∈ a.resident_packets.val) : d ∈ b.resident_packets.val := by
  induction all with
  | nil => exact mem
  | cons first _ ih => obtain ⟨_, eq, _⟩ := first.residents; exact ih (eq ▸ List.mem_append_left _ mem)

/-- **What each LP has added.** -/
theorem AddsAll.each (all : AddsAll P F lps a b u v) {lp : cpu.CpuLp H M} (mem : lp ∈ lps) : ∃ n s es, lp.transitions.local_node = some n ∧ Out lp.transitions n s ∧
    fel.FutureEvents.into_events P F lp.futures = ok es ∧ Stands n b s ∧ (StoreInv payloadOf lp.transitions.packets →
      ∀ d, (∃ r, storeMap payloadOf lp.transitions.packets d.id.val = some r ∧ r.descriptor = d) → Used lp es.val s d.id → d ∈ b.resident_packets.val) := by
  induction all with
  | nil => cases mem
  | @cons lp' _ _ _ _ _ _ _ n s es first rest ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨ds, eq, has⟩ := first.residents
      exact ⟨n, s, es, first.node, first.out, first.drained, rest.stays first.placed.stands, fun inv d stored used =>
        rest.keeps (eq ▸ List.mem_append_right _ ((has inv d).mpr ⟨stored, used⟩))⟩
    · exact ih mem

/-- Each packet of the list was at an LP. -/
theorem AddsAll.known (all : AddsAll P F lps a b u v) (inv : ∀ lp ∈ lps, StoreInv payloadOf lp.transitions.packets) {d : image.PacketDescriptor} (mem : d ∈ b.resident_packets.val) :
    d ∈ a.resident_packets.val ∨ ∃ lp ∈ lps, ∃ r, storeMap payloadOf lp.transitions.packets d.id.val = some r ∧ r.descriptor = d := by
  induction all with
  | nil => exact .inl mem
  | cons first _ ih =>
    rcases ih (fun lp mem => inv lp (List.mem_cons_of_mem _ mem)) mem with mem | ⟨lp, inside, has⟩
    · obtain ⟨ds, eq, has⟩ := first.residents
      rw [eq] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact .inl mem
      · exact .inr ⟨_, List.mem_cons_self, ((has (inv _ List.mem_cons_self) d).mp mem).1⟩
    · exact .inr ⟨lp, List.mem_cons_of_mem _ inside, has⟩

end EndCode
