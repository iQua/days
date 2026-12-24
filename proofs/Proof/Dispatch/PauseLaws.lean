import Proof.Dispatch.PauseArrival
import Proof.Dispatch.HostChoice
import Proof.Pfc.PortStateControllers

/-! # What the scheduling theorems and the specification take from a pause frame

`command_spec` says that the controller sets and the release of the class are those of the PFC specification, in every run.
`clear_spec` says the same of the test whether a queued packet may go. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open PfcControl.Reception (Holds)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The controller sets -/

/-- The controllers that pause a class, in the stored order. -/
abbrev holders (s : alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global) : List event.NodeId := s.entries

private theorem members_from (it : alloc.collections.btree.set.Iter event.NodeId) (row out : alloc.vec.Vec event.NodeId)
    (run : alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.members_loop
      it row = ok out) : out.val = row.val ++ it.rest := by
  obtain ⟨rest⟩ := it
  induction rest generalizing row with
  | nil =>
    rw [alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.members_loop.eq_def] at run
    obtain ⟨_, step, run⟩ := bound run
    cases same step
    cases same run; simp
  | cons x xs ih =>
    rw [alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.members_loop.eq_def] at run
    obtain ⟨_, step, run⟩ := bound run
    cases same step
    obtain ⟨row1, push, run⟩ := bound run
    rw [ih _ run, DispatchProof.Route.pushed push]; simp

/-- `members` copies the set. -/
theorem members_all {s : alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global}
    {row : alloc.vec.Vec event.NodeId} (run : setOps.members s = ok row) : row.val = holders s := by
  change alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.members s = _ at run
  unfold alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.members at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, iter, run⟩ := bound run
  cases same iter
  simpa [alloc.vec.Vec.with_capacity] using members_from _ _ _ run

private theorem matches_from (row : Slice event.NodeId) (it : alloc.collections.btree.set.Iter event.NodeId)
    (i n : Usize) (same' b : Bool)
    (run : alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.matches_loop
      it row i same' = ok (n, b)) :
    n.val = i.val + it.rest.length ∧ (b = true → same' = true ∧ it.rest = (row.val.drop i.val).take it.rest.length) := by
  obtain ⟨rest⟩ := it
  induction rest generalizing i same' with
  | nil =>
    rw [alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.matches_loop.eq_def] at run
    obtain ⟨_, step, run⟩ := bound run
    cases same step
    cases same run; simp
  | cons x xs ih =>
    rw [alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.matches_loop.eq_def] at run
    obtain ⟨_, step, run⟩ := bound run
    cases same step
    dsimp only [List.head?_cons, List.tail_cons] at run
    obtain ⟨⟨it2, same2⟩, test, run⟩ := bound run
    obtain ⟨j, add, run⟩ := bound run
    have jv : j.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [add] at this; simpa using this.2.1
    have next : it2 = ⟨xs⟩ ∧ (same2 = true → same' = true ∧ row.val[i.val]? = some x) := by
      split at test
      · rename_i yes
        obtain ⟨b1, eq, test⟩ := bound test
        cases same test
        refine ⟨rfl, fun good => ⟨yes, ?_⟩⟩
        subst good
        split at eq
        · obtain ⟨id, read, eq⟩ := bound eq
          rw [Slice.index_usize, Slice.getElem?_Usize_eq] at read
          have : id = x := by
            unfold event.NodeId.Insts.CoreCmpPartialEqNodeId.eq at eq
            simpa using eq
          cases h : row.val[i.val]? <;> simp [h] at read; rw [read, this]
        · cases same eq
      · cases same test; exact ⟨rfl, by simp⟩
    obtain ⟨rfl, good⟩ := next
    obtain ⟨count, all⟩ := ih j same2 run
    refine ⟨by simp only [List.length_cons] at count ⊢; omega, fun yes => ?_⟩
    obtain ⟨yes2, rest⟩ := all yes
    obtain ⟨yes1, here⟩ := good yes2
    refine ⟨yes1, ?_⟩
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp here
    rw [List.drop_eq_getElem_cons inside, value, List.length_cons, List.take_succ_cons]
    simp only at rest
    rw [← jv, ← rest]

/-- **A set that matches a list has exactly its members, in its order.** -/
theorem matches_all {s : alloc.collections.btree.set.BTreeSet event.NodeId alloc.alloc.Global}
    {row : Slice event.NodeId} (run : setOps.«matches» s row = ok true) : holders s = row.val := by
  change alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.matches s row = _ at run
  unfold alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.matches at run
  obtain ⟨_, iter, run⟩ := bound run
  cases same iter
  obtain ⟨⟨n, b⟩, loop, run⟩ := bound run
  obtain ⟨count, all⟩ := matches_from _ _ _ _ _ _ loop
  try simp only [uncurry] at run
  split at run
  · rename_i yes
    have size : n = Slice.len row := by simpa using run
    have size : s.entries.length = row.val.length := by
      have := congrArg UScalar.val size
      simp only [Slice.len_val, Slice.length] at this; simp only at count; simpa using count.symm.trans this
    have := (all yes).2
    simpa [size] using this
  · cases same run

/-- **The controller sets and the gate after the frame are those of the PFC specification**,
    and the class is released exactly when the specification says so. `ordered` is about the set of
    the frame's class: a `BTreeSet` keeps its members in order, and the extracted model of it does
    not say so. -/
theorem command_spec {a : Raw} {header : image.PfcHeader} {sets sets' : Paused} {change : scalar.pfc.Change}
    {p : PfcControl.Port} {f : PfcControl.Frame} (step : Commands a header sets change sets')
    (frame : PfcControl.Reception.Control a header f) (before : Holds holders sets p.mask)
    (ordered : (p.mask.getD f.header.priority []).Pairwise (· < ·)) :
    change.released = PfcControl.released p f ∧ PfcControl.Switch.Mask change.paused (f.maskAfter p.mask) ∧
      Holds holders sets' (f.maskAfter p.mask) := by
  obtain ⟨old, row, bits, held, new, here, members, mask, apply, commit, is⟩ := step
  have all := members_all members
  obtain ⟨old', slot, eq⟩ := before _ frame.bound
  rw [← frame.priority] at slot
  obtain rfl := Option.some.inj (here.symm.trans slot)
  have gates : PfcControl.Switch.Mask bits p.mask := by
    intro i small
    obtain ⟨s, at', view⟩ := before i small
    rw [masked mask i small]
    simp only [openAt, at', Option.all_some, LeanGuard.Days.Semantics.Pfc.eligible, ← view, List.isEmpty_map]
  have inp : PfcControl.Switch.Input ⟨0#u64, row, bits, none, p.ready, 0#u64⟩ a header
      { p with busy := none, cursor := 0 } f :=
    ⟨frame.frame, frame.link, frame.priority, frame.action, frame.bound, rfl, all ▸ eq, ordered, by
      unfold scalar.pfc.apply at apply
      obtain ⟨_, assign, _⟩ := bound apply
      have strict : row.val.Pairwise fun a b => a.val < b.val := by
        rw [all]; exact List.pairwise_map.mp (eq ▸ ordered)
      simpa [alloc.vec.Vec.deref] using PfcControl.Switch.assign_room (by simpa [alloc.vec.Vec.deref] using strict) assign,
      gates, rfl, rfl, rfl⟩
  obtain ⟨edit, run, view, released, after⟩ := PfcControl.Switch.apply_refines inp
  obtain rfl : change = edit := by simpa using apply.symm.trans run
  refine ⟨released, after, ?_⟩
  have stored : holders new = change.record.after_controllers.val := by
    unfold scalar.pfc.commit at commit
    obtain ⟨⟨new', _⟩, _, commit⟩ := bound commit
    obtain ⟨b, check, commit⟩ := bound commit
    obtain ⟨_, sure, commit⟩ := bound commit
    cases same commit
    cases b with
    | false => simp [massert] at sure
    | true => simpa [alloc.vec.Vec.deref] using matches_all check
  intro j small
  rw [is, frame.priority]
  by_cases same' : j = f.header.priority
  · subst same'
    exact ⟨new, List.getElem?_set_self (by simpa using small), by rw [stored]; exact view.after⟩
  · rw [List.getElem?_set_ne (Ne.symm same')]
    have other : (f.maskAfter p.mask).getD j [] = p.mask.getD j [] :=
      PfcControl.step_other_priority .switch p f same'
    rw [other]
    exact before j small

/-- Every state of the controller sets has a mask of the specification. -/
theorem mask_exists (sets : Paused) : ∃ m : LeanGuard.Days.Semantics.Pfc.PauseMask,
    Holds holders sets m ∧ ∀ i, 8 ≤ i → m.getD i [] = [] := by
  have fill : ∀ n ≤ 8, ∃ m : LeanGuard.Days.Semantics.Pfc.PauseMask,
      (∀ i < n, ∃ s, sets.val[i]? = some s ∧ (holders s).map (·.val) = m.getD i []) ∧ ∀ i, n ≤ i → m.getD i [] = [] := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨∅, by simp, by simp⟩
    | succ n ih =>
      intro fits
      obtain ⟨m, inside, outside⟩ := ih (by omega)
      have there : n < sets.val.length := by simpa using fits
      refine ⟨m.insert n ((holders sets.val[n]).map (·.val)), fun i less => ?_, fun i big => ?_⟩
      · by_cases last : i = n
        · subst last; exact ⟨_, List.getElem?_eq_getElem there, by simp⟩
        · obtain ⟨s, at', view⟩ := inside i (by omega)
          exact ⟨s, at', by rw [view, Std.HashMap.getD_insert]; simp [Ne.symm last]⟩
      · rw [Std.HashMap.getD_insert]; simp [show n ≠ i by omega, outside i (by omega)]
  exact fill 8 (Nat.le_refl _)

/-! ## The queued packets -/

/-- The class of a queued packet. A packet without a flow has no class, so nothing pauses it. -/
def seenClass (net : image.SimulationImage) (packet : Seen) : Nat :=
  ((packet.bind fun p => (flowAt net p.2.flow).map fun f => PfcControl.Admission.packetClass f p.2.kind)).getD 8

/-- The queue as the PFC specification reads it. -/
def queuedAs (net : image.SimulationImage) (queue : List Nat) (seen : List Seen) : List PfcControl.Waiting :=
  (queue.zip seen).map fun q => ⟨q.1, seenClass net q.2⟩

theorem clear_spec {net : image.SimulationImage} {bits : Array Bool 8#usize} {m : LeanGuard.Days.Semantics.Pfc.PauseMask}
    (gates : PfcControl.Switch.Mask bits m) (outside : ∀ i, 8 ≤ i → m.getD i [] = []) (packet : Seen) :
    clear net bits packet = LeanGuard.Days.Semantics.Pfc.eligible m (seenClass net packet) := by
  have none' : LeanGuard.Days.Semantics.Pfc.eligible m 8 = true := by
    simp [LeanGuard.Days.Semantics.Pfc.eligible, outside 8 (Nat.le_refl _)]
  cases packet with
  | none => simp [clear, seenClass, none']
  | some p =>
    simp only [clear, seenClass, Option.all_some, Option.bind_some]
    cases flowAt net p.2.flow with
    | none => simp [none']
    | some f =>
      simp only [Option.all_some, Option.map_some, Option.getD_some]
      by_cases small : PfcControl.Admission.packetClass f p.2.kind < 8
      · rw [gates _ small]; simp
      · have past : bits.val.length ≤ PfcControl.Admission.packetClass f p.2.kind := by simpa using small
        rw [List.getElem?_eq_none past]
        simp [LeanGuard.Days.Semantics.Pfc.eligible, outside _ (Nat.not_lt.mp small)]

end DispatchProof.HostArm
