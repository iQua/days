import Proof.Dispatch.PauseArrival
import Proof.Dispatch.CreditLaws
import Proof.Dispatch.HostChoice
import Proof.Pfc.PortStateControllers

/-! # What the scheduling theorems and the specification take from a pause frame

`pause_once` says that the state and the event fix the step. `command_spec` and `ring_spec` say
that the controller sets, the release of the class and the wake-up are those of the PFC
specification, in every run. `resume_spec` says how the parked pairs start again, for a class of
Go-back-N pairs. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open PfcControl.Reception (Holds)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- What a frame does besides the controller sets is fixed. -/
theorem Resumed.once {a : Raw} {net : image.SimulationImage} {p : Nat} {change : scalar.pfc.Change}
    {queue : List Nat} {seen : List Seen} {busy : Option event.PayloadId} {pending : Bool} {parked : Parks}
    {gens : stage_index.ProbedTable image.FlowGeneratorState} {pairs : Option roce_selective.HostSelectiveRoceState}
    {ready ready' : Option event.PayloadId} {wake wake' : Bool} {left left' : Parks}
    {after after' : stage_index.ProbedTable image.FlowGeneratorState} {timers timers' : List (event.PayloadId × U64)}
    (one : Resumed a net p change queue seen busy pending parked gens pairs ready wake left after timers)
    (two : Resumed a net p change queue seen busy pending parked gens pairs ready' wake' left' after' timers') :
    ready = ready' ∧ wake = wake' ∧ left = left' ∧ after = after' ∧ timers = timers' := by
  unfold Resumed at one two
  split at one
  · rename_i yes
    rw [ite_eq_left yes] at two
    obtain ⟨c, s, ps, rs, ts, first, claim, here, members, restarts, rfl, is⟩ := one
    obtain ⟨c', s', ps', rs', ts', first', claim', here', members', restarts', rfl, is'⟩ := two
    obtain rfl := ids_once (first.trans first'.symm)
    obtain ⟨rfl, rfl⟩ : ready = ready' ∧ wake = wake' := by simpa using claim.trans claim'.symm
    obtain rfl := Option.some.inj (here.symm.trans here')
    obtain rfl : ps = ps' := by simpa using members.symm.trans members'
    obtain ⟨rfl, -, rfl⟩ : after = after' ∧ rs = rs' ∧ ts = ts' := by simpa using restarts.symm.trans restarts'
    exact ⟨rfl, rfl, (Array.eq_iff ..).mpr (is.trans is'.symm), rfl, rfl⟩
  · rename_i no
    rw [ite_eq_right no] at two
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := one
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := two
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The state and the event fix the step of a pause frame.** -/
theorem pause_once {sent : Sent}
    {k input a plan plan' timer timer'} (one : pauseReplies sent k input a plan timer)
    (two : pauseReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, header, link, change, sets, busy, ready, wake, left, after, timers,
    came, kind, port, _, commands, serving, resumed, rfl, rfl⟩ := one
  obtain ⟨p', header', link', change', sets', busy', ready', wake', left', after', timers',
    came', kind', port', _, commands', serving', resumed', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl : header = header' := by simpa using kind.symm.trans kind'
  obtain rfl := Option.some.inj (port.symm.trans port')
  obtain ⟨rfl, rfl⟩ := commands.once commands'
  obtain rfl := ids_once (serving.trans serving'.symm)
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := resumed.once resumed'
  exact ⟨rfl, rfl⟩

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

/-! ## The wake-up -/

/-- The class of a queued packet. A packet without a flow has no class, so nothing pauses it. -/
def classOf (net : image.SimulationImage) (packet : Seen) : Nat :=
  ((packet.bind fun p => (flowAt net p.2.flow).map fun f => PfcControl.Admission.packetClass f p.2.kind)).getD 8

/-- The queue as the PFC specification reads it. -/
def waitingOf (net : image.SimulationImage) (queue : List Nat) (seen : List Seen) : List PfcControl.Waiting :=
  (queue.zip seen).map fun q => ⟨q.1, classOf net q.2⟩

theorem clear_spec {net : image.SimulationImage} {bits : Array Bool 8#usize} {m : LeanGuard.Days.Semantics.Pfc.PauseMask}
    (gates : PfcControl.Switch.Mask bits m) (outside : ∀ i, 8 ≤ i → m.getD i [] = []) (packet : Seen) :
    clear net bits packet = LeanGuard.Days.Semantics.Pfc.eligible m (classOf net packet) := by
  have none' : LeanGuard.Days.Semantics.Pfc.eligible m 8 = true := by
    simp [LeanGuard.Days.Semantics.Pfc.eligible, outside 8 (Nat.le_refl _)]
  cases packet with
  | none => simp [clear, classOf, none']
  | some p =>
    simp only [clear, classOf, Option.all_some, Option.bind_some]
    cases flowAt net p.2.flow with
    | none => simp [none']
    | some f =>
      simp only [Option.all_some, Option.map_some, Option.getD_some]
      by_cases small : PfcControl.Admission.packetClass f p.2.kind < 8
      · rw [gates _ small]; simp
      · have past : bits.val.length ≤ PfcControl.Admission.packetClass f p.2.kind := by simpa using small
        rw [List.getElem?_eq_none past]
        simp [LeanGuard.Days.Semantics.Pfc.eligible, outside _ (Nat.not_lt.mp small)]

/-- **The wake-up is the one of the PFC specification**: the ready event names the packet that
    the specification chooses, and the ready bit is the specification's. -/
theorem ring_spec {a : Raw} {net : image.SimulationImage} {n : Nat} {change : scalar.pfc.Change}
    {queue : List Nat} {seen : List Seen} {busy : Option event.PayloadId} {pending : Bool} {parked : Parks}
    {gens after : stage_index.ProbedTable image.FlowGeneratorState} {pairs : Option roce_selective.HostSelectiveRoceState}
    {ready : Option event.PayloadId} {wake : Bool} {left : Parks} {timers : List (event.PayloadId × U64)}
    {p : PfcControl.Port} {f : PfcControl.Frame} {owner : PfcControl.Owner}
    (step : Resumed a net n change queue seen busy pending parked gens pairs ready wake left after timers)
    (released : change.released = PfcControl.released p f)
    (gates : PfcControl.Switch.Mask change.paused (f.maskAfter p.mask))
    (outside : ∀ i, 8 ≤ i → p.mask.getD i [] = []) (small : f.header.priority < 8)
    (waiting : p.waiting = waitingOf net queue seen) (serving : p.busy = busy.map UScalar.val) (bit : p.ready = pending) :
    ready.map UScalar.val = PfcControl.wake p f ∧ wake = (PfcControl.step owner p f).port.ready := by
  have port : (PfcControl.step owner p f).port.ready = (p.ready || (PfcControl.wake p f).isSome) := rfl
  rw [port]
  unfold Resumed at step
  split at step
  · rename_i yes
    obtain ⟨c, _, _, _, _, first, claim, _⟩ := step
    have outside' : ∀ i, 8 ≤ i → (f.maskAfter p.mask).getD i [] = [] := fun i big =>
      (PfcControl.step_other_priority .switch p f (by omega)).trans (outside i big)
    have chosen : (p.waiting.find? fun w => LeanGuard.Days.Semantics.Pfc.eligible (f.maskAfter p.mask) w.priority).map
        PfcControl.Waiting.payload = c.map UScalar.val := by
      rw [first, waiting, waitingOf, List.find?_map, Option.map_map, firstClear]
      have : (fun q : Nat × Seen => clear net change.paused q.2) =
          (fun w : PfcControl.Waiting => LeanGuard.Days.Semantics.Pfc.eligible (f.maskAfter p.mask) w.priority) ∘
            (fun q => ⟨q.1, classOf net q.2⟩) := funext fun q => clear_spec gates outside' q.2
      rw [this]; rfl
    unfold PfcControl.wake
    rw [← released, yes, chosen, serving, bit]
    unfold rung at claim
    cases busy <;> cases pending <;> cases c <;> simp at claim <;> obtain ⟨rfl, rfl⟩ := claim <;> simp
  · rename_i no
    obtain ⟨rfl, rfl, _⟩ := step
    have silent : PfcControl.wake p f = none := by
      unfold PfcControl.wake; rw [← released]; simp [no]
    simp [silent, bit]

/-! ## The restarts -/

private theorem positions_from (it : alloc.collections.btree.set.Iter Usize) (row out : alloc.vec.Vec Usize)
    (run : scalar.pfc.resume.members_loop it row = ok out) : out.val = row.val ++ it.rest := by
  obtain ⟨rest⟩ := it
  induction rest generalizing row with
  | nil =>
    rw [scalar.pfc.resume.members_loop.eq_def] at run
    obtain ⟨_, step, run⟩ := bound run
    cases same step
    cases same run; simp
  | cons x xs ih =>
    rw [scalar.pfc.resume.members_loop.eq_def] at run
    obtain ⟨_, step, run⟩ := bound run
    cases same step
    obtain ⟨row1, push, run⟩ := bound run
    rw [ih _ run, DispatchProof.Route.pushed push]; simp

/-- The positions that restart are the parked ones of the class, in the stored order. -/
theorem positions_all {s : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global}
    {row : alloc.vec.Vec Usize} (run : scalar.pfc.resume.members s = ok row) : row.val = s.entries := by
  unfold scalar.pfc.resume.members at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, iter, run⟩ := bound run
  cases same iter
  simpa [alloc.vec.Vec.with_capacity] using positions_from _ _ _ run

/-- **How the pairs start again after a release**, for a class of Go-back-N pairs: each pair of
    `qs`, in this order, takes the resume step of the PFC specification. `view` relates the
    pairs to the parked senders of the class. If the frame does not release the class, no pair
    changes (`Resumed`). -/
theorem resume_spec {a : Raw} {net : image.SimulationImage} {n : Nat} {change : scalar.pfc.Change}
    {queue : List Nat} {seen : List Seen} {busy : Option event.PayloadId} {pending : Bool} {parked : Parks}
    {gens after : stage_index.ProbedTable image.FlowGeneratorState}
    {ready : Option event.PayloadId} {wake : Bool} {left : Parks} {timers : List (event.PayloadId × U64)}
    {waits : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global} {qs : List PfcControl.Host.Pair}
    (step : Resumed a net n change queue seen busy pending parked gens none ready wake left after timers)
    (yes : change.released = true) (here : parked.val[n]? = some waits)
    (which : qs.map (·.position) = waits.entries.map UScalar.val)
    (view : PfcControl.Host.PairTable
      scalar.host.TransitionState.receive_pause.closure_2.Insts.CoreOpsFunctionFnTupleFlowIdResultU8ExecutionError net
      a.key.time_ns.val gens.items qs) (room : 2 * qs.length ≤ Usize.max) :
    ∃ records timers', timers = timers'.val ∧
      PfcControl.Host.Batch a gens.items (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
        (qs.map fun q => q.resume a.key.time_ns.val net.stop_time_ns.val) (.Ok ()) after.items records timers' := by
  unfold Resumed at step
  rw [ite_eq_left yes] at step
  obtain ⟨_, waits', positions, records, timers', _, _, here', members, run, rfl, _⟩ := step
  obtain rfl := Option.some.inj (here.symm.trans here')
  obtain ⟨status, final, out, timers1, ran, batch⟩ := PfcControl.Host.restart_all_refines (parent := a) gens net.stop_time_ns
    (listed_from (turn := scalar.host.TransitionState.receive_pause.closure_1.Insts.CoreOpsFunctionFnMutTupleOptionUsize)
      (fun _ => rfl) qs 0#usize (by rw [positions_all members]; simpa using which)) view room
  obtain ⟨rfl, rfl, rfl, rfl⟩ : core.result.Result.Ok () = status ∧ after = final ∧ records = out ∧ timers' = timers1 := by
    simpa using run.symm.trans ran
  exact ⟨records, timers', rfl, batch⟩

end DispatchProof.HostArm
