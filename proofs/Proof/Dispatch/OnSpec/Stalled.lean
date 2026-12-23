import Proof.Dispatch.OnSpec.RoceSound
import Proof.Dispatch.PauseSound
import Proof.Dispatch.StageIndex

/-! # Which queue pairs wait for the link of their host

A pair that the link stops enters the set of its class. An acknowledgment, a timeout or a release takes it out. This file
proves for each step of a Go-back-N pair that the pair is in the set afterwards exactly if it waits for the link
(`Stalled`), and that no other pair moves. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm RoceProof
open PfcControl.Grid (senderConfig senderState status)
open PfcControl.HostRole (ParkedWork)

/-! ## The sets -/

/-- The set of a class in ascending order, by position. -/
def Ordered8 (parked : Rooms) : Prop := ∀ w ∈ parked.val, (members w).Pairwise (· < ·)

/-- **`new` differs from `old` at most at the position `i` of the class `cls`.** `now` says how: from whether the pair was in the
    set to whether it is. -/
def Edits (old new : Rooms) (cls : U8) (i : Nat) (now : Prop → Prop) : Prop := Ordered8 old → Ordered8 new ∧
  ∀ (c : Nat) w', new.val[c]? = some w' → ∃ w, old.val[c]? = some w ∧
    ∀ j, j ∈ members w' ↔ if c = cls.val ∧ j = i then now (j ∈ members w) else j ∈ members w

theorem Edits.as {old new : Rooms} {cls : U8} {i : Nat} {now now' : Prop → Prop} (edit : Edits old new cls i now)
    (same' : ∀ p, now p ↔ now' p) : Edits old new cls i now' := by
  obtain rfl : now = now' := funext fun p => propext (same' p)
  exact edit

theorem Edits.refl (parked : Rooms) (cls : U8) (i : Nat) : Edits parked parked cls i id :=
  fun old => ⟨old, fun _ w' at' => ⟨w', at', fun _ => by simp⟩⟩

private theorem opened {sets : Rooms} {cls : U8} {i : Usize} {w} {back : _ → Rooms}
    (cast : lift (core.convert.num.FromUsizeU8.from cls) = ok i) (run : Array.index_mut_usize sets i = ok (w, back)) :
    i.val = cls.val ∧ sets.val[cls.val]? = some w ∧ ∀ w', (back w').val = sets.val.set cls.val w' := by
  cases same cast
  have is : (core.convert.num.FromUsizeU8.from cls).val = cls.val := core.convert.num.FromUsizeU8.from_val_eq cls
  unfold Array.index_mut_usize Array.index_usize at run
  rw [Array.getElem?_Usize_eq, is] at run
  cases here : sets.val[cls.val]? with
  | none => simp [here] at run
  | some w1 =>
    simp only [here, bind_tc_ok] at run
    cases same run
    exact ⟨is, rfl, fun w' => by rw [Array.set_val_eq, is]⟩

private theorem edited {sets new : Rooms} {cls : U8} {w w1} {i : Nat} {now : Prop → Prop} (at' : sets.val[cls.val]? = some w)
    (is : new.val = sets.val.set cls.val w1) (does : (members w).Pairwise (· < ·) → (members w1).Pairwise (· < ·) ∧
      ∀ j, j ∈ members w1 ↔ if j = i then now (j ∈ members w) else j ∈ members w) : Edits sets new cls i now := by
  intro old
  obtain ⟨order, rel⟩ := does (old w (List.mem_of_getElem? at'))
  refine ⟨fun x mem => ?_, fun c w' there => ?_⟩ <;> rw [is] at *
  · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    exacts [old x mem, order]
  · by_cases mine : c = cls.val
    · subst mine
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
      obtain rfl := Option.some.inj there
      exact ⟨w, at', by simpa using rel⟩
    · rw [List.getElem?_set_ne (Ne.symm mine)] at there
      exact ⟨w', there, by simp [mine]⟩

/-- A pair leaves the set of its class. -/
theorem unparked {link link' : Option image.HostPfcState} {cls : U8} {position : Usize}
    (run : scalar.host.timeout.unpark link cls position = ok link') :
    ∀ l', link' = some l' → ∃ l, link = some l ∧ l' = { l with pause_parked := l'.pause_parked } ∧
      Edits l.pause_parked l'.pause_parked cls position.val fun _ => False := by
  intro l' some'
  unfold scalar.host.timeout.unpark at run
  cases link with
  | none => cases same run; cases some'
  | some l =>
  obtain ⟨i, cast, run⟩ := bound run
  obtain ⟨⟨w, back⟩, index, run⟩ := bound run
  obtain ⟨⟨there, w1⟩, remove, run⟩ := bound run
  cases same run
  cases some'
  obtain ⟨_, at', put⟩ := opened cast index
  refine ⟨l, rfl, rfl, edited at' (put w1) fun old => ⟨(set_removed remove old).1, fun j => ?_⟩⟩
  rw [(set_removed remove old).2]; split <;> simp [*]

theorem removed {sets : Rooms} {o : Option Rooms} {cls : U8} {position : Usize}
    (run : scalar.pfc.host.remove alloc.collections.btree.set.BTreeSetUsizeGlobal.Insts.Days_executorScalarPfcReceptionParked (some sets)
      cls (some position) = ok o) : ∃ sets', o = some sets' ∧ Edits sets sets' cls position.val fun _ => False := by
  unfold scalar.pfc.host.remove at run
  obtain ⟨i, cast, run⟩ := bound run
  obtain ⟨⟨w, back⟩, index, run⟩ := bound run
  obtain ⟨w1, take, run⟩ := bound run
  cases same run
  obtain ⟨⟨there, w2⟩, remove, take⟩ := bound (show alloc.collections.btree.set.BTreeSetUsizeGlobal.Insts.Days_executorScalarPfcReceptionParked.remove
    w position = ok w1 from take)
  cases same take
  obtain ⟨_, at', put⟩ := opened cast index
  refine ⟨_, rfl, edited at' (put w1) fun old => ⟨(set_removed remove old).1, fun j => ?_⟩⟩
  rw [(set_removed remove old).2]; split <;> simp [*]

private theorem inserted {sets sets' : Rooms} {step : scalar.pfc.park.Blocked} {position : Usize} (into : step.parked = some position)
    (run : step.insert alloc.collections.btree.set.BTreeSetUsizeGlobal.Insts.Days_executorScalarPfcReceptionParked sets = ok sets') :
    Edits sets sets' step.class position.val fun _ => True := by
  unfold scalar.pfc.park.Blocked.insert at run
  rw [into] at run
  obtain ⟨i, cast, run⟩ := bound run
  obtain ⟨⟨w, back⟩, index, run⟩ := bound run
  obtain ⟨w1, put', run⟩ := bound run
  cases same run
  obtain ⟨⟨fresh, w2⟩, insert, put'⟩ := bound (show alloc.collections.btree.set.BTreeSetUsizeGlobal.Insts.Days_executorScalarPfcReceptionParked.insert
    w position = ok w1 from put')
  cases same put'
  obtain ⟨_, at', put⟩ := opened cast index
  refine edited at' (put w1) fun old => ⟨(set_inserted insert old).1, fun j => ?_⟩
  rw [(set_inserted insert old).2]; split <;> simp [*]

/-- A pair enters the set of its class. -/
theorem stored {sets sets' : Rooms} {cls : U8} {position : Usize} (run : (do
      let i ← lift (core.convert.num.FromUsizeU8.from cls)
      let (w, back) ← Array.index_mut_usize sets i
      let (_, w1) ← alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdUsize w position
      ok (back w1)) = ok sets') : Edits sets sets' cls position.val fun _ => True := by
  obtain ⟨i, cast, run⟩ := bound run
  obtain ⟨⟨w, back⟩, index, run⟩ := bound run
  obtain ⟨⟨fresh, w1⟩, insert, run⟩ := bound run
  cases same run
  obtain ⟨_, at', put⟩ := opened cast index
  refine edited at' (put w1) fun old => ⟨(set_inserted insert old).1, fun j => ?_⟩
  rw [(set_inserted insert old).2]; split <;> simp [*]

/-! ## The gate of the link -/

/-- What a tick reads and writes of the link: the sets of the waiting pairs, and nothing of a link without pause frames. -/
theorem link_parts {HPCC : Bool} {l : image.HostPfcState} {parts back} (run : image.HostPfcState.link_tick_parts_mut HPCC l = ok (parts, back)) :
    (parts = none ∧ back none = l) ∨ ∃ credit, parts = some (l.paused_by_controller, l.pause_parked, credit) ∧
      ∀ cs ps cr, back (some (cs, ps, cr)) = { l with pause_parked := ps } := by
  unfold image.HostPfcState.link_tick_parts_mut at run
  repeat' split at run
  all_goals
    cases same run
    first
      | exact .inl ⟨rfl, rfl⟩
      | exact .inr ⟨_, rfl, fun _ _ _ => rfl⟩

/-- **A tick that the link stops puts the pair into the set of its class**, if the pair has data to send. No other tick
    changes a set. -/
theorem gate_edits {HPCC : Bool} {C : Type} {read : core.ops.function.FnOnce C Unit (core.result.Result U8 scalar.ExecutionError)}
    {ctx : C} {link link' : Option image.HostPfcState} {position : Usize} {g g' : image.FlowGeneratorState} {r : image.RoceGenerator}
    {o : Option scalar.pfc.park.Blocked}
    (run : scalar.host.link_gate HPCC read link position g r ctx = ok (.Ok o, link', g')) :
    ∀ l', link' = some l' → ∃ l, link = some l ∧ l' = { l with pause_parked := l'.pause_parked } ∧
      (l'.pause_parked = l.pause_parked ∧ o = none ∨ ∃ cls, read.call_once ctx () = ok (.Ok cls) ∧
        Edits l.pause_parked l'.pause_parked cls position.val fun was => was ∨ ∃ step, o = some step ∧ step.parked.isSome) := by
  intro l' some'
  cases link with
  | none => cases same run; cases some'
  | some l =>
  unfold scalar.host.link_gate at run
  obtain ⟨⟨parts, back⟩, open', run⟩ := bound run
  rcases link_parts open' with ⟨rfl, back'⟩ | ⟨credit, rfl, wrote⟩
  · cases same run
    cases some'
    rw [back']
    exact ⟨l, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨⟨res, g2, o1⟩, tick, run⟩ := bound run
  cases same run
  cases some'
  rw [wrote]
  refine ⟨l, rfl, rfl, .inr ?_⟩
  unfold scalar.pfc.host.tick at tick
  obtain ⟨cls, asks, tick⟩ := bound tick
  cases cls with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tick
  | Ok cls =>
  refine ⟨cls, asks, ?_⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at tick
  obtain ⟨gate, _, tick⟩ := bound tick
  obtain ⟨⟨o2, g3⟩, parks, tick⟩ := bound tick
  cases o2 with
  | none =>
    cases same tick
    exact (Edits.refl _ _ _).as fun _ => by simp
  | some step =>
    obtain ⟨sets, insert, tick⟩ := bound tick
    cases same tick
    have all : Sizes.Holds (scalar.pfc.park.tick gate cls position g r) fun v => ∀ s, v.1 = some s → s.class = cls ∧
        (s.parked = none ∨ s.parked = some position) := by
      unfold scalar.pfc.park.tick
      unwind
      all_goals intro s eq
      all_goals first
        | (simp at eq; done)
        | (cases eq; simp; done)
        | (cases eq
           refine ⟨rfl, ?_⟩
           rename_i run _ _
           split at run <;> (try split at run) <;> cases same run <;> simp)
    obtain ⟨is, which⟩ := all _ parks step rfl
    subst is
    rcases which with none' | some'
    · unfold scalar.pfc.park.Blocked.insert at insert
      rw [none'] at insert
      cases same insert
      exact (Edits.refl _ _ _).as fun _ => by simp [none']
    · exact (inserted some' insert).as fun _ => by simp [some']

/-! ## An answer to the link -/

/-- The answer of a pair to the link: a pair that waits stays in its set, and every other one leaves it. -/
theorem respond_edits {link link' : Option image.HostPfcState} {a : Raw} {cls : U8} {action : scalar.pfc.Response} {position : Usize}
    {j t : image.FlowGeneratorState} {r : image.RoceGenerator}
    (run : scalar.host.link_respond link a cls action position j r none = ok (none, link', t))
    (order : r.snd_una.val ≤ j.bytes_emitted.val) (maximum : variableOk r) :
    ∀ l', link' = some l' → ∃ l, link = some l ∧ l' = { l with pause_parked := l'.pause_parked } ∧
      Edits l.pause_parked l'.pause_parked cls position.val fun was => was ∧ ParkedWork (senderConfig r) (senderState t r) := by
  intro l' some'
  unfold scalar.host.link_respond at run
  cases link with
  | none => obtain ⟨⟨_, _, _⟩, _, run⟩ := bound run; cases same run; cases some'
  | some l =>
  obtain ⟨⟨o, g1, s⟩, one, run⟩ := bound run
  cases same run
  cases some'
  unfold scalar.pfc.host.respond at one
  simp only [core.option.Option.is_some, Option.isSome_some, core.bool.Bool.then_some, ite_true, bind_ok] at one
  obtain ⟨⟨⟨parked, row⟩, g2⟩, finish, one⟩ := bound one
  obtain ⟨sets, remove, one⟩ := bound one
  cases same one
  obtain ⟨t', _, _, finish', _⟩ := PfcControl.Host.response_refines action a cls (some position) j r none order maximum
  have eq := same (finish.symm.trans finish')
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨rfl, _⟩, rfl⟩ := eq
  unfold PfcControl.Host.releaseSlot at remove
  split at remove <;> rename_i work
  · cases same remove
    exact ⟨l, rfl, rfl, (Edits.refl _ _ _).as fun p => ⟨fun h => ⟨h, work⟩, And.left⟩⟩
  · obtain ⟨sets', rfl, edit⟩ := removed remove
    exact ⟨l, rfl, rfl, edit.as fun p => ⟨False.elim, fun h => work h.2⟩⟩

/-- The answer of a pair after its timeout. -/
theorem timeout_edits {link link' : Option image.HostPfcState} {a : Raw} {cls : U8} {position : Usize} {parked : Option Usize}
    {j t : image.FlowGeneratorState} {r : image.RoceGenerator} {row}
    (finish : scalar.pfc.Response.finish .Timeout a cls (if link.isSome then some position else none) j r none = ok ((parked, row), t))
    (run : HostArm.released link cls parked = ok link') (order : r.snd_una.val ≤ j.bytes_emitted.val) (maximum : variableOk r) :
    ∀ l', link' = some l' → ∃ l, link = some l ∧ l' = { l with pause_parked := l'.pause_parked } ∧
      Edits l.pause_parked l'.pause_parked cls position.val fun was => was ∧ ParkedWork (senderConfig r) (senderState t r) := by
  intro l' some'
  obtain ⟨t', _, _, finish', _⟩ := PfcControl.Host.response_refines .Timeout a cls (if link.isSome then some position else none) j r none order maximum
  have eq := same (finish.symm.trans finish')
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨rfl, _⟩, rfl⟩ := eq
  unfold PfcControl.Host.releaseSlot at run
  split at run <;> rename_i work
  · cases same run
    subst some'
    exact ⟨l', rfl, rfl, (Edits.refl _ _ _).as fun p => ⟨fun h => ⟨h, work⟩, And.left⟩⟩
  · cases link with
    | none => cases same run; cases some'
    | some l =>
      rw [show (if (some l).isSome = true then some position else none) = some position from rfl] at run
      unfold HostArm.released at run
      obtain ⟨l1, eq, keeps, edit⟩ := unparked run l' some'
      cases eq
      exact ⟨l, rfl, keeps, edit.as fun p => ⟨False.elim, fun h => work h.2⟩⟩

/-! ## When a pair waits -/

/-- A pair that answers feedback or a timeout waits afterwards only if it waited before. -/
theorem answered_stalled {a : Raw} {signal : Option (Bool × image.RoceAckHeader)} {g j t : image.FlowGeneratorState}
    {r s : image.RoceGenerator} {inside : Bool} (answer : RoceProof.Response a signal g j r s inside)
    (settled : senderState t s = responseView j s) :
    Stalled t s ↔ Stalled g r ∧ ParkedWork (senderConfig s) (senderState t s) := by
  have closed : LeanGuard.Days.Semantics.Pfc.eligible ((∅ : LeanGuard.Days.Semantics.Pfc.PauseMask).insert 0 [0]) 0 = false := by
    simp [LeanGuard.Days.Semantics.Pfc.eligible]
  have := answer.transport.membership (t := t) settled true ((∅ : LeanGuard.Days.Semantics.Pfc.PauseMask).insert 0 [0]) 0
  rw [PfcControl.HostRole.member_work, PfcControl.HostRole.member_work] at this
  simp only [closed, true_and] at this
  unfold Stalled
  tauto

/-- A tick that the link stops leaves the pair waiting exactly if it enters the set. -/
theorem paused_stalled {a : Raw} {cls : U8} {position : Usize} {g g' : image.FlowGeneratorState} {prior r : image.RoceGenerator}
    {step : scalar.pfc.park.Blocked} (out : PfcControl.Park.Output a cls position g g' prior r none step) (clear : r.window_parked = false) :
    Stalled g' r ↔ step.parked.isSome := by
  rw [out.position]
  have parked := out.parked
  unfold Stalled ParkedWork
  constructor
  · rintro ⟨⟨_, next, una⟩, _⟩; rw [ite_eq_left ⟨next, una⟩]; rfl
  · intro h
    split at h
    · rename_i work; exact ⟨⟨parked, work⟩, clear⟩
    · cases h

/-- **An open tick never leaves a pair waiting for the link.** A pair that then has data and no tick waits for its window. -/
theorem open_floor (c : LeanGuard.Days.Roce.SenderConfig) (s : LeanGuard.Days.Roce.SenderState) (rate now due stop : Nat)
    (work : ParkedWork c (RoceSpec.tick c s rate now due stop false).state) :
    (RoceSpec.tickFloor c now false (decide (s.nextPsn < c.totalBytes ∧ LeanGuard.Days.Roce.windowBound c rate s))
      (RoceSpec.tick c s rate now due stop false)).isSome := by
  by_cases shut : s.nextPsn < c.totalBytes ∧ LeanGuard.Days.Roce.windowBound c rate s
  · simp [RoceSpec.tickFloor, shut]
  have is : RoceSpec.tick c s rate now due stop false =
      LeanGuard.Days.Roce.onTick c rate rate now due (decide (now + c.pacingIntervalNs ≤ stop)) s := by
    simp [RoceSpec.tick, shut]
  rw [is] at work ⊢
  have floor : RoceSpec.tickFloor c now false (decide (s.nextPsn < c.totalBytes ∧ LeanGuard.Days.Roce.windowBound c rate s))
      (LeanGuard.Days.Roce.onTick c rate rate now due (decide (now + c.pacingIntervalNs ≤ stop)) s) =
      (LeanGuard.Days.Roce.onTick c rate rate now due (decide (now + c.pacingIntervalNs ≤ stop)) s).stopQuery := by
    unfold RoceSpec.tickFloor
    rw [ite_eq_right (by simp), ite_eq_right (by simpa using shut), ite_eq_left ⟨work.1, work.2.1⟩]
  rw [floor]
  have more := work.2.1
  unfold LeanGuard.Days.Roce.onTick at more ⊢
  dsimp only at more ⊢
  split_ifs at more ⊢ <;> dsimp only at more ⊢ <;> first | rfl | exact absurd more ‹_›

theorem paced_stalled {g g' : image.FlowGeneratorState} {prior after : image.RoceGenerator} {ctrl : dcqcn.DcqcnController}
    {next sourced next' sourced' count now stop : U64} {node : event.NodeId} {cls : U8} {paced : scalar.qp.Tick} {a : Raw}
    (config : ctrl.config = prior.controller.config)
    (step : RoceProof.Paced g (consumed prior ctrl) next sourced node count now cls (hostTick g prior ctrl a stop false) paced g' after next' sourced')
    (time : now = a.key.time_ns) : ¬Stalled g' after := by
  rintro ⟨work, clear⟩
  subst time
  rw [step.view, step.config, consumed_config prior ctrl config] at work
  have floor := open_floor _ _ _ _ _ _ work
  have none' : windowFloor g' after = none := by unfold windowFloor; rw [clear]; rfl
  have eq := step.floor
  rw [none', consumed_config prior ctrl config] at eq
  have view : (decide (RoceProof.held g (consumed prior ctrl))) = decide ((senderState g prior).nextPsn < (senderConfig prior).totalBytes ∧
      LeanGuard.Days.Roce.windowBound (senderConfig prior) ctrl.current_rate_bps.val (senderState g prior)) := by
    refine decide_eq_decide.mpr ?_
    unfold RoceProof.held
    rw [consumed_config prior ctrl config]
    exact Iff.rfl
  rw [view] at eq
  unfold hostTick at eq
  rw [← eq] at floor
  cases floor

/-- A pair that starts again no longer waits. -/
theorem restarted_stalled {stop : U64} {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {a : Raw} {o}
    (spec : RestartedOnSpec stop g r a o g' r') : ¬Stalled g' r' := by
  rintro ⟨work, _⟩
  obtain ⟨_, _, _, _, config, view, _⟩ := spec
  rw [view, config] at work
  exact PfcControl.HostRole.restarted _ _ _ _ _ _ work

end DispatchProof.OnSpec
