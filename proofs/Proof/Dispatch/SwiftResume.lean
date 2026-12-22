import Proof.Dispatch.Restart
import Proof.Dispatch.Edges
import Proof.Swift.Sender

/-! # The restart of parked Swift pairs, on the shipped code

A Swift pair whose class is paused, or whose next packet has too few credits, parks. A resume
frame and a credit return let the parked pairs send again. Both call `swift_resume`
(`executor/src/scalar/host.rs`), which takes the Swift pairs of the host in order. `Revives` is
that step: a parked pair that passes the test restarts, and the others stay as they are.
`swift_resumed` shows that a successful call is this step. No fact about earlier calls is
needed, because the step tests itself which pairs are parked. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The step -/

/-- The test that a parked pair must pass, as the call passes it to the loop. -/
abbrev Test := event.FlowId → image.SwiftGenerator → Result (core.result.Result Bool scalar.ExecutionError)

/-- The places of the Swift pairs among the senders of a host. -/
def swiftPlaces (l : List image.FlowGeneratorState) : List Nat :=
  (List.range l.length).filter fun i => (l[i]?).any fun g => match g.kind with
    | .Swift _ => true
    | _ => false

/-- **What the restarts do to the senders `l` of a host.** The pairs at these places take their
    turn in this order. `now` is the time of the event. The last list holds the ticks that they
    ask for: each has the token of its pair and a time. -/
inductive Revives (test : Test) (now stop : U64) : List Nat → List image.FlowGeneratorState →
    List image.FlowGeneratorState → List (event.PayloadId × U64) → Prop
  | done {l} : Revives test now stop [] l l []
  /-- A pair that is not parked, or that does not pass the test, stays as it is. -/
  | stays {i places l l' ticks g} (here : l[i]? = some g)
      (waits : ∀ q, g.kind = .Swift q → q.pause_parked = true → test g.flow q = ok (.Ok false))
      (rest : Revives test now stop places l l' ticks) : Revives test now stop (i :: places) l l' ticks
  /-- A parked pair that passes the test restarts. -/
  | restarts {i places l l' ticks g q q' tick departs status} (here : l[i]? = some g) (kind : g.kind = .Swift q)
      (parked : q.pause_parked = true) (passes : test g.flow q = ok (.Ok true))
      (step : swift.on_resume q g.next_emission.departure_time_ns g.next_emission.status stop now =
        ok (.Ok tick, q', departs, status))
      (rest : Revives test now stop places (l.set i { g with
        next_emission := { g.next_emission with status := status, departure_time_ns := departs }
        kind := .Swift q' }) l' ticks) :
      Revives test now stop (i :: places) l l' ((tick.map (q.pacing_timer_payload, ·)).toList ++ ticks)

/-- **The senders fix the step.** -/
theorem Revives.once {test : Test} {now stop : U64} {places : List Nat} {l one two : List image.FlowGeneratorState}
    {ticks ticks' : List (event.PayloadId × U64)} (first : Revives test now stop places l one ticks)
    (second : Revives test now stop places l two ticks') : one = two ∧ ticks = ticks' := by
  induction first generalizing two ticks' with
  | done => cases second; exact ⟨rfl, rfl⟩
  | stays here waits rest ih =>
    cases second with
    | stays _ _ rest' => exact ih rest'
    | restarts here' kind parked passes =>
      obtain rfl := Option.some.inj (here.symm.trans here')
      cases same ((waits _ kind parked).symm.trans passes)
  | restarts here kind parked passes step rest ih =>
    cases second with
    | stays here' waits =>
      obtain rfl := Option.some.inj (here.symm.trans here')
      cases same ((waits _ kind parked).symm.trans passes)
    | restarts here' kind' _ _ step' rest' =>
      obtain rfl := Option.some.inj (here.symm.trans here')
      obtain rfl := image.FlowGeneratorKind.Swift.inj (kind.symm.trans kind')
      have eq := same (step.symm.trans step')
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
      obtain ⟨rfl, rfl⟩ := ih rest'
      exact ⟨rfl, rfl⟩

/-! ## What a restart keeps -/

/-- A restarted pair is not parked. It keeps its transfer and its sequence numbers, and it is
    done exactly when all its data is acknowledged. -/
theorem revived {q : image.SwiftGenerator} {tick stop now : U64} {st : image.GeneratorStatus} :
    Holds (swift.on_resume q tick st stop now) fun v => ∀ t, v.1 = .Ok t →
      Edges.swift v.2.1 = Edges.swift q ∧ v.2.1.pause_parked = false ∧
        (v.2.2.2 = .Finished → q.total_bytes.val ≤ q.snd_una.val) ∧
        (q.total_bytes.val ≤ q.snd_una.val → v.2.2.2 = .Finished) := by
  unfold swift.on_resume swift.maybe_schedule_pace swift.settle_status
  unwind
  all_goals intro t eq
  all_goals first
    | (cases eq; done)
    | (refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro one <;> first
        | rfl
        | (cases one; done)
        | simp_all [UScalar.le_equiv, GE.ge])

/-- The Swift row and the dispatcher extract the same function. -/
theorem on_resume_shared : RustSwift.swift.on_resume = swift.on_resume := by
  -- Three constants of the module are irreducible.
  with_unfolding_all rfl

/-- **A restart is the resume step of the Swift specification**, for a pair in its usual state
    (`SenderInv`), and the pair stays in it. -/
theorem revived_spec {q q' : image.SwiftGenerator} {tick : Option U64} {stop now departs departs' : U64}
    {st status : image.GeneratorStatus} (be pe : U64) (usual : SwiftProof.SenderInv q)
    (step : swift.on_resume q departs st stop now = ok (.Ok tick, q', departs', status)) :
    SwiftSpec.onResume (SwiftProof.senderConfigOf q) (SwiftProof.senderStateOf q be pe departs st) stop.val now.val =
        .ok (SwiftProof.senderStateOf q' be pe departs' status, tick.map (·.val)) ∧
      SwiftProof.senderConfigOf q' = SwiftProof.senderConfigOf q ∧ SwiftProof.SenderInv q' := by
  obtain ⟨r, p, d, t, ran, refines⟩ := SwiftProof.on_resume_refines q be pe departs st stop now usual
  rw [on_resume_shared] at ran
  have eq := same (step.symm.trans ran)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  split at refines
  · rename_i timer s' stimer ok' spec
    cases ok'
    obtain ⟨config, state, ticks, inv⟩ := refines
    exact ⟨by rw [spec, state, ticks], config, inv⟩
  · rename_i no _; cases no
  · exact refines.elim

/-- The packet of the timers of a Swift pair. -/
def swiftToken (g : image.FlowGeneratorState) : Option event.PayloadId :=
  match (fixedOf g).2 with
  | .swift token _ _ => some token
  | _ => none

/-- One restart keeps what the run says of the sender. -/
theorem revived_one {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {q q' : image.SwiftGenerator} {tick : Option U64} {stop now departs : U64} {status : image.GeneratorStatus}
    (counted : Counted sel g) (kind : g.kind = .Swift q)
    (step : swift.on_resume q g.next_emission.departure_time_ns g.next_emission.status stop now =
      ok (.Ok tick, q', departs, status)) :
    Restarted sel g { g with
      next_emission := { g.next_emission with status := status, departure_time_ns := departs }, kind := .Swift q' } := by
  obtain ⟨same', _, done, all⟩ := revived _ step _ rfl
  obtain ⟨counts, whole⟩ := Edges.swift_whole counted kind
  refine ⟨?_, fun idle => all (counts.all idle), ?_, fun ⟨t, tcp⟩ => by rw [kind] at tcp; cases tcp⟩
  · have := congrArg Edges.Marks.fixed same'
    simp only [Edges.swift] at this
    simp only [fixedOf, kind, this]
  · have total := congrArg Edges.Marks.total same'
    have una := congrArg Edges.Marks.una same'
    simp only [Edges.swift] at total una
    refine Edges.swift_counted (q := q') ⟨?_, fun idle => ?_⟩ (same'.symm ▸ whole) rfl
    · rw [total]; exact counts.within
    · rw [total, una]; exact done idle

/-- **The restarts keep what the run says of the senders**, and each tick has the token of a pair. -/
theorem Revives.keeps {test : Test} {now stop : U64} {sel : Option roce_selective.HostSelectiveRoceState}
    {places : List Nat} {l l' : List image.FlowGeneratorState} {ticks : List (event.PayloadId × U64)}
    (step : Revives test now stop places l l' ticks) (counted : ∀ g ∈ l, Counted sel g) :
    Restarts sel l l' [] ∧ ∀ t ∈ ticks, ∃ g ∈ l, swiftToken g = some t.1 := by
  induction step with
  | done => exact ⟨.none counted, by simp⟩
  | stays _ _ _ ih => exact ih counted
  | @restarts i places l l' ticks g q q' tick departs status here kind parked passes step rest ih =>
    have one := Restarts.one (o := none) here counted (revived_one (counted g (List.mem_of_getElem? here)) kind step) (by simp)
    obtain ⟨R, tokens⟩ := ih one.counted
    refine ⟨one.trans R, fun t mem => ?_⟩
    rcases List.mem_append.mp mem with new | old
    · obtain ⟨time, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp new)
      exact ⟨g, List.mem_of_getElem? here, by simp [swiftToken, fixedOf, kind]⟩
    · obtain ⟨g', inside, token⟩ := tokens t old
      have : fixedOf g' ∈ l.map fixedOf := one.fixed ▸ List.mem_map_of_mem inside
      obtain ⟨g0, there, eq⟩ := List.mem_map.mp this
      exact ⟨g0, there, by unfold swiftToken at token ⊢; rw [eq]; exact token⟩

/-- **After the call no parked pair of the host passes the test**, if each Swift pair has its
    turn. The test may read what a restart does not change. -/
theorem Revives.none_left {test : Test} {now stop : U64} {places : List Nat} {l l' : List image.FlowGeneratorState}
    {ticks : List (event.PayloadId × U64)} (step : Revives test now stop places l l' ticks) :
    ∀ i ∈ places, ∀ (g : image.FlowGeneratorState) q, l'[i]? = some g → g.kind = .Swift q → q.pause_parked = true → test g.flow q = ok (.Ok false) := by
  have later : ∀ {places : List Nat} {l l' : List image.FlowGeneratorState} {ticks : List (event.PayloadId × U64)},
      Revives test now stop places l l' ticks → ∀ (i : Nat) (g g' : image.FlowGeneratorState), l[i]? = some g → l'[i]? = some g' →
      (∀ q, g.kind = .Swift q → q.pause_parked = true → test g.flow q = ok (.Ok false)) →
      ∀ q, g'.kind = .Swift q → q.pause_parked = true → test g'.flow q = ok (.Ok false) := by
    intro places l l' ticks step
    induction step with
    | done => intro i g g' at' there; obtain rfl := Option.some.inj (at'.symm.trans there); exact id
    | stays _ _ _ ih => exact ih
    | @restarts j places l l' ticks g0 q q' tick departs status here kind parked passes step rest ih =>
      intro i g g' at' there waits
      by_cases eq : j = i
      · subst eq
        refine ih j _ g' (by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]) there ?_
        intro p is parks
        cases is
        rw [(revived _ step _ rfl).2.1] at parks
        cases parks
      · exact ih i g g' (by rw [List.getElem?_set_ne eq]; exact at') there waits
  induction step with
  | done => simp
  | @stays i places l l' ticks g here waits rest ih =>
    intro j mem g' q there
    rcases List.mem_cons.mp mem with rfl | mem
    · exact later rest j g g' here there waits q
    · exact ih j mem g' q there
  | @restarts i places l l' ticks g q q' tick departs status here kind parked passes step rest ih =>
    intro j mem g' p there
    rcases List.mem_cons.mp mem with rfl | mem
    · refine later rest j _ g' (by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]) there ?_ p
      intro p is parks
      cases is
      rw [(revived _ step _ rfl).2.1] at parks
      cases parks
    · exact ih j mem g' p there

/-! ## The loop -/

private theorem indexed {T : Type} {s : Slice T} {i : Usize} {v : T} (read : Slice.index_usize s i = ok v) :
    s.val[i.val]? = some v := by
  unfold Slice.index_usize at read
  split at read <;> simp_all

section
variable {T : Type} {inst : core.ops.function.Fn T (event.FlowId × image.SwiftGenerator) (core.result.Result Bool scalar.ExecutionError)}
  {ctx : T} {node : event.NodeId} {a : Raw} {stop : U64} {full : Bool}

/-- The test as the shipped closure computes it. -/
abbrev testOf (inst : core.ops.function.Fn T (event.FlowId × image.SwiftGenerator) (core.result.Result Bool scalar.ExecutionError))
    (ctx : T) : Test := fun flow q => inst.call ctx (flow, q)

/-- One restart on the shipped code. -/
private theorem resumed_one {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} {tick : Option U64}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    (run : scalar.swift.resume node a stop full g q records = ok (.Ok tick, g', q', records')) :
    ∃ departs status, swift.on_resume q g.next_emission.departure_time_ns g.next_emission.status stop a.key.time_ns =
        ok (.Ok tick, q', departs, status) ∧
      g' = { g with
        next_emission := { g.next_emission with status := status, departure_time_ns := departs }, kind := .Swift q' } := by
  unfold scalar.swift.resume at run
  obtain ⟨⟨r, q1, departs, status⟩, step, run⟩ := bound run
  simp only [uncurry] at run
  cases r with
  | Err e =>
    obtain ⟨r1, again, run⟩ := bound run
    simp only [core.result.Result.map_err] at again
    obtain ⟨e', _, again⟩ := bound again
    cases same again
    simp at run
  | Ok t =>
    simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
    refine ⟨departs, status, ?_, ?_⟩ <;> split at run
    · obtain ⟨_, _, run⟩ := bound run
      cases same run; exact step
    · cases same run; exact step
    · obtain ⟨_, _, run⟩ := bound run
      cases same run; rfl
    · cases same run; rfl

private theorem loop_revives (positions : Slice Usize) : ∀ (left : List Usize) (back : Slice image.FlowGeneratorState → Slice image.FlowGeneratorState)
    (s : Slice image.FlowGeneratorState) (records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord)
    (timers timers' : alloc.vec.Vec (event.PayloadId × U64)) (i : Usize) (last : Slice image.FlowGeneratorState),
    positions.val.drop i.val = left →
    scalar.swift.resume_all_loop inst back node a stop full s positions ctx records timers i = ok (.Ok (), records', timers', last) →
    ∃ s' new, last = back s' ∧ timers'.val = timers.val ++ new ∧
      Revives (testOf inst ctx) a.key.time_ns stop (left.map UScalar.val) s.val s'.val new := by
  intro left
  induction left with
  | nil =>
    intro back s records records' timers timers' i last rest run
    rw [scalar.swift.resume_all_loop] at run
    have done : ¬i < Slice.len positions := by
      have := List.drop_eq_nil_iff.mp rest
      simp only [UScalar.lt_equiv, Slice.len_val]; simp only [Slice.length]; omega
    rw [ite_eq_right done] at run
    cases same run
    exact ⟨s, [], rfl, by simp, .done⟩
  | cons p left ih =>
    intro back s records records' timers timers' i last rest run
    rw [scalar.swift.resume_all_loop] at run
    have at' : positions.val[i.val]? = some p := by
      have := congrArg (·[0]?) rest
      simpa using this
    have more : i < Slice.len positions := by
      have := (List.getElem?_eq_some_iff.mp at').1
      simp only [UScalar.lt_equiv, Slice.len_val]; simpa only [Slice.length] using this
    rw [ite_eq_left more] at run
    obtain ⟨p', read, run⟩ := bound run
    obtain rfl := Option.some.inj ((indexed read).symm.trans at')
    obtain ⟨g, get, run⟩ := bound run
    have here : s.val[p'.val]? = some g := indexed (by
      unfold stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index at get; exact get)
    obtain ⟨i2, inc, run⟩ := bound run
    have inc : i2.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [inc] at this
      simpa using this.2.1
    have rest' : positions.val.drop i2.val = left := by
      rw [inc, ← List.drop_drop, rest]; rfl
    have pass : (∀ q, g.kind = .Swift q → q.pause_parked = true → testOf inst ctx g.flow q = ok (.Ok false)) →
        scalar.swift.resume_all_loop inst back node a stop full s positions ctx records timers i2 =
          ok (.Ok (), records', timers', last) →
        ∃ s' new, last = back s' ∧ timers'.val = timers.val ++ new ∧
          Revives (testOf inst ctx) a.key.time_ns stop ((p' :: left).map UScalar.val) s.val s'.val new := fun waits run => by
      obtain ⟨s', new, eq, list, all⟩ := ih _ _ _ _ _ _ _ _ rest' run
      exact ⟨s', new, eq, list, .stays here waits all⟩
    cases kind : g.kind with
    | Swift q =>
      simp only [kind] at run
      split at run
      · rename_i parked
        obtain ⟨r, tested, run⟩ := bound run
        cases r with
        | Err e => simp at run
        | Ok b =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at run
          refine pass (fun q' is _ => ?_) run
          cases kind.symm.trans is
          exact tested
        | true =>
        simp only [ite_true] at run
        obtain ⟨⟨r1, g1, q1, records1⟩, restart, run⟩ := bound run
        cases r1 with
        | Err e => simp at run
        | Ok tick =>
        simp only [uncurry, bind_ok] at run
        obtain ⟨departs, status, step, rfl⟩ := resumed_one restart
        obtain ⟨⟨table, put⟩, set', run⟩ := bound run
        obtain rfl : put = fun t => t := by
          unfold stage_index.ProbedTable.set at set'
          obtain ⟨⟨_, _⟩, _, set'⟩ := bound set'
          obtain ⟨_, _, set'⟩ := bound set'
          cases same set'; rfl
        have items : table.items.val = s.val.set p'.val { g with
            next_emission := { g.next_emission with status := status, departure_time_ns := departs }, kind := .Swift q1 } := by
          unfold stage_index.ProbedTable.set Slice.index_mut_usize Slice.index_usize at set'
          obtain ⟨⟨t, put⟩, borrow, set'⟩ := bound set'
          obtain ⟨t', read', borrow⟩ := bound borrow
          cases same borrow
          obtain ⟨s1, write, set'⟩ := bound set'
          cases same set'
          unfold Slice.update at write
          split at write
          · simp at write
          · cases same write; simp [Slice.set, Slice.setAtNat]
        cases tick with
        | none =>
          obtain ⟨s', new, eq, list, all⟩ := ih _ _ _ _ _ _ _ _ rest' run
          rw [items] at all
          exact ⟨s', new, eq, list, .restarts here kind parked tested step all⟩
        | some t =>
          obtain ⟨timers1, push, run⟩ := bound run
          obtain ⟨s', new, eq, list, all⟩ := ih _ _ _ _ _ _ _ _ rest' run
          rw [items] at all
          exact ⟨s', _, eq, by rw [list, DispatchProof.Route.pushed push]; simp, .restarts here kind parked tested step all⟩
      · rename_i free
        exact pass (fun q' is parks => by cases kind.symm.trans is; exact absurd parks free) run
    | _ =>
      simp only [kind] at run
      exact pass (fun q' is _ => by rw [kind] at is; cases is) run

/-- **`swift::resume_all` on the shipped code**, from its success alone. -/
theorem all_revived {gens after : stage_index.ProbedTable image.FlowGeneratorState} {positions : Slice Usize}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} {timers : alloc.vec.Vec (event.PayloadId × U64)}
    (run : scalar.swift.resume_all inst node a stop full gens positions ctx records (alloc.vec.Vec.new _) =
      ok (.Ok (), after, records', timers)) :
    Revives (testOf inst ctx) a.key.time_ns stop (positions.val.map UScalar.val) gens.items.val after.items.val timers.val := by
  unfold scalar.swift.resume_all at run
  obtain ⟨⟨r, records1, timers1, last⟩, loop, run⟩ := bound run
  cases same run
  obtain ⟨s', new, rfl, list, all⟩ := loop_revives positions positions.val _ _ _ _ _ _ _ _ (by simp) loop
  have : timers.val = new := by simpa using list
  exact this ▸ all

end

/-! ## The host -/

/-- **The host store lists the Swift pairs of each host**, in order. The store makes the lists at
    the start, from the kinds of the senders. No call changes a kind. -/
def Placed (x : Rust) : Prop :=
  ∀ {slot : Usize} {s : image.HostState} {l : Slice Usize}, (states x.hosts)[slot.val]? = some s →
    scalar.HostStore.swift_positions x.hosts slot = ok l → l.val.map UScalar.val = swiftPlaces s.generators.val

/-- **What a successful `swift_resume` did.** `s` becomes `s'` at one host. -/
structure Revived (test : Test) (x y : Rust) (slot : Nat) (a : Raw) (s s' : image.HostState)
    (ticks : List (event.PayloadId × U64)) (rows : List Recorded) (blank out : Children) : Prop where
  host : (states x.hosts)[slot]? = some s
  step : Revives test a.key.time_ns x.image.stop_time_ns (swiftPlaces s.generators.val) s.generators.val s'.generators.val ticks
  row : s' = { s with generators := s'.generators, next_origin_seq := s'.next_origin_seq }
  rest : ∃ hs trace, y = { x with hosts := hs, mechanism_transitions := trace } ∧ layout hs = layout x.hosts ∧
    states hs = (states x.hosts).set slot s'
  batch : Batch a s.next_origin_seq blank rows s'.next_origin_seq out
  wires : rows.map Recorded.wire = emits a s.next_origin_seq.val (restartOps a.target a.key.time_ns none ticks)
  rings : ∀ row ∈ rows, Resumes a ticks row

/-- **`swift_resume` on the shipped code**, from its success alone. -/
theorem swift_resumed {T : Type}
    {inst : core.ops.function.Fn T (event.FlowId × image.SwiftGenerator) (core.result.Result Bool scalar.ExecutionError)}
    {ctx : T} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank out : Children} (whole : x.local_node = none)
    {s : image.HostState} (host : (states x.hosts)[node.state_slot.val]? = some s) (placed : Placed x)
    (run : scalar.host.TransitionState.swift_resume inst x node a ctx blank = ok (.Ok (), y, out)) :
    ∃ s' ticks rows, Revived (testOf inst ctx) x y node.state_slot.val a s s' ticks rows blank out := by
  unfold scalar.host.TransitionState.swift_resume at run
  obtain ⟨r, find, run⟩ := bound run
  unfold scalar.TransitionState.swift_generator_positions at find
  obtain ⟨r0, slot, find⟩ := bound find
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at find
  obtain ⟨list, read, find⟩ := bound find
  obtain ⟨positions, copy, find⟩ := bound find
  cases same find
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  have all := placed (by rw [at']; exact host) read
  have copied : positions.val = list.val := by
    have spec := alloc.slice.Slice.to_vec_spec core.clone.CloneUsize list (fun x _ => rfl)
    rw [copy] at spec
    exact congrArg (·.val) (Std.WP.spec_ok _ |>.mp spec).symm
  rw [← copied] at all
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨b, empty, run⟩ := bound run
  split at run
  · rename_i none'
    cases same run
    have none' : positions.val = [] := by
      have := same empty
      simpa [alloc.vec.Vec.is_empty, none'] using this
    rw [none'] at all
    refine ⟨s, [], [], host, ?_, rfl, ⟨x.hosts, x.mechanism_transitions, rfl, rfl, ?_⟩, .nil .., rfl, by simp⟩
    · rw [← all]; exact .done
    · obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp host
      exact (eq ▸ List.set_getElem_self inside).symm
  · obtain ⟨full, _, run⟩ := bound run
    obtain ⟨⟨r1, back⟩, lend, run⟩ := bound run
    simp only [uncurry] at run
    cases r1 with
    | Err e => cases same run
    | Ok p =>
    obtain ⟨v, index⟩ := p
    obtain ⟨s0, host0, vgens, vpfc, vsel, vlink, vbusy, vwake, vqueue, vpackets, vseq, put⟩ := senders_lent whole lend
    obtain rfl := Option.some.inj (host.symm.trans host0)
    obtain ⟨⟨r2, after, records, timers⟩, loop, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok _ =>
    simp only [uncurry, bind_ok] at run
    have step := all_revived loop
    rw [vgens, show (alloc.vec.Vec.deref positions).val = positions.val by simp [alloc.vec.Vec.deref], all,
      show (lentSenders s.generators).items.val = s.generators.val from rfl] at step
    obtain ⟨⟨trace, _⟩, _, run⟩ := bound run
    obtain ⟨hs1, eq1, slots1, own1⟩ := put after v.tx_ready_pending v.next_origin_seq v.pfc
    rw [eq1] at run
    obtain ⟨⟨r3, back2⟩, lend2, run⟩ := bound run
    simp only [uncurry] at run
    cases r3 with
    | Err e => cases same run
    | Ok p2 =>
    obtain ⟨w, index2⟩ := p2
    obtain ⟨s1, host1, wgens, wpfc, wsel, wlink, wbusy, wwake, wqueue, wpackets, wseq, put2⟩ :=
      senders_lent (x := { x with hosts := hs1, mechanism_transitions := trace }) whole lend2
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp host
    have host1 : (states hs1)[node.state_slot.val]? = some s1 := host1
    rw [own1, List.getElem?_set_self inside] at host1
    obtain rfl := Option.some.inj host1
    obtain ⟨⟨r4, last, out1⟩, issue, run⟩ := bound run
    obtain ⟨hs2, eq2, slots2, own2⟩ := put2 w.generators w.tx_ready_pending last w.pfc
    cases same run
    dsimp only at eq2 own2
    obtain ⟨rows, batch, wires, rings⟩ := resumed issue
    have eq : (alloc.vec.Vec.deref timers).val = timers.val := by simp [alloc.vec.Vec.deref]
    rw [eq] at wires rings
    have seq : w.next_origin_seq = s.next_origin_seq := by rw [wseq]; exact vseq
    rw [seq] at batch wires
    refine ⟨{ s with generators := keptSenders after, next_origin_seq := last }, timers.val, rows, host, step, rfl,
      ⟨hs2, trace, eq2, slots2.trans slots1, ?_⟩, batch, wires, rings⟩
    rw [own2]
    rw [own1, List.set_set, wgens, wwake, wpfc]
    congr 2

end DispatchProof.HostArm
