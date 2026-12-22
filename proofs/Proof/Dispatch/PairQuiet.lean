import Proof.Dispatch.PairMade
import Proof.Dispatch.HostTimeout

/-! # The tick of a queue pair does not read the run's records

The step of a pair (`pair.tick`) also takes whether the run keeps trace rows, the rows so
far, and the link state of the host with the HPCC records of the queued packets. None of
these changes what the step does, so the plan of the arm leaves them out: `tick_quiet`
gives the same step on a link state without records. -/

namespace DispatchProof.PairTick

open Aeneas Aeneas.Std Result RustTime
open Completion HostArm Sizes

/-- **What a tick reads of the link** does not depend on the records, and writing it back
    keeps them. -/
theorem parts_quiet {H : Bool} {l : image.HostPfcState} {o back}
    (run : image.HostPfcState.link_tick_parts_mut H l = ok (o, back)) :
    ∃ l' back', unrecorded (some l) = some l' ∧ image.HostPfcState.link_tick_parts_mut H l' = ok (o, back') ∧
      ∀ t, unrecorded (some (back t)) = some (back' t) ∧ recordsOf (some (back t)) = recordsOf (some l) := by
  rcases l with ⟨paused, parked, _ | (credit | q | ⟨credit, q⟩)⟩ <;> cases H <;>
    unfold image.HostPfcState.link_tick_parts_mut at run <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] at run
  all_goals first
    | (cases same run
       exact ⟨_, _, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩)
    | (split at run <;> rename_i on <;> cases same run
       · exact ⟨_, _, rfl, by unfold image.HostPfcState.link_tick_parts_mut; simp only [on, ite_true], fun _ => ⟨rfl, rfl⟩⟩
       · exact ⟨_, _, rfl, by unfold image.HostPfcState.link_tick_parts_mut; simp only [on, ite_false, ite_true, Bool.false_eq_true], fun _ => ⟨rfl, rfl⟩⟩)

/-- The link's gate, for Go-back-N. -/
theorem gate_quiet {T : Type} {H : Bool} {I : core.ops.function.FnOnce T Unit (core.result.Result U8 scalar.ExecutionError)}
    {link link' : Option image.HostPfcState} {position : Usize} {g g' : image.FlowGeneratorState}
    {r : image.RoceGenerator} {c : T} {res}
    (run : scalar.host.link_gate H I link position g r c = ok (res, link', g')) :
    scalar.host.link_gate H I (unrecorded link) position g r c = ok (res, unrecorded link', g') ∧
      recordsOf link' = recordsOf link := by
  cases link with
  | none =>
    unfold scalar.host.link_gate at run ⊢
    cases same run; exact ⟨rfl, rfl⟩
  | some l =>
    unfold scalar.host.link_gate at run
    obtain ⟨⟨o, back⟩, parts, run⟩ := bound run
    obtain ⟨l', back', eq, parts', stays⟩ := parts_quiet parts
    rw [eq]
    unfold scalar.host.link_gate
    dsimp only at run ⊢
    rw [parts', bind_ok]
    cases o with
    | none => cases same run; exact ⟨by rw [(stays none).1]; rfl, (stays none).2⟩
    | some t =>
      obtain ⟨controllers, parked, credit⟩ := t
      dsimp only [uncurry] at run ⊢
      obtain ⟨⟨r1, g1, o1⟩, tick, run⟩ := bound run
      rw [tick, bind_ok]
      cases same run
      exact ⟨by rw [(stays _).1]; rfl, (stays _).2⟩

theorem phase_quiet {a : event.Event} {flow : event.FlowId} {full frozen : Bool}
    {c ctrl : dcqcn.DcqcnController} {row : Option dcqcn.DcqcnTransitionRecord}
    (run : scalar.pfc.host.phase_one a flow full frozen c = ok (row, ctrl)) :
    scalar.pfc.host.phase_one a flow false frozen c = ok (none, ctrl) := by
  unfold scalar.pfc.host.phase_one at run ⊢
  obtain ⟨b, lifted, run⟩ := bound run
  obtain ⟨⟨o, c1⟩, step, run⟩ := bound run
  rw [lifted, bind_ok, step, bind_ok]
  cases o with
  | none => cases same run; rfl
  | some p =>
    simp only [Bool.false_eq_true, ite_false] at run ⊢
    split at run
    · obtain ⟨b1, _, run⟩ := bound run
      split at run
      · obtain ⟨_, _, run⟩ := bound run
        cases same run; rfl
      · cases same run; rfl
    · cases same run; rfl

/-- **Go-back-N.** -/
theorem go_back_n_quiet {HPCC : Bool} {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState} {rows rows' : scalar.host.RoceRows}
    {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.go_back_n HPCC c g next v link rows = ok (.Ok step, g', seq, sourced, pfc, rows')) :
    scalar.host.pair.go_back_n HPCC { c with full := false } g next v (unrecorded link) ⟨none, none⟩ =
        ok (.Ok step, g', seq, sourced, unrecorded pfc, ⟨none, none⟩) ∧ recordsOf pfc = recordsOf link := by
  obtain ⟨roce, controller, due, g1, kind, armed, active, how⟩ := go_back_n_ticked run
  have active' : scalar.pfc.host.activate c.parent c.flow false roce = ok (none, due) := by
    unfold scalar.pfc.host.activate at active ⊢
    obtain ⟨⟨o, dc⟩, phase, active⟩ := bound active
    rw [phase_quiet phase, bind_ok]
    cases same active; rfl
  have look : scalar.pfc.host.snapshot false g roce = ok none := rfl
  unfold scalar.host.pair.go_back_n
  dsimp only
  rw [armed, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, kind]
  rw [look, bind_ok, active', bind_ok]
  dsimp only [uncurry]
  rcases how with ⟨blocked, gate, rfl, rfl, rfl, rfl⟩ | ⟨gate, paced, roce', pace, tick, timer, made⟩
  · obtain ⟨gate', stay⟩ := gate_quiet gate
    refine ⟨?_, stay⟩
    rw [show gateClass HPCC = scalar.host.pair.go_back_n.closure.Insts.CoreOpsFunctionFnOnceTupleResultU8ExecutionError HPCC from rfl] at gate'
    rw [gate', bind_ok]
    simp
  · obtain ⟨gate', stay⟩ := gate_quiet gate
    refine ⟨?_, stay⟩
    rw [gate', bind_ok]
    dsimp only [uncurry]
    erw [pace, bind_ok]
    dsimp only [uncurry]
    cases emission : paced.emission with
    | none =>
      rw [emission] at made
      simp only [core.option.Option.map, bind_ok]
      cases step; simp_all
    | some e =>
      rw [emission] at made
      obtain ⟨d, call, eq⟩ := made
      simp only [core.option.Option.map]
      have call' : scalar.host.pair.go_back_n.closure_3.Insts.CoreOpsFunctionFnOnceTupleRoceEmissionPacketDescriptor.call_once
        (HPCC := HPCC) (c.flow, c.parent.key.time_ns) e = ok d := call
      simp only [call', bind_ok]
      cases step; simp_all

/-- The selective link gate. -/
theorem selective_gate_quiet {a : event.Event} {flow : event.FlowId} {position : Usize} {g g' : image.FlowGeneratorState}
    {r : image.RoceGenerator} {sel : roce_selective.RoceSelectiveSenderState} {link link' : Option image.HostPfcState}
    {net : image.SimulationImage} {before : Option roce_selective.RoceSelectiveSenderView} {o}
    (run : scalar.selective.gate_tick a flow position g r sel link net before = ok (.Ok o, g', link')) :
    scalar.selective.gate_tick a flow position g r sel (unrecorded link) net none =
        ok (.Ok (o.map ({ · with record := none })), g', unrecorded link') ∧ recordsOf link' = recordsOf link := by
  cases link with
  | none =>
    unfold scalar.selective.gate_tick at run ⊢
    cases same run; exact ⟨rfl, rfl⟩
  | some l =>
    unfold scalar.selective.gate_tick at run
    obtain ⟨⟨o1, back⟩, parts, run⟩ := bound run
    obtain ⟨l', back', eq, parts', stays⟩ := parts_quiet parts
    rw [eq]
    unfold scalar.selective.gate_tick
    dsimp only at run ⊢
    rw [parts', bind_ok]
    cases o1 with
    | none => cases same run; exact ⟨by rw [(stays none).1]; rfl, (stays none).2⟩
    | some t =>
      obtain ⟨controllers, parked, credit⟩ := t
      dsimp only [uncurry] at run ⊢
      obtain ⟨p, priority, run⟩ := bound run
      rw [priority, bind_ok]
      cases p with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok cls =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
      obtain ⟨⟨r1, blocked⟩, decide', run⟩ := bound run
      rw [decide', bind_ok]
      try dsimp only [uncurry] at run ⊢
      cases blocked with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run ⊢
        cases same run
        exact ⟨by rw [(stays _).1]; rfl, (stays _).2⟩
      | true =>
        simp only [ite_true] at run ⊢
        obtain ⟨b, work, run⟩ := bound run
        rw [work, bind_ok]
        obtain ⟨parked1, set, run⟩ := bound run
        rw [set, bind_ok]
        obtain ⟨status, stat, run⟩ := bound run
        rw [stat, bind_ok]
        obtain ⟨g1, settle, run⟩ := bound run
        rw [settle, bind_ok]
        cases before with
        | none =>
          cases same run
          exact ⟨by rw [(stays _).1]; rfl, (stays _).2⟩
        | some old =>
          dsimp only at run
          obtain ⟨v, _, run⟩ := bound run
          obtain ⟨row, _, run⟩ := bound run
          cases same run
          exact ⟨by rw [(stays _).1]; rfl, (stays _).2⟩

/-- One step of the call `run`, and the same step of the goal. -/
local macro "both" run:ident : tactic => `(tactic|
  (obtain ⟨_, step, $run⟩ := bound $run
   first | rw [step, bind_ok] | skip
   try dsimp only [uncurry] at $run:ident ⊢))

/-- A checked step that did not fail. -/
local macro "passed" run:ident : tactic => `(tactic|
  (obtain ⟨r, step, $run⟩ := bound $run
   first | rw [step, bind_ok] | skip
   try dsimp only [uncurry] at $run:ident ⊢
   cases r with
   | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $run:ident
   | Ok v => ?_
   simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at $run:ident
   try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]))

/-- The selective pacer. -/
theorem selective_pace_quiet {T : Type} {cls : core.ops.function.FnOnce T Unit (core.result.Result U8 scalar.ExecutionError)}
    {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {sel sel' : roce_selective.RoceSelectiveSenderState}
    {next seq v sourced count stop : U64} {node : event.NodeId} {a : event.Event} {flow : event.FlowId}
    {before : Option roce_selective.RoceSelectiveSenderView} {priority : T} {step : scalar.selective.SelectiveTick}
    (run : scalar.selective.pace cls g r sel next v node count a flow stop before priority =
      ok (.Ok step, g', r', sel', seq, sourced)) :
    scalar.selective.pace cls g r sel next v node count a flow stop none priority =
      ok (.Ok { step with record := none }, g', r', sel', seq, sourced) := by
  cases before with
  | none =>
    have plain : step.record = none := by
      have all : Holds (scalar.selective.pace cls g r sel next v node count a flow stop none priority) fun res =>
          ∀ step, res.1 = .Ok step → step.record = none := by
        unfold scalar.selective.pace
        unwind
        all_goals intro s eq
        all_goals first
          | (simp at eq; done)
          | (cases eq; rfl)
      exact all _ run _ rfl
    rw [run]
    cases step; cases plain; rfl
  | some old =>
  unfold scalar.selective.pace at run ⊢
  dsimp only at run ⊢
  both run
  split at run <;> rename_i done <;> simp only [done, ite_true, ite_false, Bool.false_eq_true]
  · both run; both run; passed run; both run; both run
    cases same run; rfl
  · split at run <;> rename_i out <;> simp only [out, ite_true, ite_false, Bool.false_eq_true]
    · both run; both run; passed run; both run; both run
      cases same run; rfl
    · both run
      split at run <;> rename_i closed <;> simp only [closed, ite_true, ite_false, Bool.false_eq_true]
      · passed run; both run; both run; both run
        cases same run; rfl
      · obtain ⟨⟨r1, g1, sender, s1, n1, v1⟩, send, run⟩ := bound run
        rw [send, bind_ok]
        dsimp only [uncurry] at run ⊢
        cases r1 with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok sent =>
        obtain ⟨emission, timer⟩ := sent
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
        both run
        split at run <;> rename_i work <;> simp only [work, ite_true, ite_false, Bool.false_eq_true]
        · both run; passed run; both run; both run
          passed run; both run; both run
          cases same run; rfl
        · both run; passed run; both run; both run
          cases same run; rfl

/-- The selective tick. -/
theorem selective_tick_quiet {a : event.Event} {flow : event.FlowId} {position : Usize} {g g' : image.FlowGeneratorState}
    {r r' : image.RoceGenerator} {sel sel' : roce_selective.RoceSelectiveSenderState} {next seq v sourced count : U64}
    {link link' : Option image.HostPfcState} {net : image.SimulationImage} {node : event.NodeId}
    {before : Option roce_selective.RoceSelectiveSenderView} {step : scalar.selective.SelectiveTick}
    (run : scalar.selective.tick g r sel next v link net node count a flow position before =
      ok (.Ok step, g', r', sel', seq, sourced, link')) :
    scalar.selective.tick g r sel next v (unrecorded link) net node count a flow position none =
        ok (.Ok { step with record := none }, g', r', sel', seq, sourced, unrecorded link') ∧
      recordsOf link' = recordsOf link := by
  unfold scalar.selective.tick at run ⊢
  obtain ⟨⟨r1, g1, link1⟩, gate, run⟩ := bound run
  dsimp only [uncurry] at run
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok o =>
  obtain ⟨gate', stay⟩ := selective_gate_quiet gate
  rw [gate', bind_ok]
  dsimp only [uncurry]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
  cases o with
  | some s => cases same run; exact ⟨rfl, stay⟩
  | none =>
    obtain ⟨⟨r2, g2, s2, sel2, n2, v2⟩, pace, run⟩ := bound run
    cases same run
    dsimp only [Option.map]
    rw [selective_pace_quiet pace, bind_ok]
    exact ⟨rfl, stay⟩

/-- **Selective repeat.** -/
theorem selective_repeat_quiet {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState} {hs hs' : Option roce_selective.HostSelectiveRoceState}
    {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.selective_repeat c g next v link hs rows = ok (.Ok step, g', seq, sourced, pfc, hs', rows')) :
    scalar.host.pair.selective_repeat { c with full := false } g next v (unrecorded link) hs ⟨none, none⟩ =
        ok (.Ok step, g', seq, sourced, unrecorded pfc, hs', ⟨none, none⟩) ∧ recordsOf pfc = recordsOf link := by
  unfold scalar.host.pair.selective_repeat at run ⊢
  dsimp only at run ⊢
  passed run
  cases kind : g.kind <;> rw [kind] at run <;> dsimp only at run ⊢
  case Roce roce =>
    obtain ⟨⟨o, back⟩, find, run⟩ := bound run
    rw [find, bind_ok]
    dsimp only [uncurry] at run ⊢
    cases o with
    | none => both run; cases same run
    | some sel =>
      dsimp only at run ⊢
      obtain ⟨before, _, run⟩ := bound run
      rw [show scalar.selective.snapshot false g roce sel = ok none from rfl, bind_ok]
      both run
      both run
      obtain ⟨⟨o1, dc⟩, phase, run⟩ := bound run
      rw [phase_quiet phase, bind_ok]
      dsimp only [uncurry] at run ⊢
      obtain ⟨⟨r1, g1, s1, sel2, n1, v1, link1⟩, tick, run⟩ := bound run
      dsimp only [uncurry] at run
      cases r1 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok t =>
      obtain ⟨tick', stay⟩ := selective_tick_quiet tick
      rw [tick', bind_ok]
      dsimp only [uncurry]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, data, run⟩ := bound run
      cases same run
      refine ⟨?_, stay⟩
      rw [show scalar.host.keep (none : Option dcqcn.DcqcnTransitionRecord) none = ok none from rfl, bind_ok,
        show scalar.host.keep (none : Option mechanism_trace.MechanismTransitionRecord) none = ok none from rfl, bind_ok]
      erw [data, bind_ok]
  all_goals (both run; cases same run)

end DispatchProof.PairTick
