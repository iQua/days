import Proof.Dispatch.Edges
import Proof.Dispatch.PairKeeps
import Proof.Dispatch.PairQuiet

/-! # The pacing tick of an HPCC pair

`hpcc_ticked` takes the shipped step `pair.hpcc` apart: the link gate, the pace step and the
packet. The rest is what the arm needs of it: the step does not read the run's records
(`hpcc_quiet`), it keeps the pair's constants and counters (`hpcc_keeps`), and its packet has
the size of its place (`hpcc_tick_new`). -/

namespace DispatchProof.PairTick

open Aeneas Aeneas.Std Result RustTime Sizes
open HostArm (Counted Idle Counts fixedOf unrecorded recordsOf)

/-! ## The status and the counters -/

private theorem live_status {q : hpcc.HpccGenerator} : Holds (scalar.hpcc.armed_status q) (· ≠ .Finished) := by
  unfold scalar.hpcc.armed_status
  unwind
  all_goals simp

/-- `settle_sender` writes the status and the feedback only. The pair is done if all its data is acknowledged. -/
theorem hpcc_settles {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {status : image.GeneratorStatus}
    (parked : status ≠ .Finished) : Holds (scalar.hpcc.settle_sender g q status) fun g' =>
      g'.bytes_emitted = g.bytes_emitted ∧ (Idle g' ↔ q.pacer.total_bytes.val ≤ q.snd_una.val) := by
  intro g' run
  unfold scalar.hpcc.settle_sender at run
  obtain ⟨now, settled, run⟩ := Completion.bound run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain rfl := Completion.same run
  refine ⟨rfl, ?_⟩
  change now = .Finished ↔ _
  unfold scalar.hpcc.settled_status at settled
  split at settled <;> rename_i all <;> simp only [UScalar.le_equiv, ge_iff_le] at all
  · cases Completion.same settled; simp [all]
  · refine ⟨fun is => ?_, fun is => absurd is all⟩
    split at settled
    · exact absurd is (live_status _ settled)
    · cases Completion.same settled; exact absurd is parked

/-- The acknowledged data stays, and what was sent stays within the transfer. -/
structure Goes (q q' : hpcc.HpccGenerator) (bytes bytes' : U64) : Prop where
  una : q'.snd_una = q.snd_una
  within : bytes.val ≤ q.pacer.total_bytes.val → bytes'.val ≤ q.pacer.total_bytes.val

theorem hpcc_moves {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {next sourced count now : U64}
    {node : event.NodeId} {flow : event.FlowId} :
    Holds (scalar.hpcc.pace_emit g q next sourced node count now flow) fun res =>
      ∀ v, res.1 = .Ok v → Goes q res.2.2.1 g.bytes_emitted res.2.1.bytes_emitted := by
  unfold scalar.hpcc.pace_emit
  unwind
  all_goals intro v eq
  all_goals first
    | (simp at eq; done)
    | exact ⟨rfl, id⟩
    | (have size := hpcc_payload ‹hpcc.packet_payload_bytes _ _ _ = ok _›
       have value := grows ‹q.next_psn + _ = ok _›
       have more := ‹¬q.next_psn ≥ q.pacer.total_bytes›
       rw [ge_iff_le, UScalar.le_equiv] at more
       exact ⟨rfl, fun _ => by dsimp only; omega⟩)

theorem hpcc_rests {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {flow : event.FlowId} {sent : Bool}
    {now stop : U64} : Holds (scalar.hpcc.pace_reschedule g q sent now flow stop) fun res =>
      ∀ v, res.1 = .Ok v → res.2.1.bytes_emitted = g.bytes_emitted ∧ res.2.2.snd_una = q.snd_una ∧
        res.2.2.pacer.total_bytes = q.pacer.total_bytes ∧ v.1 ≠ .Finished := by
  unfold scalar.hpcc.pace_reschedule
  unwind
  all_goals intro v eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact ⟨rfl, rfl, rfl, by simp⟩)

/-- **What a step leaves of its pair.** -/
structure HpccPaced (g g' : image.FlowGeneratorState) (q q' : hpcc.HpccGenerator) : Prop where
  goes : Goes q q' g.bytes_emitted g'.bytes_emitted
  kind : g'.kind = .Hpcc q'
  idle : Idle g' ↔ q'.pacer.total_bytes.val ≤ q'.snd_una.val

theorem hpcc_pace_keeps {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {next sourced count stop : U64}
    {node : event.NodeId} {flow : event.FlowId} {parent : event.Event} :
    Holds (scalar.hpcc.pace g q next sourced node count parent flow stop) fun res =>
      ∀ tick, res.1 = .Ok tick → HpccPaced g res.2.1 q res.2.2.1 := by
  unfold scalar.hpcc.pace
  unwind
  all_goals intro tick eq
  all_goals first
    | (simp at eq; done)
    | (obtain ⟨bytes, idle⟩ := hpcc_settles (by simp) _ ‹scalar.hpcc.settle_sender _ _ .Blocked = ok _›
       exact ⟨⟨rfl, fun w => by dsimp only; rw [bytes]; exact w⟩, rfl, idle⟩)
    | (have goes := hpcc_moves _ ‹scalar.hpcc.pace_emit _ _ _ _ _ _ _ _ = ok _› _ (went ‹_›)
       obtain ⟨sent, una, total, live⟩ := hpcc_rests _ ‹scalar.hpcc.pace_reschedule _ _ _ _ _ _ = ok _› _ (went ‹_›)
       obtain ⟨bytes, idle⟩ := hpcc_settles live _ ‹scalar.hpcc.settle_sender _ _ _ = ok _›
       exact ⟨⟨una.trans goes.una, fun w => by dsimp only; rw [bytes, sent]; exact goes.within w⟩, rfl, idle⟩)

/-! ## The link gate -/

/-- What the gate does to the pair: nothing, or it parks the pair. -/
theorem hpcc_gate_keeps {position : Usize} {net : image.SimulationImage} {flow : event.FlowId}
    {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {link : Option image.HostPfcState} :
    Holds (scalar.hpcc.gate_tick position net flow g q link) fun res =>
      ∀ v, res.1 = .Ok v → (v = false ∧ res.2.1 = g) ∨ (v = true ∧ HpccPaced g res.2.1 q q) := by
  unfold scalar.hpcc.gate_tick
  unwind
  all_goals intro v eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact .inl ⟨rfl, rfl⟩)
    | (cases eq
       obtain ⟨bytes, idle⟩ := hpcc_settles (by simp) _ ‹scalar.hpcc.settle_sender _ _ .Blocked = ok _›
       exact .inr ⟨rfl, ⟨rfl, fun w => by dsimp only; rw [bytes]; exact w⟩, rfl, idle⟩)
    | exact absurd eq (by
        have := ‹core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _ _ _ = ok _›
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at this
        split at this <;> cases Completion.same this <;> simp)

theorem hpcc_gate_quiet {position : Usize} {net : image.SimulationImage} {flow : event.FlowId}
    {g g' : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {link link' : Option image.HostPfcState} {res}
    (run : scalar.hpcc.gate_tick position net flow g q link = ok (res, g', link')) :
    scalar.hpcc.gate_tick position net flow g q (unrecorded link) = ok (res, g', unrecorded link') ∧
      recordsOf link' = recordsOf link := by
  cases link with
  | none =>
    unfold scalar.hpcc.gate_tick at run ⊢
    cases Completion.same run; exact ⟨rfl, rfl⟩
  | some l =>
    unfold scalar.hpcc.gate_tick at run
    obtain ⟨⟨o, back⟩, parts, run⟩ := Completion.bound run
    obtain ⟨l', back', eq, parts', stays⟩ := parts_quiet parts
    rw [eq]
    unfold scalar.hpcc.gate_tick
    dsimp only at run ⊢
    rw [parts', bind_ok]
    cases o with
    | none => cases Completion.same run; exact ⟨by rw [(stays none).1]; rfl, (stays none).2⟩
    | some t =>
      obtain ⟨controllers, parked, credit⟩ := t
      dsimp only [uncurry] at run ⊢
      obtain ⟨r, prio, run⟩ := Completion.bound run
      rw [prio, bind_ok]
      obtain ⟨cf, branch, run⟩ := Completion.bound run
      rw [branch, bind_ok]
      cases cf with
      | Break residual =>
        dsimp only at run ⊢
        obtain ⟨r1, back1, run⟩ := Completion.bound run
        rw [back1, bind_ok]
        cases Completion.same run
        exact ⟨by rw [(stays _).1], (stays _).2⟩
      | Continue val =>
        dsimp only at run ⊢
        obtain ⟨cls, cast', run⟩ := Completion.bound run
        rw [cast', bind_ok]
        obtain ⟨blocked, asks, run⟩ := Completion.bound run
        rw [asks, bind_ok]
        cases blocked with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at run ⊢
          cases Completion.same run
          exact ⟨by rw [(stays _).1], (stays _).2⟩
        | true =>
          simp only [ite_true] at run ⊢
          obtain ⟨parked1, park, run⟩ := Completion.bound run
          rw [park, bind_ok]
          obtain ⟨g1, settled, run⟩ := Completion.bound run
          rw [settled, bind_ok]
          cases Completion.same run
          exact ⟨by rw [(stays _).1], (stays _).2⟩

/-! ## The step -/

/-- The sender when its timer fires. -/
abbrev fired (q : hpcc.HpccGenerator) : hpcc.HpccGenerator := { q with pacer_armed := false }

/-- **The HPCC step.** A closed link commits the park and sends nothing. An open link runs
    `hpcc::pace`, whose timers and packet are the step's. -/
theorem hpcc_ticked {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.hpcc c g next v link = ok (.Ok step, g', seq, sourced, pfc)) :
    ∃ q g1, g.kind = .Hpcc q ∧
      ((scalar.hpcc.gate_tick c.position c.network c.flow g (fired q) link = ok (.Ok true, g1, pfc) ∧
          step = scalar.host.pair.PARKED ∧ g' = g1 ∧ seq = next ∧ sourced = v) ∨
        (scalar.hpcc.gate_tick c.position c.network c.flow g (fired q) link = ok (.Ok false, g1, pfc) ∧
          ∃ paced q', scalar.hpcc.pace g1 (fired q) next v c.node c.node_count c.parent c.flow
              c.network.stop_time_ns = ok (.Ok paced, g', q', seq, sourced) ∧
            step.tick_ns = paced.tick_ns ∧ step.timer_ns = paced.timer_ns ∧
            match paced.emission with
            | none => step.data = none
            | some e => ∃ data, scalar.hpcc.data_packet c.flow c.parent.key.time_ns e.1 e.2 = ok (.Ok data) ∧
              step.data = some data)) := by
  unfold scalar.host.pair.hpcc at run
  cases kind : g.kind with
  | Hpcc q =>
    simp only [kind] at run
    split at run; swap
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    rename_i armed
    obtain ⟨b, differs, run⟩ := Completion.bound run
    split at run
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    rename_i mine
    split at run
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    rename_i now
    obtain ⟨⟨r, g1, link1⟩, gate, run⟩ := Completion.bound run
    refine ⟨q, g1, rfl, ?_⟩
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, uncurry] at run
    | Ok blocked =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases blocked with
    | true =>
      simp only [ite_true] at run
      cases Completion.same run
      exact .inl ⟨gate, rfl, rfl, rfl, rfl⟩
    | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r1, g2, q', n1, s1⟩, pace, run⟩ := Completion.bound run
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok paced =>
    simp only [uncurry, bind_ok] at run
    cases emission : paced.emission with
    | none =>
      simp only [emission] at run
      cases Completion.same run
      exact .inr ⟨gate, paced, q', pace, rfl, rfl, by rw [emission]⟩
    | some e =>
      simp only [emission] at run
      obtain ⟨r2, built, run⟩ := Completion.bound run
      cases r2 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok d =>
      try simp only [bind_ok] at run
      try dsimp only at run
      cases Completion.same run
      exact .inr ⟨gate, paced, q', pace, rfl, rfl, by rw [emission]; exact ⟨d, built, rfl⟩⟩
  | _ => simp [kind, scalar.host.pair.Context.unexpected] at run

/-- **The step does not read the trace flag or the records.** -/
theorem hpcc_quiet {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.hpcc c g next v link = ok (.Ok step, g', seq, sourced, pfc)) :
    scalar.host.pair.hpcc { c with full := false } g next v (unrecorded link) =
        ok (.Ok step, g', seq, sourced, unrecorded pfc) ∧ recordsOf pfc = recordsOf link := by
  -- The step before the gate reads only the pair and the timer.
  have through : ∀ {link : Option image.HostPfcState} {res : core.result.Result Bool scalar.ExecutionError}
      {g1 : image.FlowGeneratorState} {link1 link2 : Option image.HostPfcState} {q : hpcc.HpccGenerator},
      g.kind = .Hpcc q → scalar.hpcc.gate_tick c.position c.network c.flow g (fired q) link = ok (res, g1, link1) →
      scalar.hpcc.gate_tick c.position c.network c.flow g (fired q) (unrecorded link) = ok (res, g1, unrecorded link1) →
      scalar.host.pair.hpcc c g next v link = ok (.Ok step, g', seq, sourced, link2) →
      link2 = link1 ∧ scalar.host.pair.hpcc { c with full := false } g next v (unrecorded link) =
        ok (.Ok step, g', seq, sourced, unrecorded link1) := by
    intro link res g1 link1 link2 q kind gate gate' run
    unfold scalar.host.pair.hpcc at run ⊢
    simp only [kind] at run ⊢
    split at run; swap
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    rename_i armed
    rw [ite_eq_left armed]
    obtain ⟨b, differs, run⟩ := Completion.bound run
    rw [differs, bind_ok]
    split at run
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    rename_i mine
    rw [ite_eq_right mine]
    split at run
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    rename_i now
    rw [ite_eq_right now]
    rw [gate, bind_ok] at run
    rw [gate', bind_ok]
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, uncurry] at run
    | Ok blocked =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
    cases blocked with
    | true =>
      simp only [ite_true] at run ⊢
      cases Completion.same run; exact ⟨rfl, rfl⟩
    | false =>
    simp only [Bool.false_eq_true, ite_false] at run ⊢
    obtain ⟨⟨r1, g2, q', n1, s1⟩, pace, run⟩ := Completion.bound run
    rw [pace, bind_ok]
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok paced =>
    simp only [uncurry, bind_ok] at run ⊢
    cases emission : paced.emission with
    | none =>
      simp only [emission] at run ⊢
      cases Completion.same run; exact ⟨rfl, rfl⟩
    | some e =>
      simp only [emission] at run ⊢
      obtain ⟨r2, built, run⟩ := Completion.bound run
      rw [built, bind_ok]
      cases r2 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok d =>
      try simp only [bind_ok] at run ⊢
      try dsimp only at run ⊢
      cases Completion.same run; exact ⟨rfl, rfl⟩
  obtain ⟨q, g1, kind, ⟨gate, _⟩ | ⟨gate, _⟩⟩ := hpcc_ticked run
  all_goals
    obtain ⟨gate', stay⟩ := hpcc_gate_quiet gate
    exact ⟨(through kind gate gate' run).2, stay⟩

/-- **What a tick keeps of its pair.** -/
theorem hpcc_keeps {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {step : scalar.host.pair.Tick} {sel : Option roce_selective.HostSelectiveRoceState}
    (counted : Counted sel g) (run : scalar.host.pair.hpcc c g next v link = ok (.Ok step, g', seq, sourced, pfc)) :
    (∃ q, g.kind = .Hpcc q) ∧ fixedOf g' = fixedOf g ∧ (Idle g → Idle g') ∧ Counted sel g' := by
  have flow : g'.flow = g.flow := (hpcc_made _ run _ rfl).flow
  obtain ⟨q, g1, kind, how⟩ := hpcc_ticked run
  have tally := Edges.hpcc_tally counted kind
  have whole : (Edges.hpcc (fired q)).Whole := tally.whole
  obtain ⟨q', keeps, paced⟩ : ∃ q', Edges.Keeps (Edges.hpcc (fired q)) (Edges.hpcc q') ∧ HpccPaced g g' (fired q) q' := by
    rcases how with ⟨closed, _, rfl, _⟩ | ⟨opened, paced, q', pace, _⟩
    · rcases hpcc_gate_keeps _ closed _ rfl with ⟨no, _⟩ | ⟨_, P⟩
      · cases no
      · exact ⟨fired q, ⟨rfl, id, rfl, rfl, whole⟩, P⟩
    · rcases hpcc_gate_keeps _ opened _ rfl with ⟨_, eq⟩ | ⟨no, _⟩
      · have eq : g1 = g := eq
        subst eq
        exact ⟨q', Edges.hpcc_pace whole _ pace, hpcc_pace_keeps _ pace _ rfl⟩
      · cases no
  have total : q'.pacer.total_bytes = q.pacer.total_bytes := keeps.total
  have una : q'.snd_una = q.snd_una := paced.goes.una
  refine ⟨⟨q, kind⟩, ?_, fun idle => paced.idle.mpr ?_, Edges.hpcc_counted (q := q') ?_ paced.kind⟩
  · have fixed := keeps.fixed
    unfold fixedOf
    rw [kind, paced.kind, flow]
    exact congrArg _ fixed
  · rw [total, una]; exact tally.counts.all idle
  · refine tally.keeps (m := Edges.hpcc (fired q)) keeps ⟨?_, paced.idle.mp⟩
    change g'.bytes_emitted.val ≤ q'.pacer.total_bytes.val
    rw [total]; exact paced.goes.within tally.counts.within

/-- **The new packet of a tick** is of a pair that is not done, and has the size of its place. -/
theorem hpcc_tick_new {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {step : scalar.host.pair.Tick} {sel : Option roce_selective.HostSelectiveRoceState}
    (counted : Counted sel g) (run : scalar.host.pair.hpcc c g next v link = ok (.Ok step, g', seq, sourced, pfc))
    {d : image.PacketDescriptor} (data : step.data = some d) : ¬Idle g ∧ Edges.Made (fixedOf g).2 d := by
  obtain ⟨q, g1, kind, ⟨_, rfl, _⟩ | ⟨_, paced, q', pace, _, _, sent⟩⟩ := hpcc_ticked run
  · simp [scalar.host.pair.PARKED] at data
  have tally := Edges.hpcc_tally counted kind
  cases emission : paced.emission with
  | none => rw [emission] at sent; cases sent.symm.trans data
  | some e =>
    rw [emission] at sent
    obtain ⟨d1, built, is⟩ := sent
    cases is.symm.trans data
    obtain ⟨_, more, _⟩ := Sizes.hpcc_pace pace emission
    have new := Edges.hpcc_new pace emission built tally.whole
    refine ⟨tally.busy more, ?_⟩
    simp only [fixedOf, kind]
    exact new

end DispatchProof.PairTick
