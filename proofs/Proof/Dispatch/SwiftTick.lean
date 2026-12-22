import Proof.Dispatch.Edges
import Proof.Dispatch.PairKeeps
import Proof.Dispatch.PairQuiet

/-! # The pacing tick of a Swift pair

`swift_ticked` takes the shipped step `pair.swift` apart: the link gate and `swift.pace`. The
rest is what the arm needs of it: the step does not read the run's records (`swift_quiet`), it
keeps the pair's constants and counters (`swift_keeps`), and its packet has the size of its
place (`swift_tick_new`). -/

namespace DispatchProof.PairTick

open Aeneas Aeneas.Std Result RustTime Sizes
open HostArm (Counted Idle Counts fixedOf unrecorded recordsOf)

/-- **The step of a Swift pair**: the timer is its own and due, the link is read, and the pacer runs. -/
theorem swift_ticked {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.swift c g next v link rows = ok (.Ok step, g', seq, sourced, pfc, rows')) :
    ∃ q blocked out q', g.kind = .Swift q ∧ q.pacing_timer_payload = c.parent.payload ∧
      scalar.swift.link_blocked c.network c.flow q link = ok (.Ok blocked) ∧
      scalar.swift.pace c.node c.node_count c.parent c.flow c.network.stop_time_ns c.full blocked g q next v =
        ok (.Ok out, g', q', seq, sourced) ∧
      step = ⟨out.pace_timer_ns, out.rto_timer_ns, out.data⟩ ∧ pfc = link ∧
      (∀ (full : Bool) link1, scalar.swift.link_blocked c.network c.flow q link1 = ok (.Ok blocked) →
        ∀ out1, scalar.swift.pace c.node c.node_count c.parent c.flow c.network.stop_time_ns full blocked g q next v =
          ok (.Ok out1, g', q', seq, sourced) → out1.record = none →
        scalar.host.pair.swift { c with full := full } g next v link1 ⟨none, none⟩ =
          ok (.Ok ⟨out1.pace_timer_ns, out1.rto_timer_ns, out1.data⟩, g', seq, sourced, link1, ⟨none, none⟩)) := by
  unfold scalar.host.pair.swift at run
  cases kind : g.kind <;> rw [kind] at run <;> dsimp only at run
  case Swift q =>
    split at run; swap
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    rename_i armed
    obtain ⟨b, test, run⟩ := Completion.bound run
    split at run
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    rename_i mine
    split at run
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    rename_i due
    obtain ⟨r, gate, run⟩ := Completion.bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok blocked =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r1, g1, q', n1, s1⟩, pace, run⟩ := Completion.bound run
    simp only [uncurry] at run
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok out =>
    simp only [bind_ok] at run
    obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run
    refine ⟨q, blocked, out, q', rfl, ?_, gate, pace, rfl, rfl, fun full link1 gate1 out1 pace1 bare => ?_⟩
    · unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at test
      obtain ⟨c', test', test⟩ := Completion.bound test
      simp only [event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] at test'
      obtain rfl := Completion.same test'
      have eq := Completion.same test
      simp only [Bool.not_eq_true] at mine
      rw [mine] at eq
      exact of_decide_eq_true (Classical.not_not.mp (of_decide_eq_false eq))
    · unfold scalar.host.pair.swift
      rw [kind]
      dsimp only
      rw [ite_eq_left armed, test, bind_ok, ite_eq_right mine, ite_eq_right due, gate1, bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [pace1, bind_ok]
      simp only [uncurry, bind_ok, bare]
      simp [scalar.host.keep, core.option.Option.is_some]
  all_goals (obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run)

/-- The pacer without a trace record. -/
theorem swift_pace_plain {node : event.NodeId} {nodes stop next v seq sourced : U64} {parent : event.Event} {flow : event.FlowId}
    {full blocked : Bool} {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} {out : scalar.swift.PaceOut}
    (run : scalar.swift.pace node nodes parent flow stop full blocked g q next v = ok (.Ok out, g', q', seq, sourced)) :
    scalar.swift.pace node nodes parent flow stop false blocked g q next v =
      ok (.Ok { out with record := none }, g', q', seq, sourced) := by
  unfold scalar.swift.pace at run ⊢
  obtain ⟨⟨r, q1, bytes, count, tick, status⟩, step, run⟩ := Completion.bound run
  rw [step, bind_ok]
  simp only [uncurry] at run ⊢
  obtain ⟨r1, mapped, run⟩ := Completion.bound run
  rw [mapped, bind_ok]
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok paced =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
  cases sent : paced.emitted with
  | none =>
    rw [sent] at run
    dsimp only at run ⊢
    obtain ⟨n, eq, run⟩ := Completion.bound run
    rw [eq, bind_ok]
    simp only [Bool.false_eq_true, ite_false]
    split at run
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run; rfl
    · cases Completion.same run; rfl
  | some e =>
    rw [sent] at run
    dsimp only at run ⊢
    obtain ⟨⟨r2, n1, s1⟩, eq, run⟩ := Completion.bound run
    rw [eq, bind_ok]
    simp only [uncurry] at run ⊢
    cases r2 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok id =>
    simp only [bind_ok] at run ⊢
    obtain ⟨d, eq, run⟩ := Completion.bound run
    rw [eq, bind_ok]
    obtain ⟨n, eq, run⟩ := Completion.bound run
    rw [eq, bind_ok]
    simp only [Bool.false_eq_true, ite_false]
    split at run
    · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run; rfl
    · cases Completion.same run; rfl

/-- The link gate does not read the records. -/
theorem swift_gate_quiet {net : image.SimulationImage} {flow : event.FlowId} {q : image.SwiftGenerator}
    {link : Option image.HostPfcState} :
    scalar.swift.link_blocked net flow q (unrecorded link) = scalar.swift.link_blocked net flow q link := by
  rcases link with _ | ⟨paused, parked, _ | (credit | q | ⟨credit, q⟩)⟩ <;> rfl

/-- **The step does not read the run's records**, the trace flag and the trace rows. -/
theorem swift_quiet {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.swift c g next v link rows = ok (.Ok step, g', seq, sourced, pfc, rows')) :
    scalar.host.pair.swift { c with full := false } g next v (unrecorded link) ⟨none, none⟩ =
        ok (.Ok step, g', seq, sourced, unrecorded pfc, ⟨none, none⟩) ∧ recordsOf pfc = recordsOf link := by
  obtain ⟨q, blocked, out, q', _, _, gate, pace, rfl, rfl, again⟩ := swift_ticked run
  exact ⟨again false _ (swift_gate_quiet.trans gate) { out with record := none } (swift_pace_plain pace) rfl, rfl⟩

/-! ## The status and the counters -/

/-- What the pacer's restart leaves: a pair is done if all its data is acknowledged. -/
private theorem schedules {q : image.SwiftGenerator} {next now stop : U64} {status : image.GeneratorStatus} :
    Holds (swift.maybe_schedule_pace q next status now stop) fun res => res.2.1.snd_una = q.snd_una ∧
      ∀ t, res.1 = .Ok t → (res.2.2.2 = .Finished ↔ q.total_bytes.val ≤ q.snd_una.val) := by
  unfold swift.maybe_schedule_pace
  split
  · refine Holds.bind fun status1 now => Holds.pure ⟨rfl, fun _ _ => ?_⟩
    change status1 = .Finished ↔ _
    unfold swift.settle_status at now
    split at now
    · rename_i all; cases Completion.same now; exact ⟨fun _ => by scalar_tac, fun _ => rfl⟩
    · rename_i no
      refine ⟨fun is => ?_, fun all => absurd all (by scalar_tac)⟩
      rw [is] at now; cases Completion.same now
  split
  · rename_i all; exact Holds.pure ⟨rfl, fun _ _ => ⟨fun _ => by scalar_tac, fun _ => rfl⟩⟩
  rename_i no
  have no : ¬q.total_bytes.val ≤ q.snd_una.val := by scalar_tac
  unwind
  all_goals refine ⟨rfl, fun t ok' => ?_⟩
  all_goals first
    | (cases ok'; done)
    | exact ⟨(fun is => nomatch is), (fun all => absurd all no)⟩

/-- **What a pace step leaves of its counters.** -/
structure SwiftCounters (q q' : image.SwiftGenerator) (sent : U64) (status : image.GeneratorStatus) (bytes : U64) : Prop where
  within : sent.val ≤ q.total_bytes.val → bytes.val ≤ q.total_bytes.val
  una : q'.snd_una = q.snd_una
  done : status = .Finished ↔ q.total_bytes.val ≤ q.snd_una.val

private theorem emits {q : image.SwiftGenerator} {bytes count tick stop now : U64} {st : image.GeneratorStatus}
    (more : q.next_psn.val < q.total_bytes.val) :
    Holds (swift.emit_paced_packet q bytes count tick st stop now) fun res =>
      ∀ out, res.1 = .Ok out → SwiftCounters q res.2.1 bytes res.2.2.2.2.2 res.2.2.1 := by
  unfold swift.emit_paced_packet
  refine Holds.bind fun size sized => Holds.bind fun next sum => ?_
  have inside : next.val ≤ q.total_bytes.val := by
    have := swift_size sized
    have := UScalar.add_equiv q.next_psn size
    rw [show q.next_psn + size = ok next from sum] at this
    have := this.2.1
    omega
  unwind
  all_goals intro out ok'
  all_goals first
    | (cases ok'; done)
    | (obtain ⟨una, done⟩ := schedules _ ‹swift.maybe_schedule_pace _ _ _ _ _ = ok _›
       first
         | exact ⟨id, una, done _ (went ‹_›)⟩
         | exact ⟨fun _ => inside, una, done _ (went ‹_›)⟩)

attribute [local irreducible] swift.emit_paced_packet in
/-- **The counters after the pacer ran.** A packet leaves only from a pair that is not done. -/
theorem swift_on_pace_counts {q : image.SwiftGenerator} {bytes count tick stop now : U64} {st : image.GeneratorStatus} {blocked : Bool} :
    Holds (swift.on_pace q bytes count tick st stop now blocked) fun res =>
      ∀ out, res.1 = .Ok out → SwiftCounters q res.2.1 bytes res.2.2.2.2.2 res.2.2.1 ∧
        (out.emitted.isSome → ¬q.total_bytes.val ≤ q.snd_una.val) := by
  unfold swift.on_pace
  unwind
  all_goals first
    | (intro out ok'; cases ok'; done)
    | (have all := ‹q.snd_una ≥ q.total_bytes›
       have all : q.total_bytes.val ≤ q.snd_una.val := all
       exact fun out ok' => ⟨⟨id, rfl, fun _ => all, fun _ => rfl⟩, by cases ok'; exact nofun⟩)
    | (have no : ¬q.total_bytes.val ≤ q.snd_una.val := ‹¬q.snd_una ≥ q.total_bytes›
       first
         | exact fun out ok' => ⟨⟨id, rfl, (fun is => nomatch is), (fun all => absurd all no)⟩, fun _ => no⟩
         | (have more := ‹¬q.next_psn ≥ q.total_bytes›
            rw [ge_iff_le, UScalar.le_equiv] at more
            exact fun _ run out ok' => by
              have counts := emits (q := { q with pacer_armed := false }) (Nat.not_le.mp more) _ run out ok'
              exact ⟨⟨counts.within, counts.una, counts.done⟩, fun _ => no⟩))

/-- `swift.pace` stores what the pacer returns, and makes the packet that it sends. -/
theorem swift_pace_counts {node : event.NodeId} {nodes stop next v seq sourced : U64} {parent : event.Event} {flow : event.FlowId}
    {full blocked : Bool} {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} {out : scalar.swift.PaceOut}
    (run : scalar.swift.pace node nodes parent flow stop full blocked g q next v = ok (.Ok out, g', q', seq, sourced)) :
    g'.kind = .Swift q' ∧ SwiftCounters q q' g.bytes_emitted g'.next_emission.status g'.bytes_emitted ∧
      (out.data.isSome → ¬q.total_bytes.val ≤ q.snd_una.val) := by
  have all : Holds (scalar.swift.pace node nodes parent flow stop full blocked g q next v) fun res => ∀ out, res.1 = .Ok out →
      res.2.1.kind = .Swift res.2.2.1 ∧ SwiftCounters q res.2.2.1 g.bytes_emitted res.2.1.next_emission.status res.2.1.bytes_emitted ∧
        (out.data.isSome → ¬q.total_bytes.val ≤ q.snd_una.val) := by
    unfold scalar.swift.pace
    refine Holds.bind fun ⟨r, q1, bytes, count, tick, status⟩ paced => ?_
    have counts := swift_on_pace_counts _ paced
    cases r with
    | Err e =>
      dsimp only [uncurry]
      unwind
      all_goals intro out ok'
      all_goals first
        | (cases ok'; done)
        | (exfalso
           obtain ⟨_, _, no⟩ := Completion.bound ‹core.result.Result.map_err _ (core.result.Result.Err _) _ = ok _›
           cases Completion.same no
           cases went ‹_›)
    | Ok sent =>
      obtain ⟨now, live⟩ := counts sent rfl
      dsimp only [uncurry]
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases emitted : sent.emitted with
      | none =>
        dsimp only
        unwind
        all_goals (intro out ok'; cases ok'; exact ⟨rfl, now, nofun⟩)
      | some e =>
        have live := live (by rw [emitted]; rfl)
        dsimp only
        unwind
        all_goals intro out ok'
        all_goals first
          | (cases ok'; done)
          | (cases ok'; exact ⟨rfl, now, fun _ => live⟩)
  exact all _ run out rfl

/-- **What a tick keeps of its pair.** -/
theorem swift_keeps {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    {sel : Option roce_selective.HostSelectiveRoceState} (counted : Counted sel g)
    (run : scalar.host.pair.swift c g next v link rows = ok (.Ok step, g', seq, sourced, pfc, rows')) :
    fixedOf g' = fixedOf g ∧ (Idle g → Idle g') ∧ Counted sel g' := by
  have flow : g'.flow = g.flow := (swift_made _ run _ rfl).flow
  obtain ⟨q, blocked, out, q', kind, _, _, pace, _⟩ := swift_ticked run
  obtain ⟨counts, whole⟩ := Edges.swift_whole counted kind
  have keeps : Edges.Keeps (Edges.swift q) (Edges.swift q') := Edges.swift_pace whole _ pace
  obtain ⟨kind', now, _⟩ := swift_pace_counts pace
  have total : q'.total_bytes = q.total_bytes := keeps.total
  have una := now.una
  refine ⟨?_, fun idle => now.done.mpr (counts.all idle), Edges.swift_counted (q := q') ⟨?_, fun idle => ?_⟩ keeps.whole kind'⟩
  · have fixed := keeps.fixed
    unfold fixedOf
    rw [kind, kind', flow]
    exact congrArg _ fixed
  · rw [total]; exact now.within counts.within
  · rw [total, una]; exact now.done.mp idle

/-- **The new packet of a tick** is of a pair that is not done, and has the size of its place. -/
theorem swift_tick_new {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    {sel : Option roce_selective.HostSelectiveRoceState} (counted : Counted sel g)
    (run : scalar.host.pair.swift c g next v link rows = ok (.Ok step, g', seq, sourced, pfc, rows'))
    {d : image.PacketDescriptor} (data : step.data = some d) : ¬Idle g ∧ Edges.Made (fixedOf g).2 d := by
  obtain ⟨q, blocked, out, q', kind, _, _, pace, rfl, _⟩ := swift_ticked run
  obtain ⟨counts, whole⟩ := Edges.swift_whole counted kind
  have data : out.data = some d := data
  obtain ⟨_, _, live⟩ := swift_pace_counts pace
  refine ⟨fun idle => live (by rw [data]; rfl) (counts.all idle), ?_⟩
  have fixed : (fixedOf g).2 = (Edges.swift q).fixed := by simp only [fixedOf, kind, Edges.swift]
  exact fixed ▸ Edges.swift_new pace data whole

end DispatchProof.PairTick
