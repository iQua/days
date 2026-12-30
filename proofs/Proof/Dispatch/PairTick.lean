import Proof.Dispatch.SelectiveTimeout
import Proof.Dispatch.HpccTimeout
import Proof.Dispatch.SwiftTimeout

/-! # The tick of a queue pair on the shipped code

A tick says that the time of the last frame plus its gap is over. The pair runs its timers up to the present and waits
for the card, if it has a packet to send. No packet is built here. The tick is a timer in the sense of `Renews`, with the
protocol part `tickQp`. `pair_tick_rung` says that `host_pair_tick` does this step. The trace flag changes only the
records, so `tickQp` states the step without it. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- What the tick of a pair reads of its event and of the run. -/
def tickContext (net : image.SimulationImage) (flow : event.FlowId) (a : Raw) (class' : U8) : scalar.host.pair.Context where
  full := false
  node := a.target
  node_count := 0#u64
  stop_time_ns := net.stop_time_ns
  parent := a
  flow := flow
  «class» := class'

/-- **The tick of a pair.** It leaves the pair with a next tick or without one. It never moves the timeout. -/
def tickQp : Qp := fun net flow sel _ g a out =>
  ∃ new class' rows, out = some new ∧ scalar.image_flow_priority net flow = ok (.Ok class') ∧
    scalar.host.pair.tick (tickContext net flow a class') g sel ⟨none, none⟩ =
      ok (.Ok new.tick, new.generator, new.selective, rows) ∧ new.deadline = none

theorem tickQp_unique {net : image.SimulationImage} {flow : event.FlowId} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : tickQp net flow sel position g a out)
    (right : tickQp net flow sel position g a out') : out = out' := by
  obtain ⟨new, cls, rows, rfl, prio, run, late⟩ := left
  obtain ⟨new', cls', rows', rfl, prio', run', late'⟩ := right
  cases same (prio.symm.trans prio')
  have := same (run.symm.trans run')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
  cases new; cases new'
  simp_all

/-! ## The trace flag changes only the records -/

variable {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
  {rows rows' : scalar.host.RoceRows} {tick : Option U64}

/-- The same call without a trace. -/
def muted (c : scalar.host.pair.Context) : scalar.host.pair.Context := { c with full := false, node_count := 0#u64 }

/-- Without a view of the sender before the step there is no record. -/
private theorem no_record {key : event.EventKey} {node : event.NodeId} {flow : event.FlowId} {kind : roce.RoceSenderKind}
    {class' : U8} {ends : Option U64} {input : Option image.RoceAckHeader} {emitted : Option roce.RoceEmission} :
    scalar.roce_sender_record key node flow kind class' r ends input emitted none g = ok none := by
  unfold scalar.roce_sender_record
  simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

private theorem go_back_n_quiet (run : scalar.host.pair.go_back_n_tick c g r rows = ok (.Ok tick, g', r', rows')) :
    g'.flow = g.flow ∧ scalar.host.pair.go_back_n_tick (muted c) g r ⟨none, none⟩ = ok (.Ok tick, g', r', ⟨none, none⟩) := by
  unfold scalar.host.pair.go_back_n_tick at run ⊢
  obtain ⟨before, _, run⟩ := bound run
  obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨o, ctrl⟩, phase, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨r1, g1, s1⟩, settle, run⟩ := bound run
  have silent : scalar.pfc.host.snapshot (muted c).full g r = ok none := by simp [scalar.pfc.host.snapshot, muted]
  rw [silent, bind_ok, freed, bind_ok]
  dsimp only [uncurry]
  rw [show scalar.pfc.host.phase_one (muted c).parent (muted c).flow (muted c).full _ _ = _ from phase_quiet phase, bind_ok]
  dsimp only [uncurry]
  rw [show scalar.qp.settle _ _ (muted c).parent.key.time_ns (muted c).stop_time_ns = _ from settle, bind_ok]
  cases r1 with
  | Err e => simp at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run ⊢
  obtain ⟨o1, _, run⟩ := bound run
  cases same run
  exact ⟨(settled_flow settle).trans rfl, by rw [no_record, bind_ok]⟩

private theorem selective_quiet {s : roce_selective.RoceSelectiveSenderState}
    {control control' : Option nscc.NsccSender}
    (run : scalar.host.pair.selective_tick c g r s control rows = ok (.Ok tick, g', r', control', rows')) :
    g'.flow = g.flow ∧ scalar.host.pair.selective_tick (muted c) g r s control ⟨none, none⟩ = ok (.Ok tick, g', r', control', ⟨none, none⟩) := by
  unfold scalar.host.pair.selective_tick at run ⊢
  obtain ⟨before, _, run⟩ := bound run
  obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨b1, complete, run⟩ := bound run
  obtain ⟨⟨s1, frozen⟩, choose, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨o, ctrl⟩, phase, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨r1, g1, r1', control1⟩, settle, run⟩ := bound run
  have silent : scalar.selective.snapshot (muted c).full g r s = ok none := by simp [scalar.selective.snapshot, muted]
  rw [silent, bind_ok, freed, bind_ok]
  dsimp only [uncurry]
  rw [complete, bind_ok, choose, bind_ok]
  dsimp only [uncurry]
  rw [show scalar.pfc.host.phase_one (muted c).parent (muted c).flow (muted c).full _ _ = _ from phase_quiet phase, bind_ok]
  dsimp only [uncurry]
  rw [show scalar.selective.settle _ _ _ _ (muted c).parent.key.time_ns (muted c).stop_time_ns = _ from settle, bind_ok]
  cases r1 with
  | Err e => simp at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run ⊢
  have ends : tick = t ∧ g' = g1 ∧ r' = r1' ∧ control' = control1 := by
    cases before with
    | none => cases same run; exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ends
  exact ⟨(selective_settled_flow settle).trans rfl, rfl⟩

/-- `expected` reads neither the flag nor the number of nodes. -/
private theorem expected_quiet {armed : Bool} {token : event.PayloadId}
    (run : scalar.host.pair.expected c g armed token = ok (.Ok ())) :
    armed = true ∧ scalar.host.pair.expected (muted c) g armed token = ok (.Ok ()) := by
  unfold scalar.host.pair.expected at run ⊢
  cases armed with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
  | true =>
  simp only [ite_true] at run ⊢
  obtain ⟨b, eq, run⟩ := bound run
  rw [show event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq token (muted c).parent.payload = ok b from eq, bind_ok]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
  | true =>
    simp only [ite_true] at run ⊢
    split at run
    · next due => exact ⟨trivial, if_pos due⟩
    · obtain ⟨_, _, run⟩ := bound run
      cases same run

/-- **A tick with a trace is one without**, apart from the records. The pair had its pacer armed, so it did not wait for
    the card before, and it keeps its flow. -/
theorem tick_quiet {sel sel' : Option roce_selective.HostSelectiveRoceState}
    (run : scalar.host.pair.tick c g sel rows = ok (.Ok tick, g', sel', rows')) :
    g'.flow = g.flow ∧ scalar.card.waits g = ok false ∧
      ∃ rows'', scalar.host.pair.tick (muted c) g sel ⟨none, none⟩ = ok (.Ok tick, g', sel', rows'') := by
  unfold scalar.host.pair.tick at run ⊢
  unfold scalar.card.waits
  cases kind : g.kind <;> simp only [kind] at run ⊢
  case Roce q =>
    obtain ⟨o, due, run⟩ := bound run
    cases o with
    | Err e => simp at run
    | Ok _ =>
    obtain ⟨armed, due⟩ := expected_quiet due
    rw [due, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
    obtain ⟨⟨o, back⟩, found, run⟩ := bound run
    rw [show scalar.selective.find_sender_mut sel (muted c).flow = _ from found, bind_ok]
    dsimp only [uncurry] at run ⊢
    cases o with
    | none =>
      obtain ⟨⟨r1, g1, q1, rows1⟩, ran, run⟩ := bound run
      dsimp only [uncurry] at run
      cases same run
      obtain ⟨kept, ran⟩ := go_back_n_quiet ran
      exact ⟨kept, by simp [armed], _, by dsimp only; rw [ran, bind_ok]; rfl⟩
    | some s =>
      obtain ⟨s, control⟩ := s
      obtain ⟨⟨r1, g1, q1, control1, rows1⟩, ran, run⟩ := bound run
      dsimp only [uncurry] at run
      cases same run
      obtain ⟨kept, ran⟩ := selective_quiet ran
      exact ⟨kept, by simp [armed], _, by dsimp only; rw [ran, bind_ok]; rfl⟩
  case Swift q =>
    obtain ⟨o, due, run⟩ := bound run
    cases o with
    | Err e => simp at run
    | Ok _ =>
    obtain ⟨armed, due⟩ := expected_quiet due
    rw [due, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
    obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
    rw [freed, bind_ok]
    dsimp only [uncurry] at run ⊢
    obtain ⟨⟨r1, g1, q1⟩, settle, run⟩ := bound run
    rw [show scalar.swift.settle _ _ (muted c).parent.key.time_ns (muted c).stop_time_ns = _ from settle, bind_ok]
    cases r1 with
    | Err e => simp at run
    | Ok t =>
    simp only [bind_ok, uncurry] at run ⊢
    have ends : tick = t ∧ g' = g1 ∧ sel' = sel := by
      split at run
      · obtain ⟨_, _, run⟩ := bound run
        cases same run; exact ⟨rfl, rfl, rfl⟩
      · cases same run; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := ends
    exact ⟨(swift_settled_flow settle).trans rfl, by simp [armed], _, if_neg (by simp [muted])⟩
  case Hpcc q =>
    obtain ⟨o, due, run⟩ := bound run
    cases o with
    | Err e => simp at run
    | Ok _ =>
    obtain ⟨armed, due⟩ := expected_quiet due
    rw [due, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
    obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
    rw [freed, bind_ok]
    dsimp only [uncurry] at run ⊢
    obtain ⟨⟨r1, g1, q1⟩, settle, run⟩ := bound run
    rw [show scalar.hpcc.settle _ _ (muted c).parent.key.time_ns (muted c).parent.key.time_ns (muted c).stop_time_ns = _ from settle,
      bind_ok]
    dsimp only [uncurry] at run ⊢
    cases same run
    exact ⟨(hpcc_settled_flow settle).trans rfl, by simp [armed], _, rfl⟩
  all_goals
    obtain ⟨_, _, run⟩ := bound run
    cases same run

/-! ## The handler -/

/-- **`host_pair_tick` on the shipped code.** The dispatcher has read the flow of the timer packet. -/
theorem pair_tick_rung {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {flow : event.FlowId} {blank out : Children} (real : Real (hostStorage sentBits) x) (still : Still x.image x)
    (owner : node.id = a.target) (names : flow.val = flowOf a)
    (run : scalar.host.pair.TransitionState.host_pair_tick x node a flow blank = ok (.Ok (), y, out)) :
    Does sentBits flowOf tickQp x y node a blank out := by
  unfold scalar.host.pair.TransitionState.host_pair_tick at run
  obtain ⟨r, made, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok c =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨cls, prio, quiet, c_node, c_class⟩ : ∃ cls, scalar.image_flow_priority x.image flow = ok (.Ok cls) ∧
      muted c = tickContext x.image flow a cls ∧ c.node = node.id ∧ c.class = cls := by
    unfold scalar.host.pair.TransitionState.pair_context at made
    obtain ⟨_, _, made⟩ := bound made
    obtain ⟨_, _, made⟩ := bound made
    obtain ⟨_, _, made⟩ := bound made
    obtain ⟨r1, prio, made⟩ := bound made
    cases r1 with
    | Err e => simp at made
    | Ok cls =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at made
    cases same made
    exact ⟨cls, prio, by simp [muted, tickContext, owner], rfl, rfl⟩
  obtain ⟨⟨r1, back⟩, borrow, run⟩ := bound run
  simp only [uncurry] at run
  cases r1 with
  | Err e => cases same run
  | Ok o =>
  cases o with
  | none => obtain ⟨_, _, run⟩ := bound run; cases same run
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨s, i, g, L, rfl⟩ := lent real.whole borrow
  simp only at run
  obtain ⟨⟨r2, g1, sel1, rows⟩, ran, run⟩ := bound run
  cases r2 with
  | Err e => simp at run
  | Ok tick =>
  simp only [bind_ok, uncurry] at run
  obtain ⟨kept, was, rows0, silent⟩ := tick_quiet (g := g) (sel := s.roce_selective) ran
  have step : tickQp x.image flow s.roce_selective position g a (some ⟨g1, sel1, tick, none⟩) :=
    ⟨_, cls, rows0, rfl, prio, quiet ▸ silent, rfl⟩
  obtain ⟨waits, ready, run⟩ := bound run
  have seated : ∃ pfc cursor middle z, scalar.host.reseat node.id s.pfc cls position false g1 = ok (.Ok (), pfc) ∧
      scalar.qp.timers node.id a a.payload tick none s.next_origin_seq blank = ok (.Ok (), cursor, middle) ∧
      scalar.host.pair.TransitionState.publish_rows (back (.Ok (some (position, { SourceTick.view s g x.packets with
        generator := g1, pfc := pfc, selective := sel1
        port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } })))) rows = ok z ∧
      scalar.host.TransitionState.ask_card z node a middle = ok (.Ok (), y, out) := by
    unfold scalar.host.reseat
    rw [ready, bind_ok]
    cases waits with
    | true =>
      simp only [ite_true] at run
      obtain ⟨⟨r3, pfc⟩, seat, run⟩ := bound run
      cases r3 with
      | Err e => simp at run
      | Ok _ =>
      simp only [bind_ok, uncurry] at run
      obtain ⟨⟨r4, cursor, middle⟩, sent, run⟩ := bound run
      cases r4 with
      | Err e => simp at run
      | Ok _ =>
      simp only [bind_ok, uncurry] at run
      obtain ⟨z, publish, ask⟩ := bound run
      exact ⟨pfc, cursor, middle, z, by rw [← c_class, ite_eq_right (by simp)]; exact seat, sent, publish, ask⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨r4, cursor, middle⟩, sent, run⟩ := bound run
      cases r4 with
      | Err e => simp at run
      | Ok _ =>
      simp only [bind_ok, uncurry] at run
      obtain ⟨z, publish, ask⟩ := bound run
      exact ⟨s.pfc, cursor, middle, z, by simp, sent, publish, ask⟩
  obtain ⟨pfc, cursor, middle, z, seat, sent, publish, ask⟩ := seated
  obtain ⟨transitions, rfl⟩ := published publish
  exact L.does (new := ⟨g1, sel1, tick, none⟩) real still owner names step prio was kept seat sent ask

end DispatchProof.HostArm
