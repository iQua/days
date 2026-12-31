import Proof.Dispatch.OnSpec.HpccHistory
import Proof.Dispatch.OnSpec.PairRows
import Proof.Dispatch.TimeoutArm
import Proof.Dispatch.PairTick
import Proof.Dispatch.RoceFeedback
import Proof.Dispatch.SelectiveFeedback
import Proof.Dispatch.SwiftFeedback
import Proof.Roce.Feedback
import Proof.Roce.Frame
import Proof.Roce.Tick
import Proof.Roce.Timeout
import Proof.Selective.Ack
import Proof.Selective.Nack
import Proof.Selective.Frame
import Proof.Selective.Tick
import Proof.Selective.Timeout
import Proof.Hpcc.Frame
import Proof.Hpcc.Tick
import Proof.Hpcc.Timeout
import Proof.Hpcc.Reply
import Proof.Swift.Frame
import Proof.Swift.Tick
import Proof.Swift.Timeout
import Proof.Swift.Reply

/-! # The steps of a queue pair are the steps of its specification

A queue pair takes a step at its turn at the card, at its tick, at its timeout and at a reply. For each of these there is one
relation with one case for each transport, and one theorem: from a pair that stands (`PairStands`), the shipped call takes the
step of the specification of its transport, the pair stands again, and the host keeps its records of the other pairs. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {sel sel' : Option roce_selective.HostSelectiveRoceState} {g g' : image.FlowGeneratorState}

/-! ## The turn of a pair at the card -/

/-- **The frame that the pair `g` builds at its turn.** Its transport chooses the packet, moves its counters, starts its
    timeout if nothing was on its way, and says what the pair does next: wait at the card again, a tick, or rest. -/
inductive PairFrames (c : scalar.host.pair.Context) (link : image.LinkDescriptor) (sel : Option roce_selective.HostSelectiveRoceState)
    (next sourced : U64) (g : image.FlowGeneratorState) (o : Shipment) : Prop
  | goBackN {r r' rows ends packet} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = none) (same : o.new.selective = sel)
      (step : RoceProof.Frames c link g r next sourced o.frame o.new.generator r' o.next o.sourced rows ends packet)
  | selective {r s r' s' rows ends packet} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s)
      (record' : recordFor o.new.selective g.flow = some s')
      (step : SelectiveProof.Frames c link g r s next sourced o.frame o.new.generator r' s' o.next o.sourced rows ends packet)
      (plain : controlFor sel g.flow = none)
  | nscc {r s n r' s' n' rows} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s)
      (control : controlFor sel g.flow = some n) (waits : scalar.card.waits g = ok true)
      (call : scalar.host.pair.selective_frame c g r s (some n) next sourced link ⟨none, none⟩ =
        ok (.Ok o.frame, o.new.generator, r', s', some n', o.next, o.sourced, rows))
      (write : WrotePair sel o.new.selective g.flow s' (some n'))
  | hpcc {q} (kind : g.kind = .Hpcc q) (same : o.new.selective = sel) (step : ∀ history, ∃ q' ends packet wire,
      HpccProof.Frames c link g q history next sourced o.frame o.new.generator q' o.next o.sourced ends packet wire)
  | swift {q q' ends packet} (kind : g.kind = .Swift q) (same : o.new.selective = sel)
      (step : SwiftProof.Frames c link g q next sourced o.frame o.new.generator q' o.next o.sourced ends packet)
  | falcon {h table} (kind : g.kind = .Falcon h) (flow : o.packet.flow = c.flow)
      (run : HostArm.Frames c link sel table next sourced g o)

/-- **The turn of a pair is the frame of its specification.** -/
theorem PairStands.frames {c : scalar.host.pair.Context} {link : image.LinkDescriptor} {next sourced : U64} {o : Shipment}
    (stands : PairStands sel g) (waits : scalar.card.waits g = ok true) (own : c.flow = g.flow)
    {ends : Option image.SwiftHostReceivers} (step : HostArm.Frames c link sel ends next sourced g o) :
    PairFrames (untraced c) link sel next sourced g o ∧ Left g.flow sel o.new := by
  obtain ⟨rows, run⟩ := step
  cases stands with
  | goBackN record s =>
    rename_i r
    have chosen : (RoceProof.senderState g r).pacer = .waiting := by simpa [s.waits] using waits
    unfold scalar.host.pair.frame at run
    rw [s.kind] at run
    dsimp only at run
    obtain ⟨⟨found, back⟩, look, run⟩ := bound run
    rw [show (untraced c).flow = g.flow from own] at look
    obtain rfl := record_none look record
    obtain ⟨⟨res, g1, r1, next1, sourced1, rows1⟩, call, run⟩ := bound run
    have e := same run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, ⟨kept, _⟩, rfl, rfl, rfl⟩ := e
    obtain ⟨stands', ends, packet, step⟩ := RoceProof.frame_spec s chosen call
    have kept : o.new.selective = sel := kept.symm.trans (written_none look)
    have flow : o.new.generator.flow = g.flow := step.moved.flow
    exact ⟨.goBackN s.kind record kept step, .plain (.goBackN (by rw [kept, flow]; exact record) stands') flow kept⟩
  | selective record plain s =>
    rename_i r state
    have chosen : (SelectiveProof.selectiveSenderState g r state).pacer = .waiting := by simpa [s.waits] using waits
    unfold scalar.host.pair.frame at run
    rw [s.kind] at run
    dsimp only at run
    obtain ⟨⟨found, back⟩, look, run⟩ := bound run
    rw [show (untraced c).flow = g.flow from own] at look
    obtain rfl := record_some look record plain
    obtain ⟨⟨res, g1, r1, s1, ctrl, next1, sourced1, rows1⟩, call, run⟩ := bound run
    have e := same run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, ⟨kept, _⟩, rfl, rfl, rfl⟩ := e
    obtain ⟨rfl, stands', ends, packet, step⟩ := SelectiveProof.frame_spec s chosen rfl call
    have flow : o.new.generator.flow = g.flow := step.moved.flow
    have wrote := written_some look step.moved.selective.1 rfl kept
    exact ⟨.selective s.kind record wrote.record step plain, .recovery wrote flow stands'⟩
  | nscc kind record control =>
    unfold scalar.host.pair.frame at run
    rw [kind] at run
    dsimp only at run
    obtain ⟨⟨found, back⟩, look, run⟩ := bound run
    rw [show (untraced c).flow = g.flow from own] at look
    obtain rfl := record_some look record control
    obtain ⟨⟨res, g1, r1, s1, ctrl, next1, sourced1, rows1⟩, call, run⟩ := bound run
    have e := same run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, ⟨kept, _⟩, rfl, rfl, rfl⟩ := e
    obtain ⟨flow, kind', named, shape⟩ := frame_rows call
    obtain ⟨n1, rfl⟩ := Option.isSome_iff_exists.mp shape
    have wrote := written_some (c' := some n1) look named rfl kept
    exact ⟨.nscc kind record control waits call wrote, .nscc wrote flow kind'⟩
  | hpcc s =>
    rename_i q
    have chosen : ∀ history, (HpccProof.senderOf g q history).pacer = .waiting := fun history => by
      have : (HpccProof.senderOf g q []).pacer = .waiting := by simpa [s.waits] using waits
      exact this
    obtain ⟨kept, _, _, q', _, _, _, stands', step⟩ := HpccProof.frame_spec s (chosen []) run
    have kept := congrArg Prod.fst kept
    refine ⟨.hpcc s.kind kept fun history => ?_, .plain (.hpcc stands') step.moved.flow kept⟩
    obtain ⟨_, _, _, q', ends, packet, wire, _, step⟩ := HpccProof.frame_spec (hpcc_anew s (.inr rfl)) (chosen history) run
    exact ⟨q', ends, packet, wire, step⟩
  | swift s =>
    rename_i q
    have chosen : (SwiftProof.senderOf g q).pacer = .waiting := by simpa [s.waits] using waits
    obtain ⟨kept, _, q', ends, packet, stands', step, _⟩ := SwiftProof.frame_spec s chosen run
    have kept := congrArg Prod.fst kept
    exact ⟨.swift s.kind kept step, .plain (.swift stands') step.moved.flow kept⟩

/-! ## The tick of a pair -/

/-- **The tick of the pair `g`.** It is due now and names the pair. The pair decides again what it does next. -/
inductive PairTicks (c : scalar.host.pair.Context) (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState)
    (new : Renewal) : Prop
  | goBackN {r r' rows} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = none) (same : new.selective = sel)
      (due : CardProof.Due c g r.pacer_armed r.pacing_timer_payload) (step : RoceProof.Ticks c g r new.tick new.generator r' rows)
  | selective {r s r' rows} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s) (record' : recordFor new.selective g.flow = some s)
      (due : CardProof.Due c g r.pacer_armed r.pacing_timer_payload) (step : SelectiveProof.Ticks c g r s new.tick new.generator r' rows)
      (plain : controlFor sel g.flow = none)
  | nscc {r s n r' rows} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s)
      (control : controlFor sel g.flow = some n) (due : CardProof.Due c g r.pacer_armed r.pacing_timer_payload)
      (call : scalar.host.pair.selective_tick c g r s (some n) ⟨none, none⟩ =
        ok (.Ok new.tick, new.generator, r', some n, rows))
      (write : WrotePair sel new.selective g.flow s (some n))
  | hpcc {q} (kind : g.kind = .Hpcc q) (same : new.selective = sel)
      (step : ∀ history, ∃ q', HpccProof.Ticks c g q history new.tick new.generator q')
  | swift {q q'} (kind : g.kind = .Swift q) (same : new.selective = sel) (step : SwiftProof.Ticks c g q new.tick new.generator q')

/-- **The tick of a pair is the tick of its specification.** -/
theorem PairStands.ticks {net : image.SimulationImage} {position : Usize} {a : Raw} {new : Renewal} (stands : PairStands sel g)
    (step : tickQp net g.flow sel position g a (some new)) : new.deadline = none ∧
      ∃ class', scalar.image_flow_priority net g.flow = ok (.Ok class') ∧
        PairTicks (tickContext net g.flow a class') sel g new ∧ Left g.flow sel new := by
  obtain ⟨_, class', rows, is, prio, run, late⟩ := step
  cases Option.some.inj is
  refine ⟨late, class', prio, ?_⟩
  cases stands with
  | goBackN record s =>
    unfold scalar.host.pair.tick at run
    rw [s.kind] at run
    dsimp only at run
    obtain ⟨res, expected, run⟩ := bound run
    cases res with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨found, back⟩, look, run⟩ := bound run
    obtain rfl := record_none look record
    obtain ⟨_, branch, run⟩ := bound run
    obtain ⟨⟨res, g1, r1, rows1⟩, call, branch⟩ := bound branch
    cases same branch
    cases res with
    | Err e => simp [uncurry, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok t =>
    simp only [uncurry, bind_ok, ok.injEq, Prod.mk.injEq,
      core.result.Result.Ok.injEq, scalar.qp.Timers.mk.injEq, true_and] at run
    obtain ⟨rfl, rfl, ⟨kept, _⟩, rfl⟩ := run
    obtain ⟨stands', step⟩ := RoceProof.tick_spec s call
    have kept : new.selective = sel := kept.symm.trans (written_none look)
    have flow : new.generator.flow = g.flow := step.moved.flow
    exact ⟨.goBackN s.kind record kept (CardProof.expected_spec expected) step,
      .plain (.goBackN (by rw [kept, flow]; exact record) stands') flow kept⟩
  | selective record plain s =>
    unfold scalar.host.pair.tick at run
    rw [s.kind] at run
    dsimp only at run
    obtain ⟨res, expected, run⟩ := bound run
    cases res with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨found, back⟩, look, run⟩ := bound run
    obtain rfl := record_some look record plain
    obtain ⟨_, branch, run⟩ := bound run
    obtain ⟨⟨res, g1, r1, ctrl, rows1⟩, call, branch⟩ := bound branch
    cases same branch
    cases res with
    | Err e => simp [uncurry, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok t =>
    simp only [uncurry, bind_ok, ok.injEq, Prod.mk.injEq,
      core.result.Result.Ok.injEq, scalar.qp.Timers.mk.injEq, true_and] at run
    obtain ⟨rfl, rfl, ⟨kept, _⟩, rfl⟩ := run
    obtain ⟨rfl, stands', step⟩ := SelectiveProof.tick_spec s rfl call
    have wrote := written_some look rfl rfl kept
    exact ⟨.selective s.kind record wrote.record (CardProof.expected_spec expected) step plain,
      .recovery wrote step.moved.flow stands'⟩
  | nscc kind record control =>
    unfold scalar.host.pair.tick at run
    rw [kind] at run
    dsimp only at run
    obtain ⟨res, expected, run⟩ := bound run
    cases res with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨found, back⟩, look, run⟩ := bound run
    obtain rfl := record_some look record control
    obtain ⟨_, branch, run⟩ := bound run
    obtain ⟨⟨res, g1, r1, ctrl, rows1⟩, call, branch⟩ := bound branch
    cases same branch
    cases res with
    | Err e => simp [uncurry, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok t =>
    simp only [uncurry, bind_ok, ok.injEq, Prod.mk.injEq,
      core.result.Result.Ok.injEq, scalar.qp.Timers.mk.injEq, true_and] at run
    obtain ⟨rfl, rfl, ⟨kept, _⟩, rfl⟩ := run
    obtain ⟨rfl, _, kind', S⟩ := selective_tick_rows call
    have wrote := written_some look rfl rfl kept
    exact ⟨.nscc kind record control (CardProof.expected_spec expected) call wrote, .nscc wrote S.flow kind'⟩
  | hpcc s =>
    obtain ⟨kept, _, _, _, q', stands', step⟩ := HpccProof.tick_spec s run
    have kept := congrArg Prod.fst kept
    refine ⟨.hpcc s.kind kept fun history => ?_, .plain (.hpcc stands') step.moved.flow kept⟩
    obtain ⟨_, _, _, _, q', _, step⟩ := HpccProof.tick_spec (hpcc_anew s (.inr rfl)) run
    exact ⟨q', step⟩
  | swift s =>
    obtain ⟨kept, _, _, q', stands', step, _⟩ := SwiftProof.tick_spec s run
    have kept := congrArg Prod.fst kept
    exact ⟨.swift s.kind kept step, .plain (.swift stands') step.moved.flow kept⟩

/-! ## The timeout of a pair -/

/-- **The timer event `a` is the timeout that the pair `g` has set.** A step of the pair can have set another one since. -/
inductive PairLive (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) (a : Raw) : Prop
  | goBackN {r} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = none) (live : RoceSpec.liveTimeout (RoceProof.senderState g r)
      r.pacing_timer_payload.val a.payload.val a.key.time_ns.val = true)
  | selective {r s} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s) (live : SelectiveProof.Live g r s a)
  | hpcc {q} (kind : g.kind = .Hpcc q) (live : HpccProof.Live g q [] a)
  | swift {q} (kind : g.kind = .Swift q) (live : SwiftSpec.liveTimeout (SwiftProof.senderOf g q) a.key.time_ns.val = true)
      (token : q.pacing_timer_payload = a.payload)

/-- **The timeout of the pair `g`.** The pair sends again what is on its way. `stop` is the end of the run. The pairs of RoCE and of
    HPCC set the next timeout at once, a pair of Swift with its next frame. -/
inductive PairExpires (stop : U64) (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) (a : Raw)
    (new : Renewal) : Prop
  | goBackN {r r' row deadline} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = none) (same : new.selective = sel)
      (timer : new.deadline = some deadline) (step : RoceProof.Expires a g.flow false stop g r row deadline new.tick new.generator r')
  | selective {r s r' s' out priority bound k} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s)
      (record' : recordFor new.selective g.flow = some s') (tick : new.tick = out.tick_ns) (timer : new.deadline = out.timer_ns)
      (step : SelectiveProof.Expires a.target a g.flow priority false stop g r s out new.generator r' s' bound k)
      (plain : controlFor sel g.flow = none)
  | nscc {r s n r' s' n' out priority} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s)
      (control : controlFor sel g.flow = some n)
      (call : scalar.selective.timeout g r s (some n) a.target a g.flow priority stop false =
        ok (.Ok (some out), new.generator, r', s', some n'))
      (write : WrotePair sel new.selective g.flow s' (some n')) (tick : new.tick = out.tick_ns) (timer : new.deadline = out.timer_ns)
  | hpcc {q deadline} (kind : g.kind = .Hpcc q) (same : new.selective = sel) (timer : new.deadline = some deadline)
      (step : ∀ history, ∃ q', HpccProof.Expires a.key.time_ns stop g q history deadline new.tick new.generator q')
  | swift {q q'} (kind : g.kind = .Swift q) (same : new.selective = sel) (timer : new.deadline = none)
      (step : SwiftProof.Expires a.key.time_ns stop g q new.tick new.generator q')

theorem swift_table {q : image.SwiftGenerator} {table : swift.SwiftScaleTable} (bounds : SwiftProof.SenderInv q)
    (run : scaleOf q = ok table) : SwiftProof.ScaleTableMatches q table := by
  unfold scaleOf at run
  obtain ⟨most, mul, run⟩ := bound run
  have value : most.val = q.max_cwnd_packets.val * SwiftSpec.Q16 := by
    have := UScalar.mul_equiv q.max_cwnd_packets swift.SWIFT_Q16
    rw [show UScalar.mul q.max_cwnd_packets swift.SWIFT_Q16 = ok most from mul] at this
    simpa [swift.SWIFT_Q16, SwiftSpec.Q16] using this.2.1
  have top := bounds.max_cwnd_bound
  obtain ⟨table', again, right⟩ := SwiftProof.build_scale_table_refines q.min_cwnd_q16 most q.flow_scale_ns
    (by rw [value]; exact bounds.min_le_max) (by rw [value]; simp only [SwiftSpec.Q16, SwiftSpec.maxCwndPacketsBound] at top ⊢; omega)
  have one : RustSwift.swift.build_scale_table = swift.build_scale_table := by with_unfolding_all rfl
  rw [one] at again
  cases same (again.symm.trans run)
  unfold SwiftProof.ScaleTableMatches
  rw [← value]
  exact right

theorem plain_none {flow : event.FlowId} (none' : plain sel flow) : recordFor sel flow = none := by
  obtain ⟨_, look⟩ := none'.absent
  exact recordFor_none look

/-- **A timer event of a pair is its timeout, or it changes nothing.** -/
theorem PairStands.expires {net : image.SimulationImage} {position : Usize} {a : Raw} {out : Option Renewal} (stands : PairStands sel g)
    (step : anyQp net g.flow sel position g a out) :
    match out with
    | none => ¬PairLive sel g a
    | some new => PairLive sel g a ∧ PairExpires net.stop_time_ns sel g a new ∧ Left g.flow sel new := by
  rcases step with ⟨none', r, kind, step⟩ | ⟨r, ⟨s, ctrl⟩, back, kind, found, step⟩ | ⟨q, kind, step⟩ | ⟨q, kind, step⟩
  · have record := plain_none none'
    cases stands with
    | goBackN _ s =>
      rename_i r0 _
      obtain rfl : r = r0 := by simpa using kind.symm.trans s.kind
      have test := RoceProof.live_timeout_spec g r a
      cases out with
      | none =>
        intro live
        cases live with
        | goBackN kind' _ live =>
          cases kind.symm.trans kind'
          rw [live] at test
          cases same (test.symm.trans step)
        | selective _ record' => cases record.symm.trans record'
        | hpcc kind' => cases kind.symm.trans kind'
        | swift kind' => cases kind.symm.trans kind'
      | some new =>
        obtain ⟨on, row, ctrl, deadline, r1, phase, run, kept, timer⟩ := step
        obtain ⟨stands', step⟩ := RoceProof.timeout_spec s on phase run
        exact ⟨.goBackN kind record (same (test.symm.trans on)), .goBackN kind record kept timer step,
          .plain (.goBackN (by rw [kept, step.moved.flow]; exact record) stands') step.moved.flow kept⟩
    | selective record' | nscc _ record' => cases record.symm.trans record'
    | hpcc s => cases kind.symm.trans s.kind
    | swift s => cases kind.symm.trans s.kind
  · have record := recordFor_some found
    have control := controlFor_some found
    cases out with
    | none =>
      intro live
      cases live with
      | goBackN _ record' => cases record.symm.trans record'
      | selective kind' record' live =>
        cases kind.symm.trans kind'
        cases record.symm.trans record'
        change roce_selective.live_selective_timeout r s a.payload a.key.time_ns = ok false at step
        rw [SelectiveProof.live_selective_timeout_refines (g := g)] at step
        simp [live.1, live.2] at step
      | hpcc kind' => cases kind.symm.trans kind'
      | swift kind' => cases kind.symm.trans kind'
    | some new =>
    obtain ⟨on, cls, res, r1, s1, c1, _, run, kept, tick, timer⟩ := step
    dsimp only at run on
    have live : SelectiveProof.Live g r s a := by
      rw [SelectiveProof.live_selective_timeout_refines (g := g)] at on
      simpa [SelectiveProof.Live] using on
    refine ⟨.selective kind record live, ?_⟩
    cases stands with
    | goBackN record' => cases record.symm.trans record'
    | selective record' plain st =>
      cases kind.symm.trans st.kind
      cases record.symm.trans record'
      cases control.symm.trans plain
      obtain ⟨rfl, _, stands', bound, k, step⟩ := SelectiveProof.timeout_spec st run
      have wrote := written_some found step.reacts.moved.selective.1 rfl kept.symm
      exact ⟨.selective kind record wrote.record tick timer step plain, .recovery wrote step.reacts.moved.flow stands'⟩
    | nscc kind' record' control' =>
      cases control.symm.trans control'
      obtain ⟨shape, kin, _, kind1, S, _⟩ := selective_timeout_rows on run
      obtain ⟨n1, rfl⟩ := Option.isSome_iff_exists.mp shape
      have wrote := written_some (c' := some n1) found kin.flow rfl kept.symm
      exact ⟨.nscc kind record control run wrote tick timer, .nscc wrote S.flow kind1⟩
    | hpcc s => cases kind.symm.trans s.kind
    | swift s => cases kind.symm.trans s.kind
  · cases stands with
    | goBackN _ s => cases kind.symm.trans s.kind
    | selective _ _ s => cases kind.symm.trans s.kind
    | nscc kind' => cases kind.symm.trans kind'
    | hpcc s =>
      rename_i q0
      obtain rfl : q = q0 := by simpa using kind.symm.trans s.kind
      obtain ⟨b, test, exact'⟩ := HpccProof.live_timeout_spec g q [] a
      cases out with
      | none =>
        intro live
        cases live with
        | goBackN kind' => cases kind.symm.trans kind'
        | selective kind' => cases kind.symm.trans kind'
        | hpcc kind' live =>
          cases kind.symm.trans kind'
          rw [exact'.mpr live] at test
          cases same (test.symm.trans step)
        | swift kind' => cases kind.symm.trans kind'
      | some new =>
        obtain ⟨on, deadline, q1, run, kept, timer⟩ := step
        obtain ⟨live, stands', step⟩ := HpccProof.timeout_spec s on run
        refine ⟨.hpcc kind live, .hpcc kind kept timer fun history => ?_, .plain (.hpcc stands') step.moved.flow kept⟩
        exact ⟨q1, (HpccProof.timeout_spec (hpcc_anew s (.inr rfl)) on run).2.2⟩
    | swift s => cases kind.symm.trans s.kind
  · cases stands with
    | goBackN _ s => cases kind.symm.trans s.kind
    | selective _ _ s => cases kind.symm.trans s.kind
    | nscc kind' => cases kind.symm.trans kind'
    | hpcc s => cases kind.symm.trans s.kind
    | swift s =>
      rename_i q0
      obtain rfl : q = q0 := by simpa using kind.symm.trans s.kind
      have test : swift.live_timeout q a.key.time_ns = _ := SwiftProof.live_timeout_spec g q a.key.time_ns
      cases out with
      | none =>
        intro live
        cases live with
        | goBackN kind' => cases kind.symm.trans kind'
        | selective kind' => cases kind.symm.trans kind'
        | hpcc kind' => cases kind.symm.trans kind'
        | swift kind' live token =>
          cases kind.symm.trans kind'
          rw [live] at test
          exact step ⟨test, token⟩
      | some new =>
        obtain ⟨⟨on, token⟩, q1, run, kept, timer⟩ := step
        obtain ⟨stands', step⟩ := SwiftProof.timeout_spec s run
        exact ⟨.swift kind (same (test.symm.trans on)) token, .swift kind kept timer step, .plain (.swift stands') step.moved.flow kept⟩

/-! ## A reply at a pair -/

/-- The bytes that the reply acknowledges are whole packets of the sender. -/
def OnEdge (g : image.FlowGeneratorState) (packet : image.PacketDescriptor) : Prop :=
  ∀ n, edgeOf packet = some n → ∀ size total, grid g = some (size, total) → Edge size total n

/-- **The reply `packet` at the pair `g`.** Its header says how much has arrived, and it can report a loss or a CE mark. An HPCC
    reply brings the telemetry `hops` of the path, which the sender compares with the one that its host has kept, and the host then
    keeps the new one. `ended` has the last acknowledgment if this reply ends the flow. -/
inductive PairAnswers (net : image.SimulationImage) (packet : image.PacketDescriptor) (hops : Option Hops)
    (sel : Option roce_selective.HostSelectiveRoceState) (link : Option image.HostPfcState) (g : image.FlowGeneratorState) (a : Raw)
    (o : Reaction) : Prop
  | goBackN {header nack r r' n k} {timers : scalar.qp.Timers} (said : Says packet.kind header nack) (kind : g.kind = .Roce r)
      (record : recordFor sel g.flow = none) (count : n.val = g.feedback.arrivals.val + 1)
      (step : RoceProof.Replies a.target a packet.flow header nack false net.stop_time_ns (RoceProof.note g n) r timers none
        o.generator r' k)
      (same : o.selective = sel) (kept : o.link = link) (tick : o.tick = timers.tick_ns) (deadline : o.deadline = timers.timer_ns)
      (superseded : o.superseded = timers.superseded_ns) (token : o.token = r.pacing_timer_payload)
      (ended : o.ended = pairEnded r.snd_una r'.snd_una r'.pacer.total_bytes
        (header.acknowledgment, header.echoed_sent_time_ns, core.convert.num.FromU64U32.from header.acknowledged_bytes))
  | ack {header flow r s r' s' n k} {out : scalar.selective.SelectiveFeedbackResult} (said : packet.kind = .RoceSelectiveAck header)
      (route : scalar.image_flow net packet.flow = ok (.Ok flow)) (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s)
      (count : n.val = g.feedback.arrivals.val + 1)
      (step : SelectiveProof.Acks a.target a packet.flow header flow.priority true false net.stop_time_ns (RoceProof.note g n) r s out
        o.generator r' s' k)
      (record' : recordFor o.selective g.flow = some s') (kept : o.link = link) (tick : o.tick = out.timers.tick_ns)
      (deadline : o.deadline = out.timers.timer_ns) (superseded : o.superseded = out.timers.superseded_ns)
      (token : o.token = r.pacing_timer_payload) (ended : o.ended = out.completed_stage)
      (plain : controlFor sel g.flow = none)
  | nack {header flow r s r' s' n k} {out : scalar.selective.SelectiveFeedbackResult} (said : packet.kind = .RoceSelectiveNack header)
      (route : scalar.image_flow net packet.flow = ok (.Ok flow)) (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s)
      (count : n.val = g.feedback.arrivals.val + 1)
      (step : SelectiveProof.Nacks a.target a packet.flow header flow.priority false net.stop_time_ns (RoceProof.note g n) r s out
        o.generator r' s' k)
      (record' : recordFor o.selective g.flow = some s') (kept : o.link = link) (tick : o.tick = out.timers.tick_ns)
      (deadline : o.deadline = out.timers.timer_ns) (superseded : o.superseded = out.timers.superseded_ns)
      (token : o.token = r.pacing_timer_payload) (ended : o.ended = none)
      (plain : controlFor sel g.flow = none)
  | nscc {said : SelectiveSaid} {flow r s n r' s' n'} {out : scalar.selective.SelectiveFeedbackResult}
      (spoken : packet.kind = said.kind) (route : scalar.image_flow net packet.flow = ok (.Ok flow))
      (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s) (control : controlFor sel g.flow = some n)
      (call : said.feedback g r s (some n) a.target a packet flow.priority net.stop_time_ns false =
        ok (.Ok out, o.generator, r', s', some n'))
      (write : WrotePair sel o.selective g.flow s' (some n')) (kept : o.link = link) (tick : o.tick = out.timers.tick_ns)
      (deadline : o.deadline = out.timers.timer_ns) (superseded : o.superseded = out.timers.superseded_ns)
      (token : o.token = r.pacing_timer_payload) (ended : o.ended = out.completed_stage)
  | hpcc {header nack flow record links q q' n old new samples} {timers : scalar.hpcc.FeedbackTimers}
      (said : HpccSays packet.kind header nack) (brought : hops = some record)
      (route : scalar.image_flow net packet.flow = ok (.Ok flow))
      (wires : scalar.host.switch_links net (alloc.vec.Vec.deref flow.route) = ok (.Ok links)) (kind : g.kind = .Hpcc q)
      (count : n.val = g.feedback.arrivals.val + 1)
      (step : HpccProof.Replies a.key.time_ns net.stop_time_ns header nack (alloc.vec.Vec.deref links) (alloc.vec.Vec.deref record)
        (RoceProof.note g n) q old.val timers o.generator q' new.val samples)
      (same : o.selective = sel) (kept : Remembers link packet.flow old new o.link) (tick : o.tick = timers.tick_ns)
      (deadline : o.deadline = timers.timer_ns) (superseded : o.superseded = timers.superseded_ns)
      (token : o.token = q.pacing_timer_payload) (ended : o.ended = hpccEnded header q.snd_una q')
      (room : q.snd_una.val < q'.pacer.total_bytes.val → q'.pacer.total_bytes.val ≤ q'.snd_una.val → o.ended ≠ none)
  | swift {said header q q'} {out : scalar.swift.FeedbackOut} (word : Into.SwiftSays packet.kind said header) (kind : g.kind = .Swift q)
      (step : SwiftProof.Replies a.target a packet said header net.stop_time_ns false g q out o.generator q')
      (same : o.selective = sel) (kept : o.link = link) (tick : o.tick = out.tick_ns) (deadline : o.deadline = out.new_rto_ns)
      (superseded : o.superseded = out.superseded_rto_ns) (token : o.token = q.pacing_timer_payload) (ended : o.ended = none)

/-- **A reply at a pair is a reply of its specification.** -/
theorem PairStands.answers {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {link : Option image.HostPfcState} {position : Usize} {a : Raw} {o : Reaction} (stands : PairStands sel g) (own : g.flow = packet.flow)
    (edge : OnEdge g packet)
    (step : roceHears net packet hops sel link position g a o ∨ selectiveHears net packet hops sel link position g a o ∨
      hpccHears net packet hops sel link position g a o ∨ swiftHears net packet hops sel link position g a o) :
    PairAnswers net packet hops sel link g a o ∧ Left g.flow sel o.toRenewal := by
  rcases step with step | step | step | step
  · obtain ⟨header, nack, r, g0, timers, una, g1, r1, said, ⟨back, bare⟩, kind, note, run, rfl⟩ := step
    have record : recordFor sel g.flow = none := by rw [own]; exact recordFor_none bare
    cases stands with
    | goBackN _ s =>
      rename_i r0 _
      obtain rfl : r = r0 := by simpa using kind.symm.trans s.kind
      obtain ⟨n, rfl, count⟩ := RoceProof.note_spec note
      have mark : LeanGuard.Days.Roce.boundary (RoceProof.senderConfig r) header.acknowledgment.val = true := by
        have at' := edge header.acknowledgment.val (by unfold edgeOf; rw [said]; cases nack <;> rfl) _ _ (by unfold grid; rw [kind])
        unfold LeanGuard.Days.Roce.boundary
        rw [Bool.or_eq_true]
        exact at'.symm.imp (fun e => decide_eq_true e) (fun e => decide_eq_true e)
      obtain ⟨before, stands', k, step⟩ := RoceProof.feedback_spec (s.noted n) mark run
      have flow : g1.flow = g.flow := step.moved.flow
      refine ⟨.goBackN said kind record count step rfl rfl rfl rfl rfl step.moved.token (by rw [before]), .plain ?_ flow rfl⟩
      exact .goBackN (by dsimp only; rw [flow]; exact record) stands'
    | selective record' | nscc _ record' => cases record.symm.trans record'
    | hpcc s => cases kind.symm.trans s.kind
    | swift s => cases kind.symm.trans s.kind
  · obtain ⟨said, flow, r, ⟨s, ctrl⟩, back, res, g1, r1, s1, c1, spoken, route, kind, find, run, rfl⟩ := step
    rw [← own] at find
    dsimp only at run
    have record := recordFor_some find
    have control := controlFor_some find
    cases stands with
    | goBackN record' => cases record.symm.trans record'
    | selective record' plain st =>
      cases kind.symm.trans st.kind
      cases record.symm.trans record'
      cases control.symm.trans plain
      cases said with
      | ack header =>
        obtain ⟨rfl, n, count, stands', k, step⟩ := SelectiveProof.ack_spec st spoken run
        have wrote := found_before find step.reacts.moved.selective.1 (c' := none) rfl
        exact ⟨.ack spoken route kind record count step wrote.record rfl rfl rfl rfl step.reacts.moved.token rfl plain,
          .recovery wrote step.reacts.moved.flow stands'⟩
      | nack header =>
        obtain ⟨rfl, n, count, stands', k, step⟩ := SelectiveProof.nack_spec st run
        have wrote := found_before find step.reacts.moved.selective.1 (c' := none) rfl
        exact ⟨.nack spoken route kind record count step wrote.record rfl rfl rfl rfl step.reacts.moved.token step.stage plain,
          .recovery wrote step.reacts.moved.flow stands'⟩
      | nsccAck header =>
        simp only [SelectiveSaid.kind] at spoken
        simp only [SelectiveSaid.feedback, scalar.selective.feedback_ack, spoken] at run
        obtain ⟨⟨status, _⟩, _, run⟩ := bound run
        cases status with
        | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        cases same run
    | nscc _ _ control' =>
      cases control.symm.trans control'
      obtain ⟨_, shape, fed⟩ := SelectiveSaid.parts spoken run
      obtain ⟨n1, rfl⟩ := Option.isSome_iff_exists.mp shape
      have wrote := found_before find fed.steps.flow (c' := some n1) rfl
      exact ⟨.nscc spoken route kind record control run wrote rfl rfl rfl rfl fed.steps.token rfl,
        .nscc wrote fed.settles.flow fed.kind⟩
    | hpcc s => cases kind.symm.trans s.kind
    | swift s => cases kind.symm.trans s.kind
  · obtain ⟨header, nack, record, flow, links, q, g0, old, back, timers, g1, q1, new, said, brought, route, wires, kind, note, find, run,
      room, rfl⟩ := step
    cases stands with
    | goBackN _ s => cases kind.symm.trans s.kind
    | selective _ _ s => cases kind.symm.trans s.kind
    | nscc kind' => cases kind.symm.trans kind'
    | hpcc s =>
      rename_i q0
      obtain rfl : q = q0 := by simpa using kind.symm.trans s.kind
      obtain ⟨n, rfl, count⟩ := RoceProof.note_spec note
      have noted : HpccProof.Stands old.val.length (RoceProof.note g n) q old.val :=
        have s := hpcc_anew s (n := old.val.length) (new := old.val) (.inr rfl)
        ⟨s.kind, s.flow, s.valid, s.kept, s.outstanding, s.unacknowledged⟩
      obtain ⟨samples, m, stands', _, step⟩ := HpccProof.feedback_spec noted run
      rw [step.una] at room
      exact ⟨.hpcc said brought route wires kind count step rfl (remembered find) rfl rfl rfl step.moved.token (by rw [step.una]) (by
        dsimp only; rw [step.una]; exact room), .plain (.hpcc (hpcc_anew stands' (.inl rfl))) step.moved.flow rfl⟩
    | swift s => cases kind.symm.trans s.kind
  · obtain ⟨said, header, q, table, res, g1, q1, word, kind, scale, run, rfl⟩ := step
    cases stands with
    | goBackN _ s => cases kind.symm.trans s.kind
    | selective _ _ s => cases kind.symm.trans s.kind
    | nscc kind' => cases kind.symm.trans kind'
    | hpcc s => cases kind.symm.trans s.kind
    | swift s =>
      rename_i q0
      obtain rfl : q = q0 := by simpa using kind.symm.trans s.kind
      obtain ⟨stands', step⟩ := SwiftProof.feedback_spec s (swift_table s.bounds scale) run
      exact ⟨.swift word kind step rfl rfl rfl rfl rfl rfl rfl, .plain (.swift stands') step.moved.flow rfl⟩

end DispatchProof.OnSpec
