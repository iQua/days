import Proof.Dispatch.OnSpec.PairStands
import Proof.Dispatch.PairFrame
import Proof.Dispatch.TimeoutArm
import Proof.Dispatch.PairTick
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

/-- **After the step of the pair of `flow`**: the pair stands, and the records of the other flows are as before. -/
structure Left (flow : event.FlowId) (sel : Option roce_selective.HostSelectiveRoceState) (new : Renewal) : Prop where
  stands : PairStands new.selective new.generator
  own : new.generator.flow = flow
  others : ∀ f, f ≠ flow → recordFor new.selective f = recordFor sel f

/-- Go-back-N, HPCC and Swift write no record. -/
theorem Left.plain {flow : event.FlowId} {new : Renewal} (stands : PairStands new.selective new.generator) (own : new.generator.flow = flow)
    (same : new.selective = sel) : Left flow sel new := ⟨stands, own, fun _ _ => by rw [same]⟩

theorem record_none {flow : event.FlowId} {o back} (found : scalar.selective.find_sender_mut sel flow = ok (o, back))
    (record : recordFor sel flow = none) : o = none := by
  cases o with
  | none => rfl
  | some s => cases (recordFor_some found).symm.trans record

theorem record_some {flow : event.FlowId} {s o back} (found : scalar.selective.find_sender_mut sel flow = ok (o, back))
    (record : recordFor sel flow = some s) : o = some s := by
  cases o with
  | none => cases (recordFor_none found).symm.trans record
  | some s' => exact (recordFor_some found).symm.trans record

/-- What the engine writes back for a pair without a record. -/
theorem written_none {flow : event.FlowId} {back} (found : scalar.selective.find_sender_mut sel flow = ok (none, back)) : back none = sel := by
  unfold scalar.selective.find_sender_mut at found
  cases sel with
  | none => cases same found; rfl
  | some state =>
    dsimp only at found
    obtain ⟨o, _, found⟩ := bound found
    cases o with
    | none => cases same found; rfl
    | some position => obtain ⟨_, _, found⟩ := bound found; cases same found

/-- The new record is the record of the flow. -/
theorem written_some {flow : event.FlowId} {s s' : roce_selective.RoceSelectiveSenderState} {back}
    (found : scalar.selective.find_sender_mut sel flow = ok (some s, back)) (same : s'.flow = s.flow) :
    recordFor (back (some s')) flow = some s' ∧ ∀ f, f ≠ flow → recordFor (back (some s')) f = recordFor sel f := by
  obtain ⟨_, _, _, again⟩ := found_before found same
  exact ⟨recordFor_some again, fun f away => records_kept found same away⟩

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
  | hpcc {q} (kind : g.kind = .Hpcc q) (same : o.new.selective = sel) (step : ∀ history, ∃ q' ends packet wire,
      HpccProof.Frames c link g q history next sourced o.frame o.new.generator q' o.next o.sourced ends packet wire)
  | swift {q q' ends packet} (kind : g.kind = .Swift q) (same : o.new.selective = sel)
      (step : SwiftProof.Frames c link g q next sourced o.frame o.new.generator q' o.next o.sourced ends packet)

/-- **The turn of a pair is the frame of its specification.** -/
theorem PairStands.frames {c : scalar.host.pair.Context} {link : image.LinkDescriptor} {next sourced : U64} {o : Shipment}
    (stands : PairStands sel g) (waits : scalar.card.waits g = ok true) (own : c.flow = g.flow)
    (step : HostArm.Frames c link sel next sourced g o) :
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
    obtain ⟨rfl, rfl, kept, rfl, rfl, rfl⟩ := e
    obtain ⟨stands', ends, packet, step⟩ := RoceProof.frame_spec s chosen call
    have kept : o.new.selective = sel := kept.symm.trans (written_none look)
    have flow : o.new.generator.flow = g.flow := step.moved.flow
    exact ⟨.goBackN s.kind record kept step, .plain (.goBackN (by rw [kept, flow]; exact record) stands') flow kept⟩
  | selective record s =>
    rename_i r state
    have chosen : (SelectiveProof.selectiveSenderState g r state).pacer = .waiting := by simpa [s.waits] using waits
    unfold scalar.host.pair.frame at run
    rw [s.kind] at run
    dsimp only at run
    obtain ⟨⟨found, back⟩, look, run⟩ := bound run
    rw [show (untraced c).flow = g.flow from own] at look
    obtain rfl := record_some look record
    obtain ⟨⟨res, g1, r1, s1, next1, sourced1, rows1⟩, call, run⟩ := bound run
    have e := same run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, kept, rfl, rfl, rfl⟩ := e
    obtain ⟨stands', ends, packet, step⟩ := SelectiveProof.frame_spec s chosen rfl call
    have flow : o.new.generator.flow = g.flow := step.moved.flow
    obtain ⟨mine, others⟩ := written_some look step.moved.selective.1
    rw [kept] at mine others
    exact ⟨.selective s.kind record mine step, .selective (by rw [flow]; exact mine) stands', flow, others⟩
  | hpcc s =>
    rename_i q
    have chosen : ∀ history, (HpccProof.senderOf g q history).pacer = .waiting := fun history => by
      have : (HpccProof.senderOf g q []).pacer = .waiting := by simpa [s.waits] using waits
      exact this
    obtain ⟨kept, _, q', _, _, _, stands', step⟩ := HpccProof.frame_spec s (chosen []) run
    refine ⟨.hpcc s.kind kept fun history => ?_, .plain (.hpcc stands') step.moved.flow kept⟩
    obtain ⟨_, _, q', ends, packet, wire, _, step⟩ := HpccProof.frame_spec (hpcc_anew s (.inr rfl)) (chosen history) run
    exact ⟨q', ends, packet, wire, step⟩
  | swift s =>
    rename_i q
    have chosen : (SwiftProof.senderOf g q).pacer = .waiting := by simpa [s.waits] using waits
    obtain ⟨kept, q', ends, packet, stands', step, _⟩ := SwiftProof.frame_spec s chosen run
    exact ⟨.swift s.kind kept step, .plain (.swift stands') step.moved.flow kept⟩

/-! ## The tick of a pair -/

/-- **The tick of the pair `g`.** It is due now and names the pair. The pair decides again what it does next. -/
inductive PairTicks (c : scalar.host.pair.Context) (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState)
    (new : Renewal) : Prop
  | goBackN {r r' rows} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = none) (same : new.selective = sel)
      (due : CardProof.Due c g r.pacer_armed r.pacing_timer_payload) (step : RoceProof.Ticks c g r new.tick new.generator r' rows)
  | selective {r s r' rows} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s) (record' : recordFor new.selective g.flow = some s)
      (due : CardProof.Due c g r.pacer_armed r.pacing_timer_payload) (step : SelectiveProof.Ticks c g r s new.tick new.generator r' rows)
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
    obtain ⟨⟨res, g1, r1, rows1⟩, call, run⟩ := bound run
    have e := same run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, kept, rfl⟩ := e
    obtain ⟨stands', step⟩ := RoceProof.tick_spec s call
    have kept : new.selective = sel := kept.symm.trans (written_none look)
    have flow : new.generator.flow = g.flow := step.moved.flow
    exact ⟨.goBackN s.kind record kept (CardProof.expected_spec expected) step,
      .plain (.goBackN (by rw [kept, flow]; exact record) stands') flow kept⟩
  | selective record s =>
    unfold scalar.host.pair.tick at run
    rw [s.kind] at run
    dsimp only at run
    obtain ⟨res, expected, run⟩ := bound run
    cases res with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨found, back⟩, look, run⟩ := bound run
    obtain rfl := record_some look record
    obtain ⟨⟨res, g1, r1, rows1⟩, call, run⟩ := bound run
    have e := same run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, kept, rfl⟩ := e
    obtain ⟨stands', step⟩ := SelectiveProof.tick_spec s rfl call
    have flow : new.generator.flow = g.flow := step.moved.flow
    obtain ⟨mine, others⟩ := written_some look (rfl : _ = _)
    rw [kept] at mine others
    exact ⟨.selective s.kind record mine (CardProof.expected_spec expected) step, .selective (by rw [flow]; exact mine) stands', flow, others⟩
  | hpcc s =>
    obtain ⟨kept, _, q', stands', step⟩ := HpccProof.tick_spec s run
    refine ⟨.hpcc s.kind kept fun history => ?_, .plain (.hpcc stands') step.moved.flow kept⟩
    obtain ⟨_, _, q', _, step⟩ := HpccProof.tick_spec (hpcc_anew s (.inr rfl)) run
    exact ⟨q', step⟩
  | swift s =>
    obtain ⟨kept, q', stands', step, _⟩ := SwiftProof.tick_spec s run
    exact ⟨.swift s.kind kept step, .plain (.swift stands') step.moved.flow kept⟩

end DispatchProof.OnSpec
