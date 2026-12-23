import Proof.Dispatch.ArrivalLaws
import Proof.Dispatch.RoceTimeout
import Proof.Dispatch.PairTick
import Proof.Dispatch.HostMoves
import Proof.Roce.Resume
import Proof.Pfc.Advance
import Proof.Roce.HostTick
import Proof.Roce.Failure
import Proof.Roce.Refusal
import Proof.Roce.Movement
import Proof.Roce.Held
import Proof.Roce.Validated

/-! # What the specification of Go-back-N asks of a sender, in the whole run

The theorems about an acknowledgment, a timeout and a pacing tick need a sender in a good state: `Good`. The validator
gives it for the first state, and each shipped call that writes a Go-back-N sender keeps it. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm RoceProof
open PfcControl.Grid (senderConfig senderState status)

/-- **A Go-back-N sender in a good state.** `Ready` is about its controller, and `Sequence` orders its byte counters. -/
structure Good (g : image.FlowGeneratorState) (r : image.RoceGenerator) : Prop where
  ready : Ready r
  sequence : Sequence g r
  floor : floorOk g r
  period : 0 < r.pacer.pacing_interval_ns.val

/-- **The checks of the validator give the first good state.** -/
theorem Good.start {g : image.FlowGeneratorState} {r : image.RoceGenerator} (mode : validate.qp.mode r = ok (.Ok ()))
    (config : r.controller.config.validate = ok (.Ok ())) (control : r.controller.validate_state = ok (.Ok ()))
    (state : validate.qp.state g r = ok (.Ok ())) : Good g r :=
  have fine := state_refines g r state
  ⟨controller_ready r mode config control, fine.cursor, fine.floor_ok, fine.period⟩

/-- The order of the byte counters, on the state of the specification. -/
structure Ordered (c : LeanGuard.Days.Roce.SenderConfig) (s : LeanGuard.Days.Roce.SenderState) : Prop where
  mtu : 0 < c.mtuBytes
  una : s.sndUna ≤ s.nextPsn
  high : s.nextPsn ≤ s.bytesEmitted
  total : s.bytesEmitted ≤ c.totalBytes
  count : s.bytesEmitted = RoceSpec.prefixBytes c.mtuBytes c.totalBytes s.packetsEmitted

theorem Ordered.sequence {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    (h : Ordered (senderConfig r) (senderState g r)) : Sequence g r := ⟨h.mtu, h.una, h.high, h.total, h.count⟩

theorem ordered {g : image.FlowGeneratorState} {r : image.RoceGenerator} (h : Sequence g r) :
    Ordered (senderConfig r) (senderState g r) := ⟨h.mtu, h.una, h.high, h.total, h.count⟩

section
variable {c : LeanGuard.Days.Roce.SenderConfig} {s t : LeanGuard.Days.Roce.SenderState}

theorem Ordered.same (h : Ordered c s) (eq : SameData s t) : Ordered c t := by
  refine ⟨h.mtu, ?_, ?_, ?_, ?_⟩ <;> simp only [eq.una, eq.cursor, eq.high, eq.count]
  exacts [h.una, h.high, h.total, h.count]

theorem Ordered.acked (h : Ordered c s) {ack : Nat} (bound : ack ≤ s.bytesEmitted) (n : Nat) (nack : Bool) :
    Ordered c (ackState c n ack nack s) := by
  have una := h.una
  have high := h.high
  rw [ackState]
  split
  · unfold afterAck LeanGuard.Days.Roce.withDeadline
    refine ⟨h.mtu, ?_, ?_, h.total, h.count⟩ <;> dsimp only <;> split <;> omega
  · exact h

theorem Ordered.lost (h : Ordered c s) (n : Nat) : Ordered c (expiredState c n s) :=
  ⟨h.mtu, le_rfl, h.una.trans h.high, h.total, h.count⟩
end

/-- **The part of a feedback, a timeout or a restart that all share**: the sender is settled and stored. -/
theorem finished {action : scalar.pfc.Response} {a : Raw} {cls : U8} {tracked parked : Option Usize}
    {j t : image.FlowGeneratorState} {r : image.RoceGenerator} {row : Option mechanism_trace.MechanismTransitionRecord}
    (run : action.finish a cls tracked j r none = ok ((parked, row), t)) (order : r.snd_una.val ≤ j.bytes_emitted.val)
    (maximum : variableOk r) : t.kind = .Roce r ∧ t.flow = j.flow ∧ senderState t r = responseView j r := by
  obtain ⟨t', _, _, run', fields, _, settled, _⟩ := PfcControl.Host.response_refines action a cls tracked j r none order maximum
  have eq := same (run.symm.trans run')
  simp only [Prod.mk.injEq] at eq
  obtain ⟨_, rfl⟩ := eq
  exact ⟨by rw [fields], by rw [fields], settled⟩

/-- The answer to the link settles and stores the sender. -/
theorem responded {pfc pfc' : Option image.HostPfcState} {a : Raw} {cls : U8} {action : scalar.pfc.Response} {position : Usize}
    {j t : image.FlowGeneratorState} {r : image.RoceGenerator}
    (run : scalar.host.link_respond pfc a cls action position j r none = ok (none, pfc', t))
    (order : r.snd_una.val ≤ j.bytes_emitted.val) (maximum : variableOk r) :
    t.kind = .Roce r ∧ t.flow = j.flow ∧ senderState t r = responseView j r := by
  unfold scalar.host.link_respond at run
  cases pfc with
  | none =>
    obtain ⟨⟨o, g1, s⟩, one, run⟩ := bound run
    cases same run
    unfold scalar.pfc.host.respond at one
    obtain ⟨_, _, one⟩ := bound one
    obtain ⟨⟨⟨_, _⟩, _⟩, finish, one⟩ := bound one
    obtain ⟨_, _, one⟩ := bound one
    cases same one
    exact finished finish order maximum
  | some link =>
    obtain ⟨⟨o, g1, s⟩, one, run⟩ := bound run
    cases same run
    unfold scalar.pfc.host.respond at one
    obtain ⟨_, _, one⟩ := bound one
    obtain ⟨⟨⟨_, _⟩, _⟩, finish, one⟩ := bound one
    obtain ⟨_, _, one⟩ := bound one
    cases same one
    exact finished finish order maximum

/-- **The positions of a sender are packet boundaries.** The invariant of the run says so for each sender without a selective
    record. -/
theorem Good.prefix {g : image.FlowGeneratorState} {r : image.RoceGenerator} (good : Good g r) (kind : g.kind = .Roce r)
    {sel : Option roce_selective.HostSelectiveRoceState} (bare : Bare sel g.flow) (counted : Counted sel g) :
    Prefix (senderConfig r) (senderState g r) := by
  unfold Counted at counted
  rw [kind] at counted
  obtain ⟨back, none'⟩ := bare
  obtain ⟨_, una, next, _⟩ := counted.1 back none'
  have edge : ∀ {n}, Edge r.pacer.mtu_bytes.val r.pacer.total_bytes.val n → LeanGuard.Days.Roce.boundary (senderConfig r) n = true := by
    intro n h
    unfold LeanGuard.Days.Roce.boundary
    rw [Bool.or_eq_true]
    exact h.symm.imp (fun e => decide_eq_true e) (fun e => decide_eq_true e)
  have s := good.sequence
  refine ⟨s.mtu, s.una, s.high, s.total, edge una, edge next, edge ?_, s.count⟩
  have count := s.count
  unfold RoceSpec.prefixBytes at count
  rcases min_choice ((senderState g r).packetsEmitted * r.pacer.mtu_bytes.val) r.pacer.total_bytes.val with h | h
  · refine .inr ?_
    rw [show (senderState g r).bytesEmitted = _ from count.trans h, Nat.mul_mod_left]
  · exact .inl (count.trans h)

/-! ## An acknowledgment or a NACK -/

/-- The packet names only the flow of an error. -/
theorem renewed {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {p p' : image.PacketDescriptor}
    {ack now stop : U64} {nack : Bool} {v} (run : renew g r p ack nack now stop = ok (.Ok v, g', r')) :
    renew g r p' ack nack now stop = ok (.Ok v, g', r') := by
  unfold renew at run ⊢
  split at run <;> rename_i on
  · rw [ite_eq_left on]
    obtain ⟨old, first, run⟩ := bound run
    simp only [first, bind_ok]
    split at run <;> rename_i more
    · rw [ite_eq_left more]
      cases sum : U64.checked_add now r.rto_ns <;> simp_all [lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rw [ite_eq_right more]; exact run
  · rw [ite_eq_right on]; exact run

/-- A feedback that the shipped code accepts fits in the machine words. -/
theorem accepted {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {node : event.NodeId} {a : Raw}
    {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool} {stop : U64} {v}
    (run : scalar.qp.feedback g r node a packet header nack stop false = ok (.Ok v, g', r')) (good : Good g r) :
    header.acknowledgment.val ≤ g.bytes_emitted.val ∧ feedbackFits g r header nack a.key.time_ns := by
  obtain ⟨x, c, prior⟩ := prior_refines r a.key.time_ns good.ready
  have call := prior.run
  unfold PrefixCall PfcControl.HostRole.frozen at call
  have inner : ∃ w g1 r1, scalar.qp.acknowledge g (controlled r c) packet header.acknowledgment nack a.key.time_ns stop =
      ok (.Ok w, g1, r1) := by
    unfold scalar.qp.feedback at run
    obtain ⟨⟨o, before⟩, first, run⟩ := bound run
    have : before = c := by
      rcases call with ⟨mat, _⟩ | mat <;>
        simp [ge_iff_le, UScalar.le_equiv, mat] at first <;> exact first.2.symm
    subst this
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨o, g1, r1⟩, ack, run⟩ := bound run
    cases o with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok w => exact ⟨w, g1, r1, ack⟩
  obtain ⟨w, g1, r1, ack⟩ := inner
  have bound : header.acknowledgment.val ≤ g.bytes_emitted.val := by
    by_contra over
    rw [acknowledge_cases, ite_eq_left (Nat.not_le.mp over)] at ack
    simp at ack
  refine ⟨bound, ?_⟩
  by_contra bad
  obtain ⟨_, err⟩ := acknowledge_error g (controlled r c) { packet with flow := g.flow } header nack a.key.time_ns stop
    good.floor.coherent good.period rfl bound bad
  rw [acknowledge_cases, ite_eq_right (Nat.not_lt.mpr bound)] at ack err
  split at ack
  · rename_i fresh
    rw [ite_eq_left fresh] at err
    simp [renewed ack] at err
  · rename_i stale
    rw [ite_eq_right stale] at err
    simp at err

/-- **An acknowledgment or a NACK is a step of the RoCE specification**, and the sender stays in a good state. `Acted` is the
    step of its rate controller, `Reacted` the step of the pair, and `Response` its answer to the link. -/
def AckedOnSpec (stop : U64) (cls : U8) (header : image.RoceAckHeader) (nack : Bool)
    (pfc : Option image.HostPfcState) (position : Usize) (g : image.FlowGeneratorState) (r : image.RoceGenerator) (a : Raw)
    (out : Reaction) : Prop :=
  ∃ n x c d y j t,
    out.timers = RoceProof.changes g r header.acknowledgment nack a.key.time_ns t ∧
    RoceProof.Acted (RoceProof.note g n) r header a.key.time_ns x c d y ∧
    RoceProof.Reacted (RoceProof.note g n) (RoceProof.controlled r c) header nack a.key.time_ns stop d j out.sender t ∧
    n.val = g.feedback.arrivals.val + 1 ∧ j.feedback.arrivals = n ∧
    RoceProof.Response a (some (nack, header)) g j r out.sender (RoceProof.clockAnswer g r header nack a.key.time_ns stop) ∧
    senderState out.generator out.sender = responseView j out.sender ∧
    ∃ answer, scalar.host.response nack header = ok answer ∧
      scalar.host.link_respond pfc a cls answer position j out.sender none = ok (none, out.pfc, out.generator)

theorem Good.reacts {stop : U64} {cls : U8} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool}
    {pfc : Option image.HostPfcState} {position : Usize} {g : image.FlowGeneratorState} {r : image.RoceGenerator} {a : Raw}
    {out : Reaction} (good : Good g r) (kind : g.kind = .Roce r)
    (run : Reacts a.target stop cls packet header nack pfc position g a out) :
    AckedOnSpec stop cls header nack pfc position g r a out ∧ out.generator.kind = .Roce out.sender ∧
      out.generator.flow = g.flow ∧ Good out.generator out.sender := by
  have ⟨r', g1, g2, una, answer, kind', count, react, _⟩ := run
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  have noted := note_refines g a.target
  split at noted
  case isFalse => rw [noted] at count; simp at count
  rename_i room
  obtain ⟨m, noted, more⟩ := noted
  have eq := same (count.symm.trans noted)
  simp only [Prod.mk.injEq, true_and] at eq
  subst eq
  have good' : Good (note g m) r := ⟨good.ready, ⟨good.sequence.mtu, good.sequence.una, good.sequence.high, good.sequence.total,
    good.sequence.count⟩, good.floor, good.period⟩
  obtain ⟨bound, fits⟩ := accepted react good'
  obtain ⟨n, x, c, d, y, j, t, timers, acted, reacted, inc, arrivals, response, answer', respond, link⟩ :=
    run.spec (node := a.target) kind good.ready good.floor good.ready.maximum (good.sequence.una.trans good.sequence.high) bound room fits
  obtain ⟨kind2, flow, settled⟩ := responded link response.outstanding response.maximum
  refine ⟨⟨n, x, c, d, y, j, t, timers, acted, reacted, inc, arrivals, response, settled, answer', respond, link⟩, kind2,
    flow.trans (by rw [reacted.frame]; rfl), acted.ready good.ready ?_ reacted.control, ?_, reacted.floor_ok ?_ settled, ?_⟩
  · exact response.config
  · refine Ordered.sequence ?_
    rw [settled, reacted.view, response.config, ← same_config r c acted.prior.config]
    have base : Ordered (senderConfig (controlled r c)) (senderState (note g n) (controlled r c)) := by
      rw [same_config r c acted.prior.config]
      exact ⟨good.sequence.mtu, good.sequence.una, good.sequence.high, good.sequence.total, good.sequence.count⟩
    exact (base.acked (s := senderState (note g n) (controlled r c)) bound a.key.time_ns.val nack).same (feedback_data _)
  · exact good.floor
  · have := congrArg LeanGuard.Days.Roce.SenderConfig.pacingIntervalNs response.config
    change 0 < (senderConfig out.sender).pacingIntervalNs
    rw [this]; exact good.period

/-! ## A timeout -/

/-- **A timeout is a step of the RoCE specification.** The controller of the pair advances to now, and the pair goes back to its
    oldest unacknowledged byte. `Response` is its answer to the link. -/
def TimedOutOnSpec (stop : U64) (cls : U8) (pfc : Option image.HostPfcState) (position : Usize) (g : image.FlowGeneratorState)
    (r : image.RoceGenerator) (a : Raw) (new : Renewal) : Prop :=
  ∃ advance ctrl deadline g1 r1, expires g r a = true ∧ new.deadline = some deadline ∧
    PfcControl.HostRole.Advanced a g.flow false false r.controller ctrl advance ∧
    RoceProof.Expired g (RoceProof.controlled r ctrl) a.key.time_ns stop g1 r1 deadline new.tick ∧
    new.generator.kind = .Roce r1 ∧ senderState new.generator r1 = responseView g1 r1 ∧
    RoceProof.Response a none g g1 r r1 (withinGrid r a.key.time_ns stop) ∧
    ∃ parked record, scalar.pfc.Response.finish .Timeout a cls (if pfc.isSome then some position else none) g1 r1 none =
        ok ((parked, record), new.generator) ∧ HostArm.released pfc cls parked = ok new.pfc

/-- A timeout that the shipped code accepts fits in the machine words. -/
theorem Good.expires {net : image.SimulationImage} {flow : event.FlowId} {pfc : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState}
    {r : image.RoceGenerator} {a : Raw} {new : Renewal} (good : Good g r) (kind : g.kind = .Roce r) (own : g.flow = flow)
    (step : roceQp net flow pfc sel position g a (some new)) :
    (∃ cls, scalar.image_flow_priority net flow = ok (.Ok cls) ∧ TimedOutOnSpec net.stop_time_ns cls pfc position g r a new) ∧ ∃ r1, new.generator.kind = .Roce r1 ∧ new.generator.flow = g.flow ∧
      Good new.generator r1 := by
  have valid := good.ready.when_due (LeanGuard.Days.Dcqcn.later a.key.time_ns.val 1)
  have ⟨r', kind', live, cls, change, ctrl, d0, g0, r0, parked, written, class', phase, late, finish, free, _, due⟩ := step
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  subst own
  have fits : timeoutFits r a.key.time_ns := by
    by_contra bad
    obtain ⟨_, err⟩ := timeout_error g { r with controller := ctrl } a.key.time_ns net.stop_time_ns good.period bad
    rw [err] at late
    simp at late
  obtain ⟨_, advance, ctrl', d, tick, j, b, _, _, phase', advanced, late', expired, _, response⟩ :=
    host_timeout_refines g r a net.stop_time_ns false live good.period good.ready.maximum valid fits
  have e1 := same (phase.symm.trans phase')
  simp only [Prod.mk.injEq] at e1
  obtain ⟨_, rfl⟩ := e1
  have e2 := same (late.symm.trans late')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e2
  obtain ⟨⟨rfl, tick'⟩, rfl, rfl⟩ := e2
  obtain ⟨stored, flow, settled⟩ := finished finish response.outstanding response.maximum
  rw [live_timeout_refines, ok.injEq] at live
  refine ⟨⟨cls, class', advance, ctrl, d0, g0, r0, live, due, advanced, tick' ▸ expired, stored, settled, response, parked, written,
    finish, free⟩, r0, stored,
    flow.trans (by rw [expired.frame]), good.ready.advance advanced response.config expired.control, ?_, expired.floor_ok, ?_⟩
  · refine Ordered.sequence ?_
    rw [settled, expired.view, response.config, ← same_config r ctrl advanced.1]
    have base : Ordered (senderConfig (controlled r ctrl)) (senderState g (controlled r ctrl)) := by
      rw [same_config r ctrl advanced.1]
      exact ⟨good.sequence.mtu, good.sequence.una, good.sequence.high, good.sequence.total, good.sequence.count⟩
    exact (base.lost (s := senderState g (controlled r ctrl)) a.key.time_ns.val).same timeout_data
  · have := congrArg LeanGuard.Days.Roce.SenderConfig.pacingIntervalNs response.config
    change 0 < (senderConfig r0).pacingIntervalNs
    rw [this]; exact good.period

/-! ## A pacing tick -/

/-- **The link of a host is closed for a class**: a controller has paused the class, or the credit is less than the packet. -/
def Closed (HPCC : Bool) (link : image.HostPfcState) (cls : U8) (r : image.RoceGenerator) : Prop :=
  ∃ controllers parked credit back, image.HostPfcState.link_tick_parts_mut HPCC link = ok (some (controllers, parked, credit), back) ∧
    match credit with
    | none => ∃ who n, controllers.val[cls.val]? = some who ∧
        alloc.collections.btree.set.BTreeSetNodeIdGlobal.Insts.Days_executorScalarPfcReceptionControllers.len who = ok n ∧ 0 < n.val
    | some c => c.unit_bytes.val * c.available_credits.val < LeanGuard.Days.Roce.packetSize (senderConfig r) r.next_psn.val

/-- What the gate of the link says to a pair of class `class'`. -/
def Gated (HPCC : Bool) (link : Option image.HostPfcState) (class' : Result (core.result.Result U8 scalar.ExecutionError))
    (a : Raw) (position : Usize) (g g1 : image.FlowGeneratorState) (prior : image.RoceGenerator)
    (ctrl : dcqcn.DcqcnController) : Option scalar.pfc.park.Blocked → Prop
  | none => g1 = g ∧ ∀ l, link = some l → (∃ back, image.HostPfcState.link_tick_parts_mut HPCC l = ok (none, back)) ∨
      ∃ cls, class' = ok (.Ok cls) ∧ ¬Closed HPCC l cls prior
  | some step => ∃ l cls, link = some l ∧ class' = ok (.Ok cls) ∧ Closed HPCC l cls prior ∧
      PfcControl.Park.Output a cls position g g1 prior (consumed prior ctrl) none step

theorem gated {HPCC : Bool} {C : Type} {read : core.ops.function.FnOnce C Unit (core.result.Result U8 scalar.ExecutionError)}
    {ctx : C} {link pfc : Option image.HostPfcState} {position : Usize} {g g1 : image.FlowGeneratorState}
    {prior : image.RoceGenerator} {ctrl : dcqcn.DcqcnController} {o : Option scalar.pfc.park.Blocked} (a : Raw)
    (run : scalar.host.link_gate HPCC read link position g (consumed prior ctrl) ctx = ok (.Ok o, pfc, g1))
    (clear : prior.window_parked = false) (order : prior.snd_una.val ≤ g.bytes_emitted.val)
    (config : ctrl.config = prior.controller.config) :
    Gated HPCC link (read.call_once ctx ()) a position g g1 prior ctrl o := by
  have cfg := consumed_config prior ctrl config
  cases link with
  | none =>
    cases same run
    exact ⟨rfl, fun _ no => by cases no⟩
  | some l =>
  unfold scalar.host.link_gate at run
  obtain ⟨⟨parts, back⟩, open', run⟩ := bound run
  cases parts with
  | none =>
    cases same run
    refine ⟨rfl, fun l' eq => .inl ?_⟩
    cases eq
    exact ⟨_, open'⟩
  | some parts =>
  obtain ⟨controllers, parked, credit⟩ := parts
  obtain ⟨⟨r, g2, o1⟩, tick, run⟩ := bound run
  cases same run
  unfold scalar.pfc.host.tick at tick
  obtain ⟨cls, asks, tick⟩ := bound tick
  cases cls with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tick
  | Ok cls =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at tick
  obtain ⟨gate, how, tick⟩ := bound tick
  obtain ⟨⟨o2, g3⟩, parks, tick⟩ := bound tick
  have out : o2 = o ∧ g3 = g1 := by
    cases o2 with
    | none => cases same tick; exact ⟨rfl, rfl⟩
    | some step =>
      dsimp only [uncurry] at tick
      obtain ⟨_, _, tick⟩ := bound tick
      cases same tick; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := out
  cases credit with
  | none =>
    unfold scalar.pfc.host.data_gate at how
    obtain ⟨i, wide, how⟩ := bound how
    obtain ⟨who, at', how⟩ := bound how
    obtain ⟨n, len, how⟩ := bound how
    cases same how
    let mask : LeanGuard.Days.Semantics.Pfc.PauseMask := (∅ : LeanGuard.Days.Semantics.Pfc.PauseMask).insert cls.val (List.replicate n.val 0)
    have holds : n.val = (mask.getD cls.val []).length := by simp [mask]
    obtain ⟨_, o3, g4, _, _, run', effect⟩ := PfcControl.Park.tick_refines a mask cls n position g prior ctrl false holds clear order
    have eq := same (parks.symm.trans run')
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    have closed : Closed HPCC l cls prior ↔ 0 < n.val := by
      have place : controllers.val[cls.val]? = some who := by
        simp only [lift, ok.injEq] at wide
        rw [← wide] at at'
        simp only [Array.index_usize] at at'
        split at at'
        · simp at at'
        · rename_i some'
          obtain rfl := same at'
          simpa using some'
      constructor
      · rintro ⟨controllers', _, credit', _, open2, shut⟩
        have eq := same (open'.symm.trans open2)
        simp only [Prod.mk.injEq, Option.some.injEq] at eq
        obtain ⟨⟨rfl, _, rfl⟩, _⟩ := eq
        obtain ⟨who', n', place', len', some'⟩ := shut
        obtain rfl := Option.some.inj (place.symm.trans place')
        obtain rfl := same (len.symm.trans len')
        exact some'
      · exact fun some' => ⟨_, _, _, _, open', who, n, place, len, some'⟩
    have free : LeanGuard.Days.Semantics.Pfc.eligible mask cls.val = true ↔ ¬0 < n.val := by
      rw [LeanGuard.Days.Semantics.Pfc.eligible, List.isEmpty_iff_length_eq_zero, ← holds]; omega
    split at effect
    · rename_i open''
      obtain ⟨rfl, rfl⟩ := effect
      exact ⟨rfl, fun l' eq => .inr ⟨cls, asks, by cases eq; rw [closed]; exact free.mp open''⟩⟩
    · rename_i shut
      obtain ⟨step, rfl, output, _⟩ := effect
      exact ⟨l, cls, rfl, asks, closed.mpr (by_contra fun no => shut (free.mpr no)), output⟩
  | some c =>
    cases same how
    have closed : Closed HPCC l cls prior ↔
        c.unit_bytes.val * c.available_credits.val < LeanGuard.Days.Roce.packetSize (senderConfig prior) prior.next_psn.val := by
      constructor
      · rintro ⟨_, _, _, _, open2, less⟩
        have eq := same (open'.symm.trans open2)
        simp only [Prod.mk.injEq, Option.some.injEq] at eq
        obtain ⟨⟨_, _, rfl⟩, _⟩ := eq
        exact less
      · exact fun less => ⟨_, _, _, _, open', less⟩
    by_cases unit : 0 < c.unit_bytes.val
    · obtain ⟨_, o3, g4, _, _, run', effect⟩ := PfcControl.Park.credit_tick_refines a c cls position g prior ctrl false unit order
      have eq := same (parks.symm.trans run')
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      change (if LeanGuard.Days.Roce.packetSize (senderConfig (consumed prior ctrl)) prior.next_psn.val ≤ _ then _ else _) at effect
      rw [cfg] at effect
      split at effect
      · rename_i open''
        obtain ⟨rfl, rfl⟩ := effect
        exact ⟨rfl, fun l' eq => .inr ⟨cls, asks, by cases eq; rw [closed]; exact Nat.not_lt.mpr open''⟩⟩
      · rename_i shut
        obtain ⟨step, rfl, output⟩ := effect
        exact ⟨l, cls, rfl, asks, closed.mpr (Nat.lt_of_not_le shut), output⟩
    · have zero : c.unit_bytes.val = 0 := Nat.eq_zero_of_not_pos unit
      have small : LeanGuard.Days.Roce.packetSize (senderConfig prior) prior.next_psn.val = 0 ∧ o2 = none ∧ g3 = g := by
        unfold scalar.pfc.park.tick at parks
        obtain ⟨need, size, parks⟩ := bound parks
        change (if prior.next_psn < prior.pacer.total_bytes then _ else _) = _ at size
        have none' : need = 0#u64 ∧ LeanGuard.Days.Roce.packetSize (senderConfig prior) prior.next_psn.val = 0 := by
          split at size <;> rename_i more
          · obtain ⟨i, bytes, size⟩ := bound size
            obtain ⟨i', bytes', value⟩ := PfcControl.Grid.packet_size_refines (consumed prior ctrl) prior.next_psn (le_of_lt more)
            obtain rfl := same (bytes.symm.trans bytes')
            rw [cfg] at value
            unfold image.CreditEgressState.packet_units at size
            split at size <;> rename_i empty
            · cases same size
              exact ⟨rfl, by rw [← value, empty]; rfl⟩
            · unfold core.num.U64.div_ceil UScalar.div_ceil at size
              simp [zero] at size
          · cases same size
            refine ⟨rfl, ?_⟩
            have : prior.pacer.total_bytes.val ≤ prior.next_psn.val := Nat.not_lt.mp more
            simp [LeanGuard.Days.Roce.packetSize, senderConfig, Nat.sub_eq_zero_of_le this]
        obtain ⟨rfl, small⟩ := none'
        rw [ite_eq_left (show c.available_credits ≥ 0#u64 from Nat.zero_le _)] at parks
        cases same parks
        exact ⟨small, rfl, rfl⟩
      obtain ⟨small, rfl, rfl⟩ := small
      exact ⟨rfl, fun l' eq => .inr ⟨cls, asks, by cases eq; rw [closed, small]; exact Nat.not_lt_zero _⟩⟩

/-- The packet of a tick at a closed window needs the class of its flow. -/
theorem asked {P : Type} {lookup : core.ops.function.FnOnce P Unit (core.result.Result U8 scalar.ExecutionError)} {ctx : P}
    {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {next sourced next' sourced' count stop : U64}
    {node : event.NodeId} {parent : Raw} {flow : event.FlowId} {tick : scalar.qp.Tick}
    (run : scalar.qp.pace lookup g r next sourced node count parent flow stop ctx = ok (.Ok tick, g', r', next', sourced'))
    (maximum : variableOk r) (closed : held g r) : ∃ cls, lookup.call_once ctx () = ok (.Ok cls) := by
  have window : roce.window_bound r = ok true := by rw [at_window g r closed.1 maximum, closed.2]
  have more : r.next_psn < r.pacer.total_bytes := closed.1
  have limited : (r.window_bytes != 0#u64) = true := by
    by_contra off
    have zero : r.window_bytes.val = 0 := by simpa using off
    have := closed.2
    simp [LeanGuard.Days.Roce.windowBound, LeanGuard.Days.Roce.window, senderConfig, zero] at this
  unfold scalar.qp.pace at run
  rw [ite_eq_left limited, ite_eq_left more, window] at run
  simp only [bind_ok, ite_true] at run
  obtain ⟨o, asks, run⟩ := bound run
  cases o with
  | Ok cls => exact ⟨cls, asks⟩
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- The checks of the shipped code say that the tick is the armed one. -/
theorem armed_tick {a : Raw} {flow : event.FlowId} {g : image.FlowGeneratorState} {r : image.RoceGenerator} (kind : g.kind = .Roce r)
    (run : scalar.pfc.host.armed a flow g = ok (.Ok ())) : PfcControl.HostRole.Armed a g r := by
  unfold scalar.pfc.host.armed at run
  simp only [kind] at run
  split at run
  · rename_i on
    obtain ⟨b, token, run⟩ := bound run
    split at run
    · simp at run
    · rename_i off
      split at run
      · simp at run
      · rename_i time
        refine ⟨on, ?_, UScalar.eq_of_val_eq (by simpa using time)⟩
        simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] at token
        have : b = false := by simpa using off
        subst this
        exact of_decide_eq_true token
  · simp at run

/-- **A pacing tick is a step of the RoCE specification.** `prior` is the sender before it. Its controller first advances to now.
    A closed link parks the pair. An open one lets it send, or leaves it at its closed window. `Paced` holds the packet, the next
    tick, and all fields of the sender after the step. -/
def TickedOnSpec (HPCC : Bool) (net : image.SimulationImage) (flow : event.FlowId) (position : Usize) (count : U64)
    (pfc pfc' : Option image.HostPfcState) (g : image.FlowGeneratorState) (prior : image.RoceGenerator) (a : Raw)
    (next sourced next' sourced' : U64) (step : scalar.host.pair.Tick) (g' : image.FlowGeneratorState) (after : image.RoceGenerator) : Prop :=
  ∃ advance ctrl o g1, PfcControl.HostRole.Armed a g prior ∧
    PfcControl.HostRole.Advanced a flow false (PfcControl.HostRole.frozen prior) prior.controller ctrl advance ∧
    scalar.host.link_gate HPCC (PairTick.gateClass HPCC) pfc position g (consumed prior ctrl) (net, flow) = ok (.Ok o, pfc', g1) ∧
    Gated HPCC pfc ((PairTick.gateClass HPCC).call_once (net, flow) ()) a position g g1 prior ctrl o ∧
    (o.isSome ∧ step = scalar.host.pair.PARKED ∧ g' = g1 ∧ after = consumed prior ctrl ∧ next' = next ∧ sourced' = sourced ∧
        hostTick g prior ctrl a net.stop_time_ns true = ⟨senderState g' after, none, none⟩ ∨
      o = none ∧ ∃ cls paced,
        (held g (consumed prior ctrl) → (PairTick.paceClass HPCC).call_once (net, flow) () = ok (.Ok cls)) ∧
        RoceProof.Paced g (consumed prior ctrl) next sourced a.target count a.key.time_ns cls (hostTick g prior ctrl a net.stop_time_ns false)
          paced g' after next' sourced' ∧
        step.tick_ns = paced.tick_ns ∧ step.timer_ns = paced.timer_ns ∧
        match paced.emission with
        | none => step.data = none
        | some e => step.data = some ⟨e.payload, flow, e.bytes, false, .RoceData ⟨e.psn, a.key.time_ns, e.retransmission⟩⟩)

theorem Good.ticks {HPCC : Bool} {net : image.SimulationImage} {flow : event.FlowId} {position : Usize} {count next sourced next' sourced' : U64}
    {pfc pfc' : Option image.HostPfcState} {g g' : image.FlowGeneratorState} {prior : image.RoceGenerator} {a : Raw}
    {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick} (good : Good g prior) (kind : g.kind = .Roce prior)
    (own : g.flow = flow)
    (order : Prefix (senderConfig prior) (senderState g prior))
    (run : scalar.host.pair.go_back_n HPCC
      { network := net, full := false, node := a.target, node_count := count, parent := a, flow := flow, position := position } g next sourced pfc rows = ok (.Ok step, g', next', sourced', pfc', rows')) :
    ∃ after, TickedOnSpec HPCC net flow position count pfc pfc' g prior a next sourced next' sourced' step g' after ∧
      g'.kind = .Roce after ∧ g'.flow = g.flow ∧ Good g' after := by
  subst own
  obtain ⟨roce, controller, due, g1, kind', armed, active, how⟩ := PairTick.go_back_n_ticked run
  obtain rfl : prior = roce := by simpa using kind.symm.trans kind'
  have armed := armed_tick kind armed
  have clear : prior.window_parked = false := by
    by_contra on
    have := (good.floor (by simpa using on)).1
    rw [armed.tick] at this; cases this
  have low := good.sequence.una.trans good.sequence.high
  obtain ⟨ctrl, advance, phase, advanced⟩ := PfcControl.HostRole.phase_one_refines a g.flow false (PfcControl.HostRole.frozen prior)
    prior.controller fun _ => good.ready.when_due _
  have same' : controller = advance ∧ due = consumed prior ctrl := by
    unfold scalar.pfc.host.activate at active
    unfold PfcControl.HostRole.frozen at phase
    obtain ⟨⟨o, dc⟩, first, active⟩ := bound active
    have eq := same (first.symm.trans phase)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    cases same active
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := same'
  have cfg := consumed_config prior ctrl advanced.1
  have ready : ∀ after : image.RoceGenerator, senderConfig after = senderConfig prior → after.controller = ctrl → Ready after :=
    fun after config control => good.ready.advance advanced config control
  have period : ∀ after : image.RoceGenerator, senderConfig after = senderConfig prior → 0 < after.pacer.pacing_interval_ns.val :=
    fun after config => by
      have := congrArg LeanGuard.Days.Roce.SenderConfig.pacingIntervalNs config
      change 0 < (senderConfig after).pacingIntervalNs
      rw [this]; exact good.period
  rcases how with ⟨blocked, closed, rfl, rfl, rfl, rfl⟩ | ⟨opened, paced, after, pace, tick, timer, data⟩
  · have gate := gated a closed clear low advanced.1
    obtain ⟨l, cls, _, _, _, output⟩ := id gate
    have paused := paused_tick net.stop_time_ns clear output
    have after := order.tick ctrl.current_rate_bps.val a.key.time_ns.val (controllerDue ctrl) net.stop_time_ns.val true
    rw [show RoceSpec.tick _ _ _ _ _ _ true = hostTick g prior ctrl a net.stop_time_ns true from rfl, paused.1, ← cfg] at after
    refine ⟨consumed prior ctrl, ⟨controller, ctrl, _, _, armed, advanced, closed, gate, .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, paused.1⟩⟩,
      by rw [output.generator], by rw [output.generator], ready _ cfg rfl, after.sequence, fun on => ?_, good.period⟩
    · rw [show (consumed prior ctrl).window_parked = prior.window_parked from rfl, clear] at on; cases on
  · have gate := gated a opened clear low advanced.1
    obtain rfl := gate.1
    have maximum : variableOk (consumed prior ctrl) := variable_transfer cfg good.ready.maximum
    have ordered' := consumed_sequence ctrl good.sequence
    have fits : ¬held g1 (consumed prior ctrl) →
        tickFits g1 (consumed prior ctrl) next sourced a.target count a.key.time_ns := by
      intro free
      by_contra bad
      obtain ⟨_, _, _, _, _, err, _⟩ := pace_refused (PairTick.paceClass HPCC) (net, g1.flow) g1 (consumed prior ctrl) next sourced a.target
        count a g1.flow net.stop_time_ns ordered' maximum free bad
      have := same (pace.symm.trans err)
      simp at this
    have ⟨cls, class'⟩ : ∃ cls, held g1 (consumed prior ctrl) → (PairTick.paceClass HPCC).call_once (net, g1.flow) () = ok (.Ok cls) := by
      by_cases shut : held g1 (consumed prior ctrl)
      · obtain ⟨cls, eq⟩ := asked pace maximum shut
        exact ⟨cls, fun _ => eq⟩
      · exact ⟨0#u8, fun h => absurd h shut⟩
    obtain ⟨before, _, view⟩ := PfcControl.Grid.sender_view_refines g1 prior
    obtain ⟨tick', post, r', k, v, pace', step', _, config, _, _, sends⟩ := pacing_timer_refines (PairTick.paceClass HPCC) (net, g1.flow) g1
      prior next sourced count a net.stop_time_ns cls false before ctrl controller kind armed view advanced good.sequence clear
      good.ready.maximum (fun h => class' (h.resolve_left (by simp))) fits
    have eq := same (pace.symm.trans pace')
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
    refine ⟨after, ⟨controller, ctrl, _, _, armed, advanced, opened, gate, .inr ⟨rfl, cls, paced, class', step', tick, timer, ?_⟩⟩,
      step'.installed, step'.flow, ready _ config step'.control, ?_, ?_, period _ config⟩
    · cases e : paced.emission with
      | none => rw [e] at data; exact data
      | some e' =>
        rw [e] at data
        obtain ⟨d, made, data⟩ := data
        cases same made
        exact data
    · have after' := order.tick ctrl.current_rate_bps.val a.key.time_ns.val (controllerDue ctrl) net.stop_time_ns.val false
      rw [show RoceSpec.tick _ _ _ _ _ _ false = hostTick g1 prior ctrl a net.stop_time_ns false from rfl, ← step'.view, ← config] at after'
      exact after'.sequence
    · have start : Prefix (senderConfig (consumed prior ctrl)) (senderState g1 (consumed prior ctrl)) := by
        rw [cfg]; exact order.transfer rfl
      refine Paced.floor_ok (stop := net.stop_time_ns) (now := a.key.time_ns) start (tick := paced) (priority := cls) (next := next)
        (sourced := sourced) (node := a.target) (count := count) (m := next') (b := sourced') ?_
      rw [consumed_tick g1 prior ctrl _ _ advanced.1]
      exact step'

/-! ## A restart and a start -/

/-- A controller that advanced to a time stays in a good state. -/
theorem advanced_ready {r a : image.RoceGenerator} {d : dcqcn.DcqcnController} {halt : Bool} {b : U64} (h : Ready r)
    (config : d.config = r.controller.config)
    (value : DcqcnProof.state d = if halt then DcqcnProof.state r.controller else
      (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config) (DcqcnProof.state r.controller) b.val).1)
    (cfg' : senderConfig a = senderConfig r) (ctrl : a.controller = d) : Ready a := by
  apply h.follows cfg' ctrl config
  · change (DcqcnProof.state d).alphaQ63 ≤ LeanGuard.Days.Dcqcn.alphaOne
    rw [value]
    split
    · exact h.alpha
    · obtain ⟨_, c, _, _, alpha, result⟩ := DcqcnProof.materialize_refines r.controller b h.valid h.alpha
      rw [← result]; exact alpha
  · intro off
    have inactive : (DcqcnProof.state d).armed = false := off
    rw [value] at inactive ⊢
    split_ifs at inactive ⊢
    · exact h.dormant inactive
    · rw [RoceProof.armed_materialize] at inactive
      rw [h.dormant inactive, LeanGuard.Days.Dcqcn.materialize, dite_eq_left (Or.inr (Or.inl (by
        simp [LeanGuard.Days.Dcqcn.pristine, LeanGuard.Days.Dcqcn.increaseDue, LeanGuard.Days.Dcqcn.decreaseDue])))]
  · intro off
    change (DcqcnProof.state d).armed = false
    rw [value]
    split
    · exact h.fixed off
    · rw [RoceProof.armed_materialize]; exact h.fixed off

/-- **A pair that waited for the link starts again as the RoCE specification says**: its controller advances to now, and
    `onResume` finds the next tick of its grid. -/
def RestartedOnSpec (stop : U64) (g : image.FlowGeneratorState) (r : image.RoceGenerator) (a : Raw)
    (o : Option (event.PayloadId × U64)) (g' : image.FlowGeneratorState) (r' : image.RoceGenerator) : Prop :=
  ∃ ctrl, ctrl.config = r.controller.config ∧
    DcqcnProof.state ctrl = (if r.pacer.total_bytes.val ≤ r.snd_una.val then DcqcnProof.state r.controller else
      (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config) (DcqcnProof.state r.controller) a.key.time_ns.val).1) ∧
    r'.controller = ctrl ∧ senderConfig r' = senderConfig r ∧
    let out := LeanGuard.Days.Roce.onResume (senderConfig r) ctrl.current_rate_bps.val a.key.time_ns.val
      (decide (gridTick r a.key.time_ns ≤ stop.val)) (senderState g r)
    senderState g' r' = out.state ∧ out.emission = none ∧
      o.map (·.2.val) = out.stopQuery.filter (· ≤ stop.val) ∧ ∀ t ∈ o, t.1 = r.pacing_timer_payload

theorem Good.restarts {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
    {g g' : image.FlowGeneratorState} {r : image.RoceGenerator} {a : Raw} {stop : U64} {sel : Option roce_selective.HostSelectiveRoceState}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} {o : Option (event.PayloadId × U64)}
    (good : Good g r) (kind : g.kind = .Roce r) (bare : Bare sel g.flow)
    (run : scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records')) :
    ∃ r', RestartedOnSpec stop g r a o g' r' ∧ g'.kind = .Roce r' ∧ g'.flow = g.flow ∧ Good g' r' := by
  unfold scalar.pfc.resume.restart_one at run
  obtain ⟨found, look, run⟩ := bound run
  obtain ⟨back, borrow⟩ := bare
  obtain rfl := found_same look borrow
  simp only [kind] at run
  obtain ⟨before, _, run⟩ := bound run
  obtain ⟨⟨ctrl, records1⟩, advance, run⟩ := bound run
  simp only [uncurry] at run
  have ⟨config, value⟩ : ctrl.config = r.controller.config ∧
      DcqcnProof.state ctrl = (if decide (r.pacer.total_bytes.val ≤ r.snd_una.val) = true then DcqcnProof.state r.controller else
      (LeanGuard.Days.Dcqcn.materialize (DcqcnProof.cfg r.controller.config) (DcqcnProof.state r.controller) a.key.time_ns.val).1) := by
    unfold scalar.pfc.resume.advance_before_resume at advance
    obtain ⟨⟨o1, d⟩, first, advance⟩ := bound advance
    have host := DcqcnProof.materialize_host r.controller (decide (r.pacer.total_bytes.val ≤ r.snd_una.val)) a.key.time_ns
      fun _ => good.ready.when_due _
    have made : d = ctrl := by
      cases o1 with
      | none => cases same advance; rfl
      | some p =>
        obtain ⟨previous, step⟩ := p
        dsimp only [uncurry] at advance
        obtain ⟨b, _, advance⟩ := bound advance
        split at advance
        · obtain ⟨_, _, advance⟩ := bound advance
          obtain ⟨_, _, advance⟩ := bound advance
          cases same advance; rfl
        · cases same advance; rfl
    subst made
    simp only [ge_iff_le, UScalar.le_equiv] at first
    split at host
    · rename_i skipped
      have eq := same (first.symm.trans host)
      simp only [Prod.mk.injEq] at eq
      obtain ⟨_, rfl⟩ := eq
      refine ⟨rfl, ?_⟩
      split
      · rfl
      · rename_i live
        have early := skipped.resolve_left live
        unfold DcqcnProof.due at early
        rw [LeanGuard.Days.Dcqcn.materialize, dite_eq_left (Or.inl early)]
    · rename_i active
      obtain ⟨_, d', host, config, value, _⟩ := host
      have eq := same (first.symm.trans host)
      simp only [Prod.mk.injEq] at eq
      obtain ⟨_, rfl⟩ := eq
      refine ⟨config, ?_⟩
      rw [ite_eq_right (not_or.mp active).1, ← value]
  obtain ⟨⟨res, g1, r1⟩, pace, run⟩ := bound run
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok tick =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨g2, settle, run⟩ := bound run
  obtain ⟨cls, _, run⟩ := bound run
  cases cls with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok cls =>
  simp only [bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨o1, token, run⟩ := bound run
  cases same run
  have asks : o = tick.map fun t => (r1.pacing_timer_payload, t) := by
    cases tick with
    | none => exact (same token).symm
    | some t =>
      simp only [core.option.Option.map,
        scalar.pfc.resume.restart_one.closure.Insts.CoreOpsFunctionFnOnceTupleU64PairPayloadIdU64.call_once, bind_tc_ok] at token
      exact (same token).symm
  let r0 : image.RoceGenerator := controlled r ctrl
  have cfg : senderConfig r0 = senderConfig r := same_config r ctrl config
  have ready0 : Ready r0 := advanced_ready good.ready config value cfg rfl
  have fits : gridFits r0 a.key.time_ns := by
    intro can
    refine ⟨fun _ => good.period, ?_⟩
    by_contra late
    have := pacer_grid_overflow g r0 a.key.time_ns stop false can (.inl rfl) (fun _ => good.period) (Nat.lt_of_not_le late)
    have := same (pace.symm.trans this)
    simp at this
  have low := good.sequence.una.trans good.sequence.high
  obtain ⟨tick', g3, r3, pace', clear, matches'⟩ := restart_grid_refines g r0 a.key.time_ns stop false (.inl rfl) fits
  have eq := same (pace.symm.trans pace')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  have dom : armedDomain r0 := fun more _ => boundDomain_pending r0 ready0.maximum more
  obtain ⟨t, settle', view, _⟩ := matches'.settle_sender dom low
  obtain rfl := same (settle.symm.trans settle')
  have flow : g2.flow = g.flow := by
    have one : g2.flow = g1.flow := by
      unfold scalar.settle_roce_sender at settle
      obtain ⟨_, _, settle⟩ := bound settle
      obtain ⟨_, _, settle⟩ := bound settle
      cases same settle; rfl
    rw [one, matches'.writes]
  have config' : senderConfig r1 = senderConfig r := matches'.config.trans cfg
  refine ⟨r1, ⟨ctrl, config, by simpa using value, matches'.control, config', ?_, rfl, ?_, ?_⟩, rfl, flow,
    ready0.follows matches'.config matches'.control rfl ready0.alpha ready0.dormant ready0.fixed, ?_, fun on => ?_, ?_⟩
  · refine Eq.trans view ?_
    rw [cfg]; rfl
  · have scheduled := matches'.scheduled
    rw [cfg] at scheduled
    refine Eq.trans ?_ scheduled
    rw [asks, Option.map_map]; rfl
  · intro t mem
    rw [asks] at mem
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp mem
    exact matches'.token
  · refine Ordered.sequence ?_
    have base : Ordered (senderConfig r0) (senderState g r0) := by
      rw [cfg]; exact ⟨good.sequence.mtu, good.sequence.una, good.sequence.high, good.sequence.total, good.sequence.count⟩
    have next := base.same (release_data (c := senderConfig r0) (rate := r0.controller.current_rate_bps.val)
      (n := a.key.time_ns.val) (within := decide (gridTick r0 a.key.time_ns ≤ stop.val)) (s := senderState g r0))
    change Ordered _ (senderState g2 r1)
    rw [view, matches'.config]
    exact next
  · rw [clear] at on; cases on
  · have := congrArg LeanGuard.Days.Roce.SenderConfig.pacingIntervalNs config'
    change 0 < (senderConfig r1).pacingIntervalNs
    rw [this]; exact good.period

/-! ## The whole run -/

/-- The calls for the other sources and for DCQCN refuse a Go-back-N sender. -/
theorem sourceless {net : image.SimulationImage} {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    {r : image.RoceGenerator} {next sourced seq total : U64} {o : SourceTick.Decision} {source : scalar.TickSource}
    (kind : g.kind = .Roce r) (step : SourceSteps net a d g next sourced o g' seq total source) : False := by
  cases source with
  | Compute => exact step.elim
  | Dcqcn =>
    obtain ⟨count, t, _, step, _⟩ := step
    have all : Sizes.Holds (scalar.dcqcn.tick a.target count net.stop_time_ns false a d g next sourced none)
        fun res => ∀ t, res.1 = .Ok t → ∃ s, g.kind = .Dcqcn s := by
      unfold scalar.dcqcn.tick
      unwind
      all_goals intro t eq
      all_goals first
        | (simp at eq; done)
        | exact ⟨_, ‹g.kind = .Dcqcn _›⟩
    obtain ⟨s, other⟩ := all _ step _ rfl
    rw [kind] at other; cases other
  | Rate =>
    obtain ⟨count, t, _, step, _⟩ := step
    have all : Sizes.Holds (scalar.source.rate a.target count net.stop_time_ns a d g next sourced)
        fun res => ∀ t, res.1 = .Ok t → ∃ s, g.kind = .Rate s := by
      unfold scalar.source.rate
      unwind
      all_goals intro t eq
      all_goals first
        | (simp at eq; done)
        | exact ⟨_, ‹g.kind = .Rate _›⟩
    obtain ⟨s, other⟩ := all _ step _ rfl
    rw [kind] at other; cases other

theorem constantless {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState} {r : image.RoceGenerator}
    {next next' nodes stop : U64} {o} (kind : g.kind = .Roce r)
    (step : scalar.source.constant a.target nodes stop a d g next = ok (.Ok o, g', next')) : False := by
  have all : Sizes.Holds (scalar.source.constant a.target nodes stop a d g next)
      fun res => ∀ t, res.1 = .Ok t → ∃ s, g.kind = .Constant s := by
    unfold scalar.source.constant
    unwind
    all_goals intro t eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, ‹g.kind = .Constant _›⟩
  obtain ⟨s, other⟩ := all _ step _ rfl
  rw [kind] at other; cases other

/-- A notification is served only by a DCQCN source. -/
theorem noticed {node : event.NodeId} {a : Raw} {flow : event.FlowId} {g g' : image.FlowGeneratorState} {o}
    (step : scalar.dcqcn.feedback a node flow g = ok (.Ok o, g')) : ∃ d, g.kind = .Dcqcn d := by
  have all : Sizes.Holds (scalar.dcqcn.feedback a node flow g) fun res => ∀ t, res.1 = .Ok t → ∃ s, g.kind = .Dcqcn s := by
    unfold scalar.dcqcn.feedback
    unwind
    all_goals intro t eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, ‹g.kind = .Dcqcn _›⟩
  exact all _ step _ rfl

/-- **Each listed call that writes a Go-back-N sender keeps it in a good state.** The start of a stage is left out: the
    validator says nothing about `window_parked` of a sender that a later packet could reach before its stage starts. -/
theorem Good.moved {HPCC : Bool} {k : HostArm.Kept} {a : Raw} {g g' : image.FlowGeneratorState} {r : image.RoceGenerator}
    (move : Moved HPCC k a g g') (alone : ¬Staged k.state.stages.val)
    (counted : ∀ g ∈ k.state.generators.val, Counted k.state.roce_selective g) (bare : Bare k.state.roce_selective g.flow)
    (kind : g.kind = .Roce r) (good : Good g r) : ∃ r', g'.kind = .Roce r' ∧ g'.flow = g.flow ∧ Good g' r' := by
  cases move with
  | start staged _ => exact absurd staged alone
  | roceAck what step =>
    obtain ⟨_, kind', flow, good'⟩ := good.reacts kind step
    exact ⟨_, kind', flow, good'⟩
  | restart step =>
    obtain ⟨r', _, kind', flow, good'⟩ := good.restarts kind bare step
    exact ⟨r', kind', flow, good'⟩
  | tallied one =>
    exact ⟨r, kind, rfl, good.ready, ⟨good.sequence.mtu, good.sequence.una, good.sequence.high, good.sequence.total,
      good.sequence.count⟩, good.floor, good.period⟩
  | pairTimeout own step =>
    rcases step with ⟨_, step⟩ | ⟨r', s, back, _, found, _⟩ | step | step
    · obtain ⟨_, r', kind', flow, good'⟩ := good.expires kind own step
      exact ⟨r', kind', flow, good'⟩
    · subst own
      obtain ⟨back', borrow⟩ := bare
      have := same (found.symm.trans borrow)
      simp at this
    all_goals
      obtain ⟨_, kind', _⟩ := step
      cases kind.symm.trans kind'
  | pairTick here own which size step =>
    subst own
    obtain ⟨back, borrow⟩ := id bare
    obtain rfl := found_same which borrow
    rw [kind] at step
    change scalar.host.pair.tick scalar.host.pair.GO_BACK_N _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_left rfl] at step
    obtain ⟨⟨_, _, _, _, _, _⟩, step, done⟩ := bound step
    cases same done
    obtain ⟨r', _, kind', flow, good'⟩ := good.ticks kind rfl (good.prefix kind bare (counted g here)) step
    exact ⟨r', kind', flow, good'⟩
  | selectiveAck own step =>
    obtain ⟨_, _, _, _, _, _, _, _, _, found, _⟩ := step
    obtain ⟨back, borrow⟩ := bare
    rw [own] at borrow
    have := same (found.symm.trans borrow)
    simp at this
  | hpccAck on step =>
    obtain ⟨_, _, _, _, _, _, _, _, _, kind', _⟩ := step
    rw [kind] at kind'; cases kind'
  | tcpAck route step => unfold scalar.tcp.feedback at step; simp [kind] at step
  | tcpSend step => unfold scalar.tcp.prepare at step; simp [kind] at step
  | tcpFirst step => unfold scalar.tcp.initial at step; simp [kind] at step
  | tcpExpire step => unfold scalar.tcp.timeout at step; simp [kind] at step
  | constant count step => exact (constantless kind step).elim
  | source step => exact (sourceless kind step).elim
  | cnp step => obtain ⟨_, other⟩ := noticed step; cases kind.symm.trans other
  | @ends message _ stage _ _ _ _ staged step =>
    cases message with
    | true => unfold StageEnds scalar.stage.notify at step; simp [kind] at step
    | false =>
      obtain ⟨s, _, is, _⟩ := step.computes
      exact absurd (staged s is) alone

end DispatchProof.OnSpec
