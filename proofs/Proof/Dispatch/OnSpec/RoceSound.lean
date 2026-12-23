import Proof.Dispatch.ArrivalLaws
import Proof.Dispatch.RoceTimeout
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

/-! ## An acknowledgment or a NACK -/

/-- The packet names only the flow of an error. -/
theorem renewed {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {p p' : image.PacketDescriptor}
    {ack now stop : U64} {nack : Bool} {v} (run : renew g r p ack nack now stop = ok (.Ok v, g', r')) :
    renew g r p' ack nack now stop = ok (.Ok v, g', r') := by
  unfold renew at run ⊢
  split at run <;> rename_i on
  · rw [if_pos on]
    obtain ⟨old, first, run⟩ := bound run
    simp only [first, bind_ok]
    split at run <;> rename_i more
    · rw [if_pos more]
      cases sum : U64.checked_add now r.rto_ns <;> simp_all [lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rw [if_neg more]; exact run
  · rw [if_neg on]; exact run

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
def AckedOnSpec (node : event.NodeId) (stop : U64) (cls : U8) (header : image.RoceAckHeader) (nack : Bool)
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
    AckedOnSpec a.target stop cls header nack pfc position g r a out ∧ out.generator.kind = .Roce out.sender ∧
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
    oldest unacknowledged byte. -/
def TimedOutOnSpec (stop : U64) (g : image.FlowGeneratorState) (r : image.RoceGenerator) (a : Raw) (new : Renewal) : Prop :=
  ∃ advance ctrl deadline g1 r1, expires g r a = true ∧ new.deadline = some deadline ∧
    PfcControl.HostRole.Advanced a g.flow false false r.controller ctrl advance ∧
    RoceProof.Expired g (RoceProof.controlled r ctrl) a.key.time_ns stop g1 r1 deadline new.tick ∧
    new.generator.kind = .Roce r1 ∧ senderState new.generator r1 = responseView g1 r1

/-- A timeout that the shipped code accepts fits in the machine words. -/
theorem Good.expires {net : image.SimulationImage} {flow : event.FlowId} {pfc : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState}
    {r : image.RoceGenerator} {a : Raw} {new : Renewal} (good : Good g r) (kind : g.kind = .Roce r) (own : g.flow = flow)
    (step : roceQp net flow pfc sel position g a (some new)) :
    TimedOutOnSpec net.stop_time_ns g r a new ∧ ∃ r1, new.generator.kind = .Roce r1 ∧ new.generator.flow = g.flow ∧
      Good new.generator r1 := by
  have valid := good.ready.when_due (LeanGuard.Days.Dcqcn.later a.key.time_ns.val 1)
  have ⟨r', kind', live, cls, change, ctrl, d0, g0, r0, parked, _, _, phase, late, finish, _, _, due⟩ := step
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
  refine ⟨⟨advance, ctrl, d0, g0, r0, live, due, advanced, tick' ▸ expired, stored, settled⟩, r0, stored,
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

end DispatchProof.OnSpec
