import Proof.Hpcc.SenderStart
import Proof.Hpcc.SenderGate
import Proof.Hpcc.Receiver

/-!
# One flow that meets the premises of every sender and receiver theorem
-/

namespace HpccProof.SenderWitness

open Aeneas Aeneas.Std Result RustTime
open HpccProof

/-- The controller of `configs/roce/hpcc_int.toml`. -/
def config : hpcc.HpccConfig where
  base_rtt_ns := 10000#u64
  ai_bytes := 500#u64
  min_rate_bps := 100000000#u64
  max_rate_bps := 10000000000#u64
  int_bytes_per_hop := 8#u64
  target_ppm := 950000#u32
  max_stage := 5#u32

/-- A flow of three packets over two switches, before the start of its stage. -/
def waiting : hpcc.HpccGenerator where
  pacer :=
    { first_pacing_time_ns := 0#u64
      pacing_interval_ns := 813#u64
      mtu_bytes := 1000#u64
      total_bytes := 3000#u64
      credit_quanta := 0#u128 }
  config := config
  pacing_timer_payload := 7#u64
  next_psn := 0#u64
  snd_una := 0#u64
  rto_deadline_ns := 0#u64
  rto_ns := 100000#u64
  window_bytes := 12500#u64
  reference_window_bytes := 12500#u64
  current_rate_bps := 10000000000#u64
  last_update_seq := 0#u64
  smoothed_u_q32 := 0#u64
  int_wire_bytes := 16#u64
  inc_stage := 0#u32
  pacer_armed := false
  window_parked := false

def generatorOf (q : hpcc.HpccGenerator) (packets bytes outstanding time : U64) (status : image.GeneratorStatus) :
    image.FlowGeneratorState where
  flow := 1#u64
  packets_emitted := packets
  bytes_emitted := bytes
  next_emission := { status, departure_time_ns := time, payload := 7#u64 }
  rng_state := 0#u64
  feedback := { arrivals := 0#u64, outstanding_bytes := outstanding, unacknowledged_bytes := outstanding }
  kind := .Hpcc q

def armed : hpcc.HpccGenerator := { waiting with pacer_armed := true }

/-- The sender after its first packet. -/
def sent : hpcc.HpccGenerator :=
  { armed with
    pacer := { armed.pacer with credit_quanta := 2000000000#u128 }
    next_psn := 1000#u64
    rto_deadline_ns := 100000#u64 }

theorem flow_valid : (flowOf waiting).Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem waiting_holds : SenderHolds 2 (generatorOf waiting 0#u64 0#u64 0#u64 0#u64 .Blocked) waiting [] := by
  refine ⟨flow_valid, ⟨by decide, by decide, by decide, by decide, by decide, fun _ _ => by decide, fun _ _ => by decide,
    by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Arithmetic on constants -/

private theorem mul128 {x y z : U128} (h : z.val = x.val * y.val) : x * y = ok z := by
  obtain ⟨w, run, value⟩ := u128_mul x y (by rw [← h]; exact Nat.le_of_lt_succ (by have := z.hBounds; scalar_tac))
  rw [run, UScalar.eq_of_val_eq (h.trans value.symm)]

private theorem add64 {x y z : U64} (h : z.val = x.val + y.val) : U64.checked_add x y = some z := by
  have v := U64.checked_add_bv_spec x y
  cases e : U64.checked_add x y with
  | none => rw [e] at v; simp only at v; scalar_tac
  | some w => rw [e] at v; rw [UScalar.eq_of_val_eq (h.trans v.2.1.symm)]

private theorem add128 {x y z : U128} (h : z.val = x.val + y.val) : U128.checked_add x y = some z := by
  have v := U128.checked_add_bv_spec x y
  cases e : U128.checked_add x y with
  | none => rw [e] at v; simp only at v; scalar_tac
  | some w => rw [e] at v; rw [UScalar.eq_of_val_eq (h.trans v.2.1.symm)]

private theorem times128 {x y z : U128} (h : z.val = x.val * y.val) : U128.checked_mul x y = some z := by
  have v := U128.checked_mul_bv_spec x y
  cases e : U128.checked_mul x y with
  | none => rw [e] at v; simp only at v; rw [← h] at v; scalar_tac
  | some w => rw [e] at v; rw [UScalar.eq_of_val_eq (h.trans v.2.1.symm)]

private theorem plus64 {x y z : U64} (h : z.val = x.val + y.val) : x + y = ok z := by
  obtain ⟨w, run, value⟩ := Protocols.success (U64.add_spec (x := x) (y := y) (by rw [← h]; scalar_tac))
  rw [run, UScalar.eq_of_val_eq (h.trans value.symm)]

private theorem minus64 {x y z : U64} (h : x.val = z.val + y.val) : x - y = ok z := by
  obtain ⟨w, run, value⟩ := u64_sub x y (by omega)
  rw [run, UScalar.eq_of_val_eq (show z.val = w.val by omega)]

private theorem minus128 {x y z : U128} (h : x.val = z.val + y.val) : x - y = ok z := by
  obtain ⟨w, run, value, _⟩ := Protocols.success (U128.sub_spec (x := x) (y := y) (by omega))
  rw [run, UScalar.eq_of_val_eq (show z.val = w.val by omega)]

private theorem payload (psn n : U64) (h : n.val = HpccSpec.packetPayloadBytes 1000 3000 psn.val) :
    hpcc.packet_payload_bytes 1000#u64 3000#u64 psn = ok n := by
  obtain ⟨w, run, value⟩ := packet_payload_bytes_refines 1000#u64 3000#u64 psn
  rw [run, UScalar.eq_of_val_eq (h.trans value.symm)]

private theorem cost {n c} (h : c.val = HpccSpec.packetCreditCost n.val) : scalar.hpcc.packet_cost n = ok c := by
  obtain ⟨w, run, value⟩ := packet_cost_refines n
  rw [run, UScalar.eq_of_val_eq (h.trans value.symm)]

theorem armed_first : scalar.hpcc.armed_status armed = ok .Scheduled := by
  obtain ⟨st, run, iff, _⟩ := armed_status_refines armed
  rw [run, iff.mpr (by
    refine ⟨by decide, by decide, by decide, ?_, by decide⟩
    rw [U128.max_eq]; decide)]

/-- Evaluate shipped code on constants. -/
macro "evaluate" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (config := { decide := true, maxSteps := 1000000 }) [core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.ok_or, lift, core.option.Option.is_some, core.option.Option.and_then,
    core.option.Option.map, generatorOf, disarmed, $ls,*] $[$loc]?)

private theorem ready {q : hpcc.HpccGenerator} (h : armedReadySpec q) : scalar.hpcc.armed_status q = ok .Scheduled := by
  obtain ⟨st, run, iff, _⟩ := armed_status_refines q
  rw [run, iff.mpr h]

theorem allocated : scalar.hpcc.allocate 3#u64 8#u64 5#u64 5#u64 = ok (.Ok 43#u64, 6#u64, 6#u64) := by
  have a : U64.checked_add 5#u64 1#u64 = some 6#u64 := add64 (by decide)
  have b : U64.checked_mul 5#u64 8#u64 = some 40#u64 := by
    have v := U64.checked_mul_bv_spec 5#u64 8#u64
    cases e : U64.checked_mul 5#u64 8#u64 with
    | none => rw [e] at v; exact absurd v (by rw [U64.max_eq]; decide)
    | some w => rw [e] at v; rw [UScalar.eq_of_val_eq (show (40#u64).val = w.val from v.2.1.symm)]
  have c : U64.checked_add 40#u64 3#u64 = some 43#u64 := add64 (by decide)
  evaluate [scalar.hpcc.allocate, scalar.allocate_payload_id, event.PayloadId.from_node_sequence,
    event.PayloadId.from_node_sequence.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
    event.PayloadId.from_node_sequence.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
    P.Insts.CoreOpsFunctionFnOnceTupleU64PayloadId.call_once, event.PayloadId.constructor, a, b, c]

/-! ## The start of the stage and the first tick -/

theorem started : scalar.stage.start_roce (generatorOf waiting 0#u64 0#u64 0#u64 0#u64 .Blocked) 3#u64 0#u64 =
    ok (some ⟨3#u64, .PacingTimer, 7#u64, 0#u64⟩, generatorOf armed 0#u64 0#u64 0#u64 0#u64 .Scheduled) := by
  unfold scalar.stage.start_roce
  show Std.bind (scalar.hpcc.armed_status armed) _ = _
  rw [armed_first, bind_ok]; rfl

def tick (time : U64) : event.Event where
  key := { time_ns := time, phase := 0#u16, origin_node := 3#u64, origin_seq := 0#u64 }
  target := 3#u64
  kind := .PacingTimer
  payload := 7#u64

theorem armed_holds : SenderHolds 2 (generatorOf armed 0#u64 0#u64 0#u64 0#u64 .Scheduled) armed [] :=
  ⟨flow_valid, ⟨by decide, by decide, by decide, by decide, by decide, fun _ _ => by decide, fun _ _ => by decide,
    by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem sent_ready : scalar.hpcc.armed_status sent = ok .Scheduled :=
  ready (by
    refine ⟨by decide, by decide, by decide, ?_, by decide⟩
    rw [U128.max_eq]; decide)

theorem ticked :
    scalar.hpcc.pace (generatorOf armed 0#u64 0#u64 0#u64 0#u64 .Scheduled) (disarmed armed) 5#u64 5#u64 3#u64 8#u64
        (tick 0#u64) 1#u64 1000000#u64 =
      ok (.Ok ⟨some (⟨0#u64, 1000#u64, false, 43#u64⟩, 1016#u64), some 813#u64, some 100000#u64⟩,
        generatorOf sent 1#u64 1000#u64 1000#u64 813#u64 .Scheduled, sent, 6#u64, 6#u64) := by
  have credit : U128.checked_mul (core.convert.num.FromU128U64.from 10000000000#u64)
      (core.convert.num.FromU128U64.from 813#u64) = some 8130000000000#u128 := times128 (by decide)
  have sum : U128.checked_add 0#u128 8130000000000#u128 = some 8130000000000#u128 := add128 (by decide)
  have wire : U64.checked_add 1000#u64 16#u64 = some 1016#u64 := add64 (by decide)
  have rest : 8130000000000#u128 - 8128000000000#u128 = ok 2000000000#u128 := minus128 (by decide)
  have front : 0#u64 + 1000#u64 = ok 1000#u64 := plus64 (by decide)
  have one : U64.checked_add 0#u64 1#u64 = some 1#u64 := add64 (by decide)
  have due : U64.checked_add 0#u64 100000#u64 = some 100000#u64 := add64 (by decide)
  have next : U64.checked_add 0#u64 813#u64 = some 813#u64 := add64 (by decide)
  have bytes := payload 0#u64 1000#u64 (by decide)
  have price : scalar.hpcc.packet_cost 1016#u64 = ok 8128000000000#u128 := cost (by decide)
  have out : 1000#u64 - 0#u64 = ok 1000#u64 := minus64 (by decide)
  have status := sent_ready
  simp only [sent, armed, waiting] at status
  evaluate [scalar.hpcc.pace, scalar.hpcc.pace_emit, scalar.hpcc.pace_reschedule, scalar.pacing_tick_credit,
    window_bound_refines, HpccSpec.windowBound, sent, armed, waiting, tick, credit, sum, wire, rest, front, one, due, next,
    bytes, price, allocated, scalar.hpcc.settle_sender, scalar.hpcc.settled_status, status, out]

end HpccProof.SenderWitness
