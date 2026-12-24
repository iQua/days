import Proof.Hpcc.SenderStart
import Proof.Hpcc.SenderGate
import Proof.Hpcc.Receiver
import Proof.Hpcc.Witness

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
  smoothed_u_q32 := 4294967296#u64
  int_wire_bytes := 16#u64
  inc_stage := 0#u32
  pacer_armed := false
  window_parked := false

def generatorOf (q : hpcc.HpccGenerator) (packets bytes outstanding time : U64) (status : image.GeneratorStatus) :
    image.FlowGeneratorState where
  flow := 0#u64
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
    next_psn := 1000#u64
    rto_deadline_ns := 100000#u64 }

theorem flow_valid : (flowOf waiting).Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem waiting_holds : SenderHolds 2 (generatorOf waiting 0#u64 0#u64 0#u64 0#u64 .Blocked) waiting [] := by
  refine ⟨flow_valid, ⟨by decide, by decide, by decide, by decide, by decide, fun _ => by decide, fun _ _ => by decide,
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

/-- The time of the next tick, from its definition. -/
private theorem tick_at {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now t : U64} (hf : (flowOf q).Valid)
    (v : t.val = (senderOf g q []).aim (flowOf q) now.val) (rate : 0 < q.current_rate_bps.val)
    (late : now.val + (flowOf q).look ≤ HpccSpec.maxU64) (turn : (senderOf g q []).turn (flowOf q) ≤ HpccSpec.maxU64) :
    scalar.hpcc.next_tick_ns g q now = ok (some t) := by
  obtain ⟨o, run, value, some'⟩ := next_tick_ns_refines g q now [] hf rate
  rw [U64.max_eq] at some'
  cases o with
  | none => exact absurd rfl (some' late turn)
  | some u => rw [run, UScalar.eq_of_val_eq ((value u rfl).trans v.symm)]

/-- Whether a tick sends a packet, from its definition. -/
private theorem ready_at {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now : U64} {b : Bool} (hf : (flowOf q).Valid)
    (v : (senderOf g q []).ready (flowOf q) now.val = b) (rate : 0 < q.current_rate_bps.val) :
    scalar.hpcc.ready g q now = ok b := by
  rw [ready_refines g q now [] hf rate, v]

private theorem status_at {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {b : Bool} (hf : (flowOf q).Valid)
    (v : (senderOf g q []).ready (flowOf q) g.next_emission.departure_time_ns.val = b) (rate : 0 < q.current_rate_bps.val) :
    scalar.hpcc.armed_status g q = ok (if b then .Scheduled else .Blocked) := by
  rw [armed_status_refines g q [] hf rate, v]

/-- Evaluate shipped code on constants. -/
macro "evaluate" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (config := { decide := true, maxSteps := 1000000 }) [core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.ok_or, lift, core.option.Option.is_some, core.option.Option.and_then,
    core.option.Option.map, generatorOf, disarmed, $ls,*] $[$loc]?)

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
  show Std.bind (scalar.hpcc.armed_status (generatorOf waiting 0#u64 0#u64 0#u64 0#u64 .Blocked) armed) _ = _
  rw [status_at (q := armed) (b := true) flow_valid (by decide) (by decide), bind_ok]; rfl

def tick (time : U64) : event.Event where
  key := { time_ns := time, phase := 0#u16, origin_node := 3#u64, origin_seq := 0#u64 }
  target := 3#u64
  kind := .PacingTimer
  payload := 7#u64

theorem armed_holds : SenderHolds 2 (generatorOf armed 0#u64 0#u64 0#u64 0#u64 .Scheduled) armed [] :=
  ⟨flow_valid, ⟨by decide, by decide, by decide, by decide, by decide, fun _ => by decide, fun _ _ => by decide,
    by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The first tick sends a packet, and the next tick is one interval later. -/
theorem ticked :
    scalar.hpcc.pace (generatorOf armed 0#u64 0#u64 0#u64 0#u64 .Scheduled) (disarmed armed) 5#u64 5#u64 3#u64 8#u64
        (tick 0#u64) 0#u64 1000000#u64 =
      ok (.Ok ⟨some (⟨0#u64, 1000#u64, false, 43#u64⟩, 1016#u64), some 813#u64, some 100000#u64⟩,
        generatorOf sent 1#u64 1000#u64 1000#u64 813#u64 .Scheduled, sent, 6#u64, 6#u64) := by
  have go := ready_at (g := generatorOf armed 0#u64 0#u64 0#u64 0#u64 .Scheduled) (q := disarmed armed) (now := 0#u64) (b := true)
    flow_valid (by decide) (by decide)
  have next := tick_at (g := generatorOf armed 1#u64 1000#u64 0#u64 0#u64 .Blocked) (q := disarmed sent) (now := 0#u64)
    (t := 813#u64) flow_valid (by decide +kernel) (by decide) (by decide +kernel) (by decide)
  have status := status_at (g := generatorOf armed 1#u64 1000#u64 0#u64 813#u64 .Blocked) (q := sent) (b := true) flow_valid
    (by decide) (by decide)
  have wire : U64.checked_add 1000#u64 16#u64 = some 1016#u64 := add64 (by decide)
  have front : 0#u64 + 1000#u64 = ok 1000#u64 := plus64 (by decide)
  have one : U64.checked_add 0#u64 1#u64 = some 1#u64 := add64 (by decide)
  have due : U64.checked_add 0#u64 100000#u64 = some 100000#u64 := add64 (by decide)
  have bytes := payload 0#u64 1000#u64 (by decide)
  have out : 1000#u64 - 0#u64 = ok 1000#u64 := minus64 (by decide)
  simp only [disarmed, sent, armed, waiting, generatorOf, ite_true] at go next status
  evaluate [scalar.hpcc.pace, scalar.hpcc.pace_emit, scalar.hpcc.restart_pacer, window_bound_refines, HpccSpec.windowBound,
    sent, armed, waiting, tick, go, next, wire, front, one, due, bytes, allocated, scalar.hpcc.settle_sender, status, out]

/-- The sender of the second packet when its rate is 100 Mb/s. The packet has to wait until 81,280 ns. -/
def slow : hpcc.HpccGenerator := { sent with window_bytes := 1500#u64, current_rate_bps := 100000000#u64 }

/-- A tick before the turn of the packet. The tick sends nothing, and the next one is one base RTT later. -/
theorem looked : ∃ g' q',
    scalar.hpcc.pace (generatorOf slow 1#u64 1000#u64 1000#u64 10000#u64 .Blocked) (disarmed slow) 5#u64 5#u64 3#u64 8#u64
        (tick 10000#u64) 0#u64 1000000#u64 = ok (.Ok ⟨none, some 20000#u64, none⟩, g', q', 5#u64, 5#u64) := by
  have go := ready_at (g := generatorOf slow 1#u64 1000#u64 1000#u64 10000#u64 .Blocked) (q := disarmed slow) (now := 10000#u64)
    (b := false) flow_valid (by decide) (by decide)
  have next := tick_at (g := generatorOf slow 1#u64 1000#u64 1000#u64 10000#u64 .Blocked) (q := disarmed slow) (now := 10000#u64)
    (t := 20000#u64) flow_valid (by decide +kernel) (by decide) (by decide +kernel) (by decide)
  have status := status_at (g := generatorOf slow 1#u64 1000#u64 1000#u64 20000#u64 .Blocked) (q := slow) (b := false) flow_valid
    (by decide) (by decide)
  have out : 1000#u64 - 0#u64 = ok 1000#u64 := minus64 (by decide)
  simp only [disarmed, slow, sent, armed, waiting, generatorOf, Bool.false_eq_true, ite_false] at go next status
  evaluate [scalar.hpcc.pace, scalar.hpcc.restart_pacer, window_bound_refines, HpccSpec.windowBound,
    slow, sent, armed, waiting, tick, go, next, scalar.hpcc.settle_sender, status, out]

/-! ## The timeout and the restart -/

theorem sent_holds : SenderHolds 2 (generatorOf sent 1#u64 1000#u64 1000#u64 813#u64 .Scheduled) sent [] :=
  ⟨flow_valid, ⟨by decide, by decide, by decide, by decide, by decide, fun _ => by decide, fun _ _ => by decide,
    by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem sent_live : scalar.hpcc.live_timeout (generatorOf sent 1#u64 1000#u64 1000#u64 813#u64 .Scheduled) sent
    (tick 100000#u64) = ok true := by
  evaluate [scalar.hpcc.live_timeout, sent, armed, waiting, tick, event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]

theorem timed_out : ∃ out g' q', scalar.hpcc.timeout (generatorOf sent 1#u64 1000#u64 1000#u64 813#u64 .Scheduled) sent
    0#u64 (tick 100000#u64).key.time_ns 1000000#u64 = ok (.Ok out, g', q') := by
  have due : U64.checked_add 100000#u64 100000#u64 = some 200000#u64 := add64 (by decide)
  let q' : hpcc.HpccGenerator := { sent with next_psn := 0#u64, rto_deadline_ns := 200000#u64 }
  obtain ⟨g', store⟩ := settle_sender_refines (generatorOf sent 1#u64 1000#u64 1000#u64 813#u64 .Scheduled) q' flow_valid
    (by decide) (by decide)
  simp only [q', sent, armed, waiting, generatorOf] at store
  evaluate [scalar.hpcc.timeout, scalar.hpcc.restart_pacer, sent, armed, waiting, tick, due, store]

/-- The sender after a pause of the link stopped the tick of its second packet. -/
def held : hpcc.HpccGenerator := { sent with pacer_armed := false }

theorem held_holds : SenderHolds 2 (generatorOf held 1#u64 1000#u64 1000#u64 813#u64 .Blocked) held [] :=
  ⟨flow_valid, ⟨by decide, by decide, by decide, by decide, by decide, fun _ => by decide, fun _ _ => by decide,
    by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The link opens at 2000 ns. The turn of the packet came during the wait, so the tick is at once. -/
theorem held_restarts : ∃ g1 q1 g2,
    scalar.hpcc.restart_pacer (generatorOf held 1#u64 1000#u64 1000#u64 813#u64 .Blocked) held 2000#u64 1000000#u64 =
        ok (.Ok (some 2000#u64), g1, q1) ∧ scalar.hpcc.settle_sender g1 q1 = ok g2 := by
  have next := tick_at (g := generatorOf held 1#u64 1000#u64 1000#u64 813#u64 .Blocked) (q := held) (now := 2000#u64)
    (t := 2000#u64) flow_valid (by decide +kernel) (by decide) (by decide +kernel) (by decide)
  obtain ⟨g2, store⟩ := settle_sender_refines (generatorOf held 1#u64 1000#u64 1000#u64 2000#u64 .Blocked)
    { held with pacer_armed := true } flow_valid (by decide) (by decide)
  refine ⟨_, _, g2, ?_, store⟩
  simp only [held, sent, armed, waiting, generatorOf] at next
  evaluate [scalar.hpcc.restart_pacer, window_bound_refines, HpccSpec.windowBound, held, sent, armed, waiting, next]

/-! ## Replies -/

def links : Slice (event.LinkId × U64) := Witness.safeSlice [(6#u64, 10000000000#u64), (15#u64, 10000000000#u64)]

/-! ## The wait for the window -/

/-- A sender whose window has just opened again. It has two packets in flight and half the rate of the
start. Its second packet left at 813 ns, and the window was closed then. -/
def reopened : hpcc.HpccGenerator :=
  { sent with
    pacer := { armed.pacer with first_pacing_time_ns := 813#u64 }
    next_psn := 2000#u64
    snd_una := 1000#u64
    current_rate_bps := 5000000000#u64
    pacer_armed := false
    window_parked := true }

/-- The window opens at 2000 ns. A packet takes 1626 ns at the new rate, so the next one leaves at 813 + 1626 ns. -/
theorem window_released : ∃ g' q',
    scalar.hpcc.restart_pacer (generatorOf reopened 2#u64 2000#u64 1000#u64 813#u64 .Blocked) reopened 2000#u64
        1000000#u64 = ok (.Ok (some 2439#u64), g', q') := by
  have next := tick_at (g := generatorOf reopened 2#u64 2000#u64 1000#u64 813#u64 .Blocked)
    (q := { reopened with window_parked := false }) (now := 2000#u64)
    (t := 2439#u64) flow_valid (by decide +kernel) (by decide) (by decide +kernel) (by decide)
  simp only [reopened, sent, armed, waiting, generatorOf] at next
  evaluate [scalar.hpcc.restart_pacer, window_bound_refines, HpccSpec.windowBound, reopened, sent, armed, waiting, next]

def hops : Slice hpcc.HpccIntHop := Witness.safeSlice [⟨0#u64, 2000#u64, 1016#u64⟩, ⟨0#u64, 3000#u64, 1016#u64⟩]

private theorem two : 2 ≤ Usize.max := by
  have b := Usize.bounds_eq
  rw [U32.max_eq, U64.max_eq] at b
  omega

theorem links_length : links.val.length = 2 := by
  rw [links, Witness.safeSlice_val (by exact two)]; rfl

def replyPacket (header : image.RoceAckHeader) (nack : Bool) : image.PacketDescriptor where
  id := 50#u64
  flow := 0#u64
  size_bytes := 64#u64
  ecn_marked := false
  kind := if nack then .HpccNack header else .HpccAck header

def ackOf (psn : U64) : image.RoceAckHeader := ⟨psn, 0#u64, 1000#u32, false⟩

/-- The sender after its last packet, with one packet in flight. -/
def last : hpcc.HpccGenerator :=
  { sent with
    pacer := { armed.pacer with first_pacing_time_ns := 1626#u64 }
    next_psn := 3000#u64
    snd_una := 2000#u64
    pacer_armed := false }

theorem last_holds : SenderHolds 2 (generatorOf last 3#u64 3000#u64 1000#u64 1626#u64 .Blocked) last [] :=
  ⟨flow_valid, ⟨by decide, by decide, by decide, by decide, by decide, fun h => absurd h (by simp [senderOf, pacerOf, last, sent, armed, waiting, generatorOf]),
    fun _ h => absurd h (by simp [senderOf, pacerOf, last, sent, armed, waiting, generatorOf]),
    by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

def finished : hpcc.HpccGenerator := { last with snd_una := 3000#u64, rto_deadline_ns := 0#u64 }

theorem finished_holds : SenderHolds 2 (generatorOf finished 3#u64 3000#u64 0#u64 1626#u64 .Finished) finished [] :=
  ⟨flow_valid, ⟨by decide, by decide, by decide, by decide, by decide, fun h => absurd h (by simp [senderOf, pacerOf, finished, last, sent, armed, waiting, generatorOf]),
    fun _ h => absurd h (by simp [senderOf, pacerOf, finished, last, sent, armed, waiting, generatorOf]),
    by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem max64 {x y : U64} (h : x.val ≤ y.val) : core.cmp.impls.OrdU64.max x y = y := by
  apply UScalar.eq_of_val_eq
  simp [core.cmp.impls.OrdU64.max, UScalar.lt_equiv]
  split <;> omega

/-- The ACK that ends the flow. -/
theorem last_replied : ∃ out g' q' h', scalar.hpcc.feedback (generatorOf last 3#u64 3000#u64 1000#u64 1626#u64 .Blocked)
    last (alloc.vec.Vec.new _) links hops (replyPacket (ackOf 3000#u64) false) (ackOf 3000#u64) false 5000#u64 1000000#u64 =
      ok (.Ok out, g', q', h') ∧ senderOf g' q' h'.val = senderOf
        (generatorOf finished 3#u64 3000#u64 0#u64 1626#u64 .Finished) finished [] := by
  have m1 : core.cmp.impls.OrdU64.max 2000#u64 3000#u64 = 3000#u64 := max64 (by decide)
  have m2 : core.cmp.impls.OrdU64.max 3000#u64 3000#u64 = 3000#u64 := max64 (by decide)
  have out : 3000#u64 - 3000#u64 = ok 0#u64 := minus64 (by decide)
  evaluate [scalar.hpcc.feedback, scalar.hpcc.feedback_advance, scalar.hpcc.feedback_control, scalar.hpcc.feedback_resume,
    scalar.hpcc.restart_pacer, scalar.hpcc.settle_sender, last, finished, sent, armed, waiting, ackOf, m1, m2, out,
    replyPacket]

/-- A late ACK of a flow that has ended. -/
theorem late_replied : ∃ out g' q' h', scalar.hpcc.feedback
    (generatorOf finished 3#u64 3000#u64 0#u64 1626#u64 .Finished) finished (alloc.vec.Vec.new _) links hops
      (replyPacket (ackOf 2000#u64) false) (ackOf 2000#u64) false 6000#u64 1000000#u64 = ok (.Ok out, g', q', h') := by
  have out : 3000#u64 - 3000#u64 = ok 0#u64 := minus64 (by decide)
  evaluate [scalar.hpcc.feedback, scalar.hpcc.feedback_advance, scalar.hpcc.feedback_control, scalar.hpcc.feedback_resume,
    scalar.hpcc.settle_sender, last, finished, sent, armed, waiting, ackOf, out, replyPacket]

/-- The sender after two packets. -/
def second : hpcc.HpccGenerator :=
  { sent with pacer := { armed.pacer with first_pacing_time_ns := 813#u64 }, next_psn := 2000#u64 }

theorem second_holds : SenderHolds 2 (generatorOf second 2#u64 2000#u64 2000#u64 1626#u64 .Scheduled) second [] :=
  ⟨flow_valid, ⟨by decide, by decide, by decide, by decide, by decide, fun _ => by decide, fun _ _ => by decide,
    by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A NACK that acknowledges new bytes, with telemetry from two switches. -/
theorem nack_replied : ∃ out g' q' h', scalar.hpcc.feedback
    (generatorOf second 2#u64 2000#u64 2000#u64 1626#u64 .Scheduled) second (alloc.vec.Vec.new _) links hops
      (replyPacket (ackOf 1000#u64) true) (ackOf 1000#u64) true 5000#u64 1000000#u64 = ok (.Ok out, g', q', h') := by
  have m1 : core.cmp.impls.OrdU64.max 0#u64 1000#u64 = 1000#u64 := max64 (by decide)
  have m2 : core.cmp.impls.OrdU64.max 2000#u64 1000#u64 = 2000#u64 := by
    apply UScalar.eq_of_val_eq; simp [core.cmp.impls.OrdU64.max]
  have due : U64.checked_add 5000#u64 100000#u64 = some 105000#u64 := add64 (by decide)
  obtain ⟨o, samples, value⟩ := reconstruct_samples_refines links hops
  rw [links, hops, Witness.safeSlice_val (by exact two), Witness.safeSlice_val (by exact two)] at value
  cases o with
  | none => exact absurd value (by decide)
  | some v =>
  let q1 : hpcc.HpccGenerator := { second with next_psn := 1000#u64, snd_una := 1000#u64, rto_deadline_ns := 105000#u64 }
  obtain ⟨ost, h', ack, state⟩ := on_ack_refines config
    ⟨12500#u64, 12500#u64, 10000000000#u64, 0#u64, 4294967296#u64, 0#u32⟩ (alloc.vec.Vec.new _) 1000#u64 1000#u64
    (alloc.vec.Vec.deref v) (by decide)
  have value := Option.some.inj value
  have same : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have value : v.val.map sampleOf = _ := value
  rw [same, value] at state
  cases ost with
  | none =>
    have refused : (HpccSpec.onAck _ _ _ _ _).isSome = false := congrArg Option.isSome state.symm
    exact absurd refused (by decide)
  | some st =>
  obtain ⟨q2, applied⟩ : ∃ q2, hpcc.HpccGenerator.apply_control_state q1 st = ok q2 := ⟨_, rfl⟩
  have a := Run.same applied
  have speed : 0 < st.current_rate_bps.val := by
    have eq := congrArg (fun o : Option HpccSpec.State => (o.map (·.currentRateBps)).getD 0) state
    exact Nat.lt_of_lt_of_eq (by decide) eq.symm
  obtain ⟨g', store⟩ := settle_sender_refines (generatorOf second 2#u64 2000#u64 2000#u64 1626#u64 .Scheduled) q2
    (by rw [← a]; exact flow_valid) (by rw [← a]; exact speed)
    (by rw [← a]; show 1000 ≤ 2000; decide)
  rw [← a] at store
  simp only [q1, second, sent, armed, waiting, generatorOf] at store
  evaluate [scalar.hpcc.feedback, scalar.hpcc.feedback_advance, scalar.hpcc.feedback_control, scalar.hpcc.feedback_resume,
    scalar.hpcc.restart_pacer, second, sent, armed, waiting, ackOf, m1, m2, due, samples, ack, hpcc.HpccGenerator.control_state,
    hpcc.HpccGenerator.apply_control_state, replyPacket, store]

/-! ## The checks of the validator -/

private theorem some_of {o : Option U64} {n : Nat} {x : U64} (h : o.map (·.val) = some n) (xv : x.val = n) :
    o = some x := by
  obtain ⟨y, rfl, yv⟩ := Option.map_eq_some_iff.mp h
  rw [UScalar.eq_of_val_eq (yv.trans xv.symm)]

theorem config_accepted : validate.hpcc.validate_config waiting.config 2#u64 waiting.pacer.mtu_bytes
    waiting.pacer.total_bytes 100000#u64 1#u64 waiting.pacer.pacing_interval_ns waiting.int_wire_bytes = ok none := by
  obtain ⟨o, wire, w⟩ := int_wire_bytes_refines config 2#u64
  obtain ⟨p, data, d⟩ := data_wire_bytes_refines config 2#u64 1000#u64
  obtain ⟨r, pace, i⟩ := pacing_interval_ns_refines 1016#u64 10000000000#u64
  have w : o = some 16#u64 := some_of (n := 16) (w.trans (by decide)) (by decide)
  have d : p = some 1016#u64 := some_of (n := 1016) (d.trans (by decide)) (by decide)
  have i : r = some 813#u64 := some_of (n := 813) (i.trans (by decide)) (by decide)
  subst w d i
  have good : hpcc.valid_config config = ok true := by rw [valid_config_refines]; exact congrArg ok (by decide)
  have acks : hpcc.can_reach_acks config 1000#u64 3000#u64 100000#u64 1#u64 = ok true := by
    rw [can_reach_acks_refines _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact congrArg ok (by decide)
  have rate : config.max_rate_bps = 10000000000#u64 := rfl
  have large : ¬ 1000#u64 > core.convert.num.FromU64U32.from core.num.U32.MAX := by decide
  evaluate [validate.hpcc.validate_config, waiting, wire, data, pace, good, acks, rate, large]

theorem state_accepted : validate.hpcc.validate_generator_state (generatorOf waiting 0#u64 0#u64 0#u64 0#u64 .Blocked)
    waiting 2#usize (Slice.new _) = ok none := by
  have good := valid_control_state_refines config 2#usize ⟨12500#u64, 12500#u64, 10000000000#u64, 0#u64, 4294967296#u64, 0#u32⟩
    (Slice.new _) (by decide)
  have good := good.trans (congrArg ok (show _ = true by decide))
  obtain ⟨z, rem, zv⟩ := u64_rem 0#u64 1000#u64 (by decide)
  obtain ⟨n, ceil, nv⟩ := u64_div_ceil 0#u64 1000#u64 (by decide)
  have zv : z = 0#u64 := UScalar.eq_of_val_eq (zv.trans (by decide))
  have nv : n = 0#u64 := UScalar.eq_of_val_eq (nv.trans (by decide))
  subst zv nv
  have none' : 0#u64 - 0#u64 = ok 0#u64 := minus64 (by decide)
  evaluate [validate.hpcc.validate_generator_state, validate.hpcc.validate_generator_counters,
    validate.hpcc.is_mtu_aligned, validate.hpcc.validate_generator_status, validate.hpcc.validate_generator_flags,
    hpcc.HpccGenerator.control_state, waiting, good, rem, ceil, none', core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq]

/-! ## The receiver -/

/-- The receiver after the first packet. -/
def receiver : image.RoceReceiverState where
  flow := 0#u64
  total_bytes := 3000#u64
  expected_psn := 1000#u64
  ack_every_packets := 1#u64
  packets_since_ack := 0#u64
  ack_size_bytes := 64#u64
  nack_interval_ns := 50000#u64
  last_nack := none
  duplicate_ack := true

theorem receiver_accepted : validate.hpcc.validate_receiver receiver waiting = ok none := by
  obtain ⟨z, rem, zv⟩ := u64_rem 1000#u64 1000#u64 (by decide)
  have zv : z = 0#u64 := UScalar.eq_of_val_eq (zv.trans (by decide))
  subst zv
  evaluate [validate.hpcc.validate_receiver, receiver, waiting, rem]

/-- The header of the third packet of the flow, which arrives after the first. -/
def third : hpcc.HpccDataHeader := ⟨2000#u64, 1626#u64, 1000#u32, false⟩

def data : image.PacketDescriptor where
  id := 60#u64
  flow := 0#u64
  size_bytes := 1016#u64
  ecn_marked := true
  kind := .HpccData third

/-- The third packet arrives and the second does not: the receiver answers with a NACK. -/
theorem out_of_order : ∃ step r', scalar.hpcc.receive_data 3#u64 8#u64 receiver data third 4000#u64 1#u64 5#u64 5#u64
    true false = ok (.Ok step, r', 2#u64, 6#u64, 6#u64, true) ∧
      step.feedback = some (dataReply data third 43#u64 1000#u64 64#u64 true) ∧ r'.expected_psn = 1000#u64 := by
  have bytes : core.convert.num.FromU64U32.from 1000#u32 = 1000#u64 := UScalar.eq_of_val_eq (by decide)
  have last : U64.checked_add 2000#u64 1000#u64 = some 3000#u64 := add64 (by decide)
  have same : 1000#u64 - 1000#u64 = ok 0#u64 := minus64 (by decide)
  have one : U64.checked_add 1#u64 1#u64 = some 2#u64 := add64 (by decide)
  evaluate [scalar.hpcc.receive_data, roce.receive, receiver, third, data, bytes, last, same, one, allocated,
    core.option.Option.is_none_or, roce.RoceReceiverAction.sends_feedback, dataReply,
    scalar.hpcc.receive_data.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
    image.PacketDescriptor.ecn_codepoint, image.PacketKind.is_data,
    image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq, image.EcnCodepoint.read_discriminant,
    roce.RoceReceiverAction.Insts.CoreCmpPartialEqRoceReceiverAction.eq, roce.RoceReceiverAction.read_discriminant]

/-! ## The gate -/

private def emptySets {T : Type} : Array (alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) 8#usize :=
  Array.repeat 8#usize ⟨[]⟩

/-- A host link with one credit of 64 bytes left. The next packet needs 16. -/
def link : image.HostPfcState where
  paused_by_controller := emptySets
  pause_parked := emptySets
  extra := some (.Credit ⟨1#u64, 100#u64, 64#u64⟩)

def descriptor : image.FlowDescriptor where
  id := 0#u64
  source := 3#u64
  target := 4#u64
  priority := 2#u8
  feedback_priority := 2#u8
  dctcp := false
  route := alloc.vec.Vec.new _
  reverse_route := alloc.vec.Vec.new _

/-- An image whose only flow is this one. -/
def net : image.SimulationImage where
  stop_time_ns := 1000000#u64
  nodes := alloc.vec.Vec.new _
  host_states := alloc.vec.Vec.new _
  switch_states := alloc.vec.Vec.new _
  flows := Witness.safeVec [descriptor]
  initial_packets := alloc.vec.Vec.new _
  links := alloc.vec.Vec.new _
  channels := alloc.vec.Vec.new _
  initial_events := alloc.vec.Vec.new _
  seed := 0#u64
  stage_joins := alloc.vec.Vec.new _
  seeded_all_to_alls := alloc.vec.Vec.new _
  stage_streams := Slice.new _
  spray := none

private theorem lookup {flows : Slice image.FlowDescriptor} (val : flows.val = [descriptor]) :
    scalar.indexed_lookup scalar.image_flow.closure.Insts.CoreOpsFunctionFnTupleShared2FlowDescriptorBool flows 0#u64
      0#u64 = ok (some descriptor) := by
  have zero : (UScalar.cast .Usize 0#u64).val = 0 := by simp
  have inside : (UScalar.cast .Usize 0#u64 : Usize) < Slice.len flows := by
    rw [UScalar.lt_equiv, slice_len_val, zero, val]; decide
  have read : Slice.index_usize flows (UScalar.cast .Usize 0#u64) = ok descriptor := by
    rw [slice_index_usize_eq _ _ (by rw [zero, val]; decide)]
    simp [val]
  unfold scalar.indexed_lookup Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  simp only [lift, bind_ok]
  rw [ite_eq_left inside, read, bind_ok]
  evaluate [scalar.image_flow.closure.Insts.CoreOpsFunctionFnTupleShared2FlowDescriptorBool.call, descriptor,
    event.FlowId.Insts.CoreCmpPartialEqFlowId.eq]

theorem priority : scalar.image_flow_priority net 0#u64 = ok (.Ok 2#u8) := by
  have found := lookup (flows := alloc.vec.Vec.deref net.flows) (by
    simp only [net, alloc.vec.Vec.deref, Slice.from_val]
    exact Witness.safeVec_val (xs := [descriptor]) (Nat.le_trans (by decide) two))
  unfold scalar.image_flow_priority scalar.image_flow
  simp only [found, bind_ok]
  evaluate [descriptor]

theorem gate_closed : ∃ g' link', scalar.hpcc.gate_tick 0#usize net 0#u64
    (generatorOf armed 0#u64 0#u64 0#u64 0#u64 .Scheduled) (disarmed armed) (some link) = ok (.Ok true, g', link') := by
  obtain ⟨o, wire, w⟩ := packet_wire_bytes_refines (disarmed armed) 0#u64
  have w : o = some 1016#u64 := some_of (n := 1016) (w.trans (by decide)) (by decide)
  subst w
  obtain ⟨n, ceil, nv⟩ := u64_div_ceil 1016#u64 64#u64 (by decide)
  have nv : n = 16#u64 := UScalar.eq_of_val_eq (nv.trans (by decide))
  subst nv
  obtain ⟨g', store⟩ := settle_sender_refines (generatorOf armed 0#u64 0#u64 0#u64 0#u64 .Blocked) (disarmed armed) flow_valid
    (by decide) (by decide)
  simp only [disarmed, armed, waiting, generatorOf] at store wire
  have set : (emptySets (T := Usize)).index_mut_usize (core.convert.num.FromUsizeU8.from 2#u8) =
      ok (⟨[]⟩, emptySets.set (core.convert.num.FromUsizeU8.from 2#u8)) := by
    obtain ⟨⟨x, back⟩, run, at', put⟩ := Protocols.success (Array.index_mut_usize_spec (emptySets (T := Usize))
      (core.convert.num.FromUsizeU8.from 2#u8) (by simp [emptySets]))
    rw [run, at', put]
    simp [emptySets, Array.repeat_val]
  have put : ∃ s b, alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      core.cmp.OrdUsize (⟨[]⟩ : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) 0#usize = ok (b, s) := by
    refine ⟨⟨[0#usize]⟩, true, ?_⟩
    evaluate [alloc.collections.btree.set.BTreeSet.insert, alloc.collections.btree.set.BTreeSet.units,
      Entries.insert, Entries.split, Entries.place]
  obtain ⟨s, b, put⟩ := put
  evaluate [scalar.hpcc.gate_tick, image.HostPfcState.link_tick_parts_mut, link, priority, armed, waiting, wire, store,
    image.CreditEgressState.packet_units, core.option.Option.unwrap_or, ceil, set, put]

/-! ## The theorems apply to these runs -/

example := pace_spec armed_holds rfl ticked
example := restart_spec held_holds held_restarts.choose_spec.choose_spec.choose_spec.1 held_restarts.choose_spec.choose_spec.choose_spec.2
example := start_spec waiting_holds rfl (by decide) (by decide) started
example := timeout_spec sent_holds sent_live timed_out.choose_spec.choose_spec.choose_spec
example := feedback_spec last_holds links_length last_replied.choose_spec.choose_spec.choose_spec.choose_spec.1
example := feedback_spec finished_holds links_length late_replied.choose_spec.choose_spec.choose_spec.choose_spec
example := feedback_spec second_holds links_length nack_replied.choose_spec.choose_spec.choose_spec.choose_spec
example : SenderHolds 2 (generatorOf waiting 0#u64 0#u64 0#u64 0#u64 .Blocked) waiting [] :=
  admitted config_accepted state_accepted
example : (senderOf (generatorOf waiting 0#u64 0#u64 0#u64 0#u64 .Blocked) waiting []).Whole (flowOf waiting) :=
  admitted_whole (by decide) state_accepted (by decide)
example := receive_spec (packet := data) rfl
  (show LeanGuard.Days.Roce.validReceiverState (RoceProof.receiverConfig receiver) (RoceProof.receiverState receiver) = true by decide) out_of_order.choose_spec.choose_spec.1
example := gate_spec armed_holds rfl gate_closed.choose_spec.choose_spec

end HpccProof.SenderWitness
