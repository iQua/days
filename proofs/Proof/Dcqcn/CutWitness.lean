import Proof.Dcqcn.Admission
import Proof.Dcqcn.Bounds
import Proof.Dispatch.Evaluate
import Proof.Dcqcn.Join
import Proof.Dcqcn.Witness

/-! The real one-flow run from tests/dcqcn_witness.rs. The sender and
controller values come from the CI capture. The two origin sequences
and payloads for feedback and the timer origin sequences below come
from the same configuration's dcqcn.csv and dcqcn_cnp_arrivals.csv.
The Rust capture does not include these dispatch columns. -/

namespace DcqcnWitness

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image DcqcnProof
open LeanGuard.Days.DcqcnEventLog

open RustTime.dcqcn

private def fresh (c : DcqcnControllerConfig) : DcqcnController :=
  ⟨c, 9223372036854775808#u64, c.initial_rate_bps, c.initial_rate_bps,
    0#u64, 0#u64, 0#u64, 0#u32, false, false, false, false⟩

def initial : DcqcnGenerator :=
  ⟨⟨0#u64, 1000#u64, 1000#u64, 20000#u64, 10000000000#u64, 1#u64, 0#u128⟩,
    fresh ⟨10000000000#u64, 1000000000#u64, 20000000000#u64, 500000000#u64, 1000000000#u64,
      4611686018427387904#u64, 1000#u64, 4000#u64, 100000#u64, 1#u32, false⟩, 64#u64⟩

def generator : FlowGeneratorState :=
  ⟨0#u64, 0#u64, 0#u64, ⟨.Scheduled, 0#u64, 0#u64⟩, 3396033057391328846#u64,
    ⟨0#u64, 0#u64, 0#u64⟩, .Dcqcn initial⟩

private def packet (id : PayloadId) : Result (Option PacketDescriptor) :=
  ok (if id.val = 0 then some ⟨0#u64, 0#u64, 1000#u64, false, .Data⟩ else none)

private def timers (key : PayloadId × U64) : Result Usize :=
  ok (if key.1.val = 0 ∧ key.2.val = 0 then 1#usize else 0#usize)

private theorem fresh_checked (c : DcqcnControllerConfig)
    (valid : LeanGuard.Days.Dcqcn.validConfig (cfg c)) :
    c.validate = ok (.Ok ()) ∧ validate.dcqcn.controller_state (fresh c) = ok (.Ok ()) := by
  have cv := validate_refines c
  rw [ite_eq_left valid] at cv
  refine ⟨cv, ?_⟩
  obtain ⟨v, eq, hv⟩ := rate_floor_refines c
  have steps := (config_bounds valid).2.2.2.2
  obtain ⟨n, hn, vn⟩ := success (U32.add_spec (x := c.fast_recovery_steps) (y := 1#u32)
    (by rw [U32.max_eq, show (1#u32).val = 1 from rfl]; omega))
  simp only [fresh, validate.dcqcn.controller_state, DcqcnController.validate_state, cv,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    alpha_one_eq, hn, DcqcnController.pristine, eq, gt_iff_lt, UScalar.lt_equiv, vn, hv]
  simp [LeanGuard.Days.Dcqcn.validConfig, cfg] at valid
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    DcqcnController.Insts.CoreCmpPartialEqDcqcnController.eq,
    DcqcnControllerConfig.Insts.CoreCmpPartialEqDcqcnControllerConfig.eq]
  simp only [LeanGuard.Days.Dcqcn.rateFloor, cfg]
  split_ifs <;> grind only

/-- Run the extracted admission check on the captured initial state. -/
theorem initial_accepted :
    validate.dcqcn.sender (BuiltinFn _ _) (BuiltinFn _ _) generator initial
      500000#u64 packet timers = ok (.Ok true) := by
  obtain ⟨valid_initial, controller_initial⟩ :=
    fresh_checked initial.controller.config (by decide +kernel)
  change validate.dcqcn.controller_state initial.controller = ok (.Ok ()) at controller_initial
  obtain ⟨sc, esc, vsc⟩ := SourceProof.scale_spec initial.rate.rate_denominator
  obtain ⟨v, ev, vv⟩ := SourceProof.tick_spec initial.controller.current_rate_bps
    initial.rate.pacing_interval_ns
  obtain ⟨t, et, vt⟩ := remaining_eq generator initial.rate.pacing_interval_ns 500000#u64
    (by decide +kernel)
  obtain ⟨left, eleft, vleft, -⟩ := success
    (U64.sub_spec (x := initial.rate.total_bytes) (y := generator.bytes_emitted) (by decide +kernel))
  have room : validate.dcqcn.credit_room initial.rate.credit_quanta
      initial.controller.config.maximum_rate_bps initial.rate.pacing_interval_ns t = ok true := by
    rw [credit_room_eq, vt, U128.max_eq]
    exact congrArg ok (by decide +kernel)
  obtain ⟨diff, ediff, vdiff, -⟩ := success (U64.sub_spec
    (x := generator.next_emission.departure_time_ns) (y := initial.rate.first_pacing_time_ns)
    (by decide +kernel))
  obtain ⟨m, em, vm⟩ := success (U64.rem_spec diff (y := initial.rate.pacing_interval_ns)
    (by decide +kernel))
  have mod0 : m = 0#u64 := UScalar.eq_of_val_eq (by rw [vm, vdiff]; rfl)
  have leftSize : left = 20000#u64 := UScalar.eq_of_val_eq (by rw [vleft]; rfl)
  have size : core.cmp.impls.OrdU64.min initial.rate.packet_size_bytes 20000#u64 = 1000#u64 :=
    UScalar.eq_of_val_eq (by rw [core.cmp.impls.OrdU64.min_val]; rfl)
  obtain ⟨o, eco, co⟩ := SourceProof.cost_spec 1000#u64 sc
  cases o with
  | none =>
    simp only [U128.max_eq, vsc] at co
    exact False.elim ((by decide +kernel : ¬ (2 ^ 128 - 1 < 1000 * 8 * (1 * 1000000000))) co)
  | some cost =>
  have add := U128.checked_add_bv_spec initial.rate.credit_quanta v
  cases eadd : U128.checked_add initial.rate.credit_quanta v with
  | none =>
    rw [eadd, U128.max_eq, vv] at add
    exact False.elim ((by decide +kernel : ¬ (2 ^ 128 - 1 < 0 + 10000000000 * 1000)) add)
  | some sum =>
  rw [eadd] at add
  have fits : sum ≥ cost := by
    simp only [vsc] at co
    rw [ge_iff_le, UScalar.le_equiv, add.2.1, vv, co]
    decide +kernel
  have counts : validate.source.rate_remaining generator initial.rate = ok (.Ok 20#u64) := by
    evaluate [generator, initial, U128.checked_mul, core.option.Option.map]
  simp only [validate.dcqcn.sender, valid_initial, controller_initial, esc, ev, et, room,
    eleft, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
    SourceProof.status_eq, SourceProof.ne_status, SourceProof.ne_flow, SourceProof.plain_data_eq,
    counts, size, lift, eco, eadd, fits, ediff, em, mod0, leftSize]
  simp [initial, generator, packet, timers, BuiltinFn, SourceProof.status, SourceProof.isData, fresh]

/-- The CI capture starts with an admitted generator and the required token. -/
theorem initial_admitted :
    let first := captured.steps[0]
    cfg initial.controller.config = cfgOf captured.config ∧
      state initial.controller = stateOf first.record 5 ∧
      pace initial.rate = pacingOf captured.pacer ∧
      SourceProof.sender generator initial.rate = senderOf first.s ∧
      SourceProof.next generator.next_emission = nextOf first.s ∧
      captured.stop = (500000#u64).val ∧
      Admitted generator initial 500000#u64 ∧
      Token (BuiltinFn _ _) (BuiltinFn _ _) packet timers generator initial := by
  have ⟨admitted, pending⟩ := sender_admitted _ _ _ _ generator initial 500000#u64 true
    rfl (by intro; decide +kernel) initial_accepted
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, admitted, (pending rfl).2⟩
  simp only [SourceProof.sender, SourceProof.quanta, admitted.den, Nat.cast_one, one_mul]
  rfl

private def logged (s : Step) (seq : Nat) : Row :=
  let a := s.record
  let phase := if s.feedback then 0 else 1
  ⟨⟨a[0]! - phase, phase, if s.feedback then 2 else 0, seq⟩,
    0, 0, if s.feedback then .feedback else .tick, a[0]!, a[1]! == 1,
    ⟨a[2]!, a[3]!, a[4]!⟩, cfgOf captured.config, stateOf a 5, stateOf a 16, 0⟩

private def rows : List Row :=
  List.zipWith logged captured.steps
    [0, 2, 1, 5, 9, 13, 17, 21, 25, 29, 33, 37, 5, 41, 45, 49, 53, 57, 61, 65, 69, 73]

private def cnps : List CnpArrival := [⟨858, 0, 1, 2⟩, ⟨10858, 0, 7, 3⟩]

private theorem accepted (x : Except String Unit) (h : x.toOption.isSome = true) :
    x = .ok () := by
  cases x with
  | ok u => cases u; rfl
  | error => contradiction

/-- The 22 dispatched rows and both CNPs pass the real joint checker. -/
theorem logs_checked : rows.length = captured.steps.length ∧ checkTrace rows cnps = .ok () := by
  have replay : checkRows rows = .ok () := accepted _ (by decide +kernel)
  rw [checkTrace, replay]
  refine ⟨rfl, (Trace.join_iff rows cnps).mpr ⟨accepted _ (by decide +kernel), ?_, ?_, ?_⟩⟩
  · decide +kernel
  · simp only [cnps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel
  · intro k
    have pairs : ((rows.filter (fun w => w.kind = .feedback && Trace.unreliable rows w.flowId)).map
        fun w => (w.key.timeNs, w.flowId)) =
        ((cnps.filter (fun x => (Trace.freeze rows x.flowId).all (x.timeNs ≤ ·))).map
          fun x => (x.timeNs, x.flowId)) := by decide +kernel
    have eq := congrArg (List.countP (· == k)) pairs
    simp only [List.countP_map, List.countP_filter, Function.comp_def] at eq
    simpa only [Bool.and_comm] using eq

/-- At the forecast rate the full window covers 20 sends and only
19 successor descriptors. The first descriptor exists initially. -/
theorem forecast :
    let r := { initial.rate with
      rate_numerator_bits_per_second := initial.controller.config.maximum_rate_bps }
    let rate := SourceProof.rspec r
    let s := SourceProof.sender generator r
    let packets := captured.steps[21].t[0]!
    rate.RemainingTicks s 20 ∧ DcqcnHostSpec.Packets rate s 501 packets ∧
      DcqcnHostSpec.Allocations rate s (SourceProof.next generator.next_emission)
        captured.stop (packets - 1) := by
  let r := { initial.rate with
    rate_numerator_bits_per_second := initial.controller.config.maximum_rate_bps }
  obtain ⟨ticks, count, alloc⟩ := Bounds.generator r generator 500000#u64
    (by change 0 < 1000; decide) (by change 0 < 1; decide)
    (by change 0 < 20000000000; decide) (by change 0 < 1000; decide)
  have cast {P : ℕ → Prop} {n m : ℕ} (h : P n) (e : n = m) : P m := e ▸ h
  refine ⟨cast (P := (SourceProof.rspec r).RemainingTicks (SourceProof.sender generator r)) ticks ?_,
    cast (P := DcqcnHostSpec.Packets (SourceProof.rspec r) (SourceProof.sender generator r) 501)
      (count 501).1 ?_,
    cast (P := DcqcnHostSpec.Allocations (SourceProof.rspec r) (SourceProof.sender generator r)
      (SourceProof.next generator.next_emission) (500000#u64).val) alloc ?_⟩
  all_goals dsimp only [r]
  all_goals decide +kernel

private def extreme : DcqcnGenerator :=
  let rate := 18000000000000000000#u64
  let c := {initial.controller.config with initial_rate_bps := rate, maximum_rate_bps := rate}
  ⟨⟨0#u64, 10000000000000000000#u64, 1000#u64, 1000#u64, rate, 1#u64,
    179999999999999999999999992000000000000#u128⟩, fresh c, 64#u64⟩

private def finished : FlowGeneratorState :=
  ⟨0#u64, 1#u64, 1000#u64, ⟨.Finished, 0#u64, 0#u64⟩, 5681097222202067744#u64,
    ⟨0#u64, 0#u64, 0#u64⟩, .Dcqcn extreme⟩

/-- The validator makes no packet or timer query for the finished sender. -/
theorem frozen_accepted (lookup : PayloadId → Result (Option PacketDescriptor))
    (events : PayloadId × U64 → Result Usize) :
    validate.dcqcn.sender (BuiltinFn _ _) (BuiltinFn _ _) finished extreme
      500000#u64 lookup events = ok (.Ok false) := by
  obtain ⟨cv, ctrl⟩ := fresh_checked extreme.controller.config (by decide +kernel)
  change validate.dcqcn.controller_state extreme.controller = ok (.Ok ()) at ctrl
  obtain ⟨_, sc, -⟩ := SourceProof.scale_spec extreme.rate.rate_denominator
  obtain ⟨_, ev, -⟩ := SourceProof.tick_spec extreme.controller.current_rate_bps
    extreme.rate.pacing_interval_ns
  obtain ⟨t, et, vt⟩ := remaining_eq finished extreme.rate.pacing_interval_ns 500000#u64
    (by decide +kernel)
  obtain ⟨left, eleft, vleft, -⟩ := success
    (U64.sub_spec (x := extreme.rate.total_bytes) (y := finished.bytes_emitted) (by decide +kernel))
  have zero : left = 0#u64 := UScalar.eq_of_val_eq (by rw [vleft]; rfl)
  have room : validate.dcqcn.credit_room extreme.rate.credit_quanta
      extreme.controller.config.maximum_rate_bps extreme.rate.pacing_interval_ns t = ok true := by
    rw [credit_room_eq, vt, U128.max_eq]
    exact congrArg ok (by decide +kernel)
  have counts : validate.source.rate_remaining finished extreme.rate = ok (.Ok 0#u64) := by
    evaluate [finished, extreme, U128.checked_mul, core.option.Option.map]
  simp only [validate.dcqcn.sender, cv, ctrl, sc, ev, et, room, eleft, zero, counts,
    bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
    SourceProof.status_eq, SourceProof.ne_status]
  simp [extreme, finished, fresh, SourceProof.status]

/-- A one-packet run cut at 1 ns after a tick at 0. The closing credit
fits in u128 but a second maximum deposit would overflow. -/
theorem frozen_cut :
    let r := extreme.controller.config.maximum_rate_bps
    let dt := extreme.rate.pacing_interval_ns
    Admitted finished extreme 500000#u64 ∧
      extreme.rate.credit_quanta.val = r.val * dt.val - 1000 * 8 * 1000000000 ∧
      2^128 - 1 < extreme.rate.credit_quanta.val + r.val * dt.val := by
  have admitted := (sender_admitted _ _ _ _ finished extreme 500000#u64 false rfl
    (by intro h; cases h) (frozen_accepted packet timers)).1
  exact ⟨admitted, by decide +kernel, by decide +kernel⟩

end DcqcnWitness
