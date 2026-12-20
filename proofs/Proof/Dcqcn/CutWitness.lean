import Proof.Dcqcn.Admission
import Proof.Dcqcn.Bounds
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

private def initial : DcqcnGenerator :=
  ⟨⟨0#u64, 1000#u64, 1000#u64, 20000#u64, 10000000000#u64, 1#u64, 0#u128⟩,
    ⟨⟨10000000000#u64, 1000000000#u64, 20000000000#u64, 500000000#u64, 1000000000#u64,
      4611686018427387904#u64, 1000#u64, 4000#u64, 100000#u64, 1#u32, false⟩,
      9223372036854775808#u64, 10000000000#u64, 10000000000#u64,
      0#u64, 0#u64, 0#u64, 0#u32, false, false, false, false⟩, 64#u64⟩

private def generator : FlowGeneratorState :=
  ⟨0#u64, 0#u64, 0#u64, ⟨.Scheduled, 0#u64, 0#u64⟩, 3396033057391328846#u64,
    ⟨0#u64, 0#u64, 0#u64⟩, .Dcqcn initial⟩

private def packet (id : PayloadId) : Result (Option PacketDescriptor) :=
  ok (if id.val = 0 then some ⟨0#u64, 0#u64, 1000#u64, false, .Data⟩ else none)

private def timers (key : PayloadId × U64) : Result Usize :=
  ok (if key.1.val = 0 ∧ key.2.val = 0 then 1#usize else 0#usize)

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
  have admitted : Admitted generator initial 500000#u64 := by
    refine ⟨rfl, ?_, ?_, rfl, rfl, ?_, fun _ => ?_, ?_, fun _ => ?_, ?_⟩
    all_goals try unfold DcqcnHostSpec.Room
    all_goals decide +kernel
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, admitted, ?_⟩
  · simp only [SourceProof.sender, SourceProof.quanta, admitted.den, Nat.cast_one, one_mul]
    rfl
  · exact ⟨⟨0#u64, 0#u64, 1000#u64, false, .Data⟩, rfl, rfl, rfl, rfl, rfl, rfl, 0, rfl⟩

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

/-- A one-packet run cut at 1 ns after a tick at 0. The closing credit
fits in u128 but a second maximum deposit would overflow. -/
theorem frozen_cut :
    let r := 18000000000000000000#u64
    let dt := 10000000000000000000#u64
    let c := {initial.controller.config with initial_rate_bps := r, maximum_rate_bps := r}
    let d : DcqcnGenerator :=
      ⟨⟨0#u64, dt, 1000#u64, 1000#u64, r, 1#u64, 179999999999999999999999992000000000000#u128⟩,
        { initial.controller with config := c, current_rate_bps := r, target_rate_bps := r }, 64#u64⟩
    let g : FlowGeneratorState :=
      ⟨0#u64, 1#u64, 1000#u64, ⟨.Finished, 0#u64, 0#u64⟩, 5681097222202067744#u64,
        ⟨0#u64, 0#u64, 0#u64⟩, .Dcqcn d⟩
    Admitted g d 500000#u64 ∧
      d.rate.credit_quanta.val = r.val * dt.val - 1000 * 8 * 1000000000 ∧
      2^128 - 1 < d.rate.credit_quanta.val + r.val * dt.val := by
  refine ⟨⟨rfl, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try unfold DcqcnHostSpec.Room
  all_goals try unfold DcqcnHostSpec.InWindow
  all_goals decide +kernel

end DcqcnWitness
