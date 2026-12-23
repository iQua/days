import Proof.Dispatch.OnSpec.SourceStep
import Proof.Dispatch.OnSpec.SourceRate
import Proof.Dispatch.SwiftImageWitness
import Proof.Accept.Images.Constant

/-! # Two images meet the premises about the sources with fixed times and rates

`constant` is the image that the compiler makes of `tests/accept/Constant.toml`: one source that sends 4000 bytes in packets of
1000 bytes, one each 1000 ns. The LPs, links and flows are those of [SmallSwiftImage.lean](../SmallSwiftImage.lean).

The compiler makes no source with a fixed rate. `rated` is an image written by hand with such a source: 10/3 Gbit/s in ticks of
1000 ns, 1250 bytes in packets of 1000 bytes, as the test `tests/leanguard_capture_transport.rs` has it. Each check runs on the
extracted code of the validator and returns `Ok`. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start

namespace DispatchProof.Small.Source

/-- A host with one sender, which the compiler made from the first host of `Swift.compiled`. -/
def sending (g : image.FlowGeneratorState) : image.HostState :=
  { egress_link := 0#u64, queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false, generators := vec [g] (by simp), stages := vec [],
    tcp_receivers := slice [], dcqcn_receivers := none, roce_receivers := none, roce_selective := none, swift_receivers := none, pfc := none,
    next_origin_seq := 1#u64, next_payload_seq := 1#u64, sourced_packets := 0#u64, departed_packets := 0#u64, received_packets := 0#u64 }

def idle : image.HostState :=
  { egress_link := 1#u64, queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false, generators := vec [], stages := vec [],
    tcp_receivers := slice [], dcqcn_receivers := none, roce_receivers := none, roce_selective := none, swift_receivers := none, pfc := none,
    next_origin_seq := 0#u64, next_payload_seq := 0#u64, sourced_packets := 0#u64, departed_packets := 0#u64, received_packets := 0#u64 }

def shape : image.ConstantGenerator :=
  { first_departure_ns := 0#u64, interval_ns := 1000#u64, packet_size_bytes := 1000#u64, termination := .Bytes 4000#u64 }

def source : image.FlowGeneratorState :=
  { flow := 0#u64, packets_emitted := 0#u64, bytes_emitted := 0#u64,
    next_emission := { status := .Scheduled, departure_time_ns := 0#u64, payload := 0#u64 }, rng_state := 4939558372875889712#u64,
    feedback := { arrivals := 0#u64, outstanding_bytes := 0#u64, unacknowledged_bytes := 0#u64 }, kind := .Constant shape }

/-- The first packet, or the token of the first tick. -/
def packet : image.PacketDescriptor := { id := 0#u64, flow := 0#u64, size_bytes := 1000#u64, ecn_marked := false, kind := .Data }

/-- **The compiled image**, with a constant source. -/
def constant : image.SimulationImage :=
  { stop_time_ns := 100000#u64, nodes := vec Swift.nodes, host_states := vec [sending source, idle], switch_states := vec Swift.switches,
    flows := vec Swift.flows, initial_packets := vec [packet], links := vec Swift.links,
    channels := vec [
      { source := 0#u64, target := 3#u64, link := 0#u64, event_kind := .RemoteArrival, min_delay_ns := 1000#u64 },
      { source := 3#u64, target := 4#u64, link := 3#u64, event_kind := .RemoteArrival, min_delay_ns := 1000#u64 },
      { source := 4#u64, target := 1#u64, link := 4#u64, event_kind := .RemoteArrival, min_delay_ns := 1000#u64 }],
    initial_events := vec [
      { key := { time_ns := 0#u64, phase := 0#u16, origin_node := 0#u64, origin_seq := 0#u64 }, target := 0#u64, kind := .PacketArrival,
        payload := 0#u64 }],
    seed := 16#u64, stage_joins := vec [], seeded_all_to_alls := vec [], stage_streams := slice [], spray := none }

def bucket (credit : U128) : image.RateGenerator :=
  { first_pacing_time_ns := 0#u64, pacing_interval_ns := 1000#u64, packet_size_bytes := 1000#u64, total_bytes := 1250#u64,
    rate_numerator_bits_per_second := 10000000000#u64, rate_denominator := 3#u64, credit_quanta := credit }

/-- The source after `n` ticks without a packet, at 0, 1000 and 2000 ns. -/
def pacer (status : image.GeneratorStatus) (time : U64) (credit : U128) : image.FlowGeneratorState :=
  { source with next_emission := { status := status, departure_time_ns := time, payload := 0#u64 }, kind := .Rate (bucket credit) }

/-- An image with a rate source, written by hand. -/
def rated : image.SimulationImage :=
  { constant with
    host_states := vec [sending (pacer .Blocked 0#u64 0#u128), idle]
    initial_events := vec [
      { key := { time_ns := 0#u64, phase := 1#u16, origin_node := 0#u64, origin_seq := 0#u64 }, target := 0#u64, kind := .PacingTimer,
        payload := 0#u64 }] }

/-- Decide a fact about the lists of the images. -/
local macro "look" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (config := {maxSteps := 1000000, decide := true, failIfUnchanged := false}) [constant, rated, vec_val, slice_val', sending, idle,
    source, pacer, packet, $ls,*] $[$loc]?)

set_option maxHeartbeats 400000

/-- A function of the validator that always returns `t`. -/
def always {S T : Type} (t : T) : core.ops.function.Fn Unit S T := ⟨⟨⟨fun _ _ => ok t⟩, fun s _ => ok (t, s)⟩, fun _ _ => ok t⟩

theorem alone {im : image.SimulationImage} {g : image.FlowGeneratorState} (hosts : im.host_states.val = [sending g, idle]) :
    HostArm.OneSender im := by
  intro i j s s' p q g₁ g₂ one two at1 at2 _
  rw [hosts] at one two
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq, Option.some.injEq] at one two <;> subst one two
  · rcases p with _ | p <;> rcases q with _ | q <;> simp [sending, vec_val] at at1 at2 ⊢
  all_goals simp [idle, vec_val] at at1 at2

theorem flat {im : image.SimulationImage} {g : image.FlowGeneratorState} (hosts : im.host_states.val = [sending g, idle]) : OnSpec.Unstaged im := by
  intro s mem
  rw [hosts] at mem
  rintro ⟨w, is⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · simp [sending, vec_val] at is
  · obtain rfl := List.mem_singleton.mp mem; simp [idle, vec_val] at is

/-- **The compiled image passes the checks of its constant source.** -/
theorem constants : OnSpec.Constants constant := by
  constructor
  · intro s ms _ g mg c kind
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    cases kind
    refine ⟨?_, 4#u64, ?_, Unit, Unit, always (some packet), always 1#usize, (), (), true, ?_⟩
    · evaluate [shape]
    · evaluate [shape]
    · evaluate [shape, packet, always, constant]
  · intro q mq _ s ms _ g mg c kind _
    look [] at mq ms
    subst mq
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    cases kind
    rfl

/-- The image is the one that `tests/accept_images.rs` writes. -/
theorem constant_compiled : constant = Accept.Constant.compiled := rfl

/-- The shipped step of this source at its first departure returns, and the next packet leaves 1000 ns later. -/
theorem constant_returns : ∃ d g seq, scalar.source.constant 0#u64 6#u64 100000#u64 ⟨⟨0#u64, 0#u16, 0#u64, 0#u64⟩, 0#u64, .PacketArrival, 0#u64⟩
    packet source 1#u64 = ok (.Ok (some (d, 1000#u64)), g, seq) := by
  evaluate [source, shape, packet]

/-- **The premises of `emitters_steady` about the image hold together.** -/
theorem constant_premises : OnSpec.Constants constant ∧ OnSpec.Silent constant ∧ HostArm.OneSender constant ∧ OnSpec.Unstaged constant :=
  ⟨constants, fun q mq notice => (by look [] at mq; subst mq; cases notice), alone (g := source) (by look []), flat (g := source) (by look [])⟩

/-- What the checks of the credit give, with the numbers of the caller. -/
private theorem credit (r : image.RateGenerator) (s t c m e : U128) (one : r.rate_denominator.val * 1000000000 = s.val)
    (two : r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val = t.val) (three : r.packet_size_bytes.val * 8 * s.val = c.val)
    (cheap : ¬t > c) (less : c.val - 1 = m.val) (sum : m.val + t.val = e.val) : validate.source.rate_credit r = ok (.Ok ⟨s, t⟩) := by
  obtain ⟨scale, hs, vs⟩ := SourceProof.scale_spec r.rate_denominator
  obtain ⟨tick, ht, vt⟩ := SourceProof.tick_spec r.rate_numerator_bits_per_second r.pacing_interval_ns
  obtain rfl : scale = s := UScalar.eq_of_val_eq (vs.trans one)
  obtain rfl : tick = t := UScalar.eq_of_val_eq (vt.trans two)
  obtain ⟨o, hc, vc⟩ := SourceProof.cost_spec r.packet_size_bytes scale
  have fits := c.hBounds
  cases o with
  | none => exfalso; simp at vc fits; omega
  | some cost =>
  obtain rfl : cost = c := UScalar.eq_of_val_eq (vc.trans three)
  have below : core.num.U128.saturating_sub cost 1#u128 = m := UScalar.eq_of_val_eq (by rw [SourceProof.saturating128]; simpa using less)
  have added := U128.checked_add_bv_spec m tick
  cases sums : U128.checked_add m tick with
  | none => exfalso; rw [sums] at added; have := e.hBounds; simp at added this; omega
  | some z =>
  unfold validate.source.rate_credit
  simp only [hs, ht, hc, below, sums, lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.is_none, cheap, ite_false]
  rfl

private theorem shaped : validate.source.rate_shape (bucket 0#u128) 0#u64 = ok (.Ok ⟨3000000000#u128, 10000000000000#u128⟩) := by
  have := credit (bucket 0#u128) 3000000000#u128 10000000000000#u128 24000000000000#u128 23999999999999#u128 33999999999999#u128
    (by simp [bucket]) (by simp [bucket]) (by simp [bucket]) (by simp) (by simp) (by simp)
  have g : validate.source.gcd (bucket 0#u128).rate_numerator_bits_per_second (bucket 0#u128).rate_denominator = ok 1#u64 := by
    evaluate [bucket]
  unfold validate.source.rate_shape
  rw [this, g]
  simp [bucket]

private theorem costs : scalar.paced_packet_cost 1000#u64 3000000000#u128 = ok (some 24000000000000#u128) := by
  obtain ⟨o, hc, vc⟩ := SourceProof.cost_spec 1000#u64 3000000000#u128
  cases o with
  | none => exfalso; simp at vc
  | some c => rw [hc]; obtain rfl : c = 24000000000000#u128 := UScalar.eq_of_val_eq (by rw [vc]; simp); rfl

private theorem gains : U128.checked_add 0#u128 10000000000000#u128 = some 10000000000000#u128 := by
  have h := U128.checked_add_bv_spec 0#u128 10000000000000#u128
  cases e : U128.checked_add 0#u128 10000000000000#u128 with
  | none => rw [e] at h; simp at h
  | some z => rw [e] at h; exact congrArg some (UScalar.eq_of_val_eq (by rw [h.2.1]; simp))

private theorem head : core.cmp.impls.OrdU64.min 1000#u64 1250#u64 = 1000#u64 := rfl

private theorem token : validate.source.rate_token (always (some packet)) (always 1#usize) (pacer .Blocked 0#u64 0#u128) (bucket 0#u128)
    ⟨3000000000#u128, 10000000000000#u128⟩ 1250#u64 () () = ok (.Ok ()) := by
  unfold validate.source.rate_token
  simp only [always, bucket, head, lift, bind_ok]
  simp only [packet, costs, gains, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  evaluate [pacer, source]

private theorem checked : validate.source.rate (always (some packet)) (always 1#usize) (pacer .Blocked 0#u64 0#u128) (bucket 0#u128)
    100000#u64 () () = ok (.Ok true) := by
  unfold validate.source.rate
  rw [show (pacer .Blocked 0#u64 0#u128).bytes_emitted = 0#u64 from rfl, shaped]
  have left : (bucket 0#u128).total_bytes - 0#u64 = ok 1250#u64 := by evaluate [bucket]
  have status : validate.source.rate_status (pacer .Blocked 0#u64 0#u128).next_emission.status 1250#u64 = ok (.Ok true) := by
    evaluate [pacer]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, left, status, token, ite_true]


private theorem gains_again : U128.checked_add 10000000000000#u128 10000000000000#u128 = some 20000000000000#u128 := by
  have h := U128.checked_add_bv_spec 10000000000000#u128 10000000000000#u128
  cases e : U128.checked_add 10000000000000#u128 10000000000000#u128 with
  | none => rw [e] at h; simp at h
  | some z => rw [e] at h; exact congrArg some (UScalar.eq_of_val_eq (by rw [h.2.1]; simp))

private theorem scaled : scalar.pacing_credit_scale 3#u64 = ok (some 3000000000#u128) := by
  obtain ⟨o, run, is⟩ := SourceProof.scale_spec 3#u64
  rw [run]; obtain rfl : o = 3000000000#u128 := UScalar.eq_of_val_eq (by rw [is]; simp); rfl

private theorem ticked : scalar.pacing_tick_credit 10000000000#u64 1000#u64 = ok (some 10000000000000#u128) := by
  obtain ⟨o, run, is⟩ := SourceProof.tick_spec 10000000000#u64 1000#u64
  rw [run]; obtain rfl : o = 10000000000000#u128 := UScalar.eq_of_val_eq (by rw [is]; simp); rfl

/-- **The shipped tick at 0 ns.** The bucket gets the credit of one interval. This does not pay for the packet, so nothing leaves, and the
    next tick comes at 1000 ns. -/
theorem rate_returns : ∃ t g, scalar.source.rate 0#u64 6#u64 100000#u64 ⟨⟨0#u64, 1#u16, 0#u64, 0#u64⟩, 0#u64, .PacingTimer, 0#u64⟩
    packet (pacer .Blocked 0#u64 0#u128) 1#u64 0#u64 = ok (.Ok t, g, 1#u64, 0#u64) ∧ t.emitted = false ∧ t.next = some (0#u64, 1000#u64) ∧
    g = pacer .Blocked 1000#u64 10000000000000#u128 := by
  have spent : scalar.source.spend 0#u64 0#u128 10000000000000#u128 3000000000#u128 1000#u64 = ok (.Ok false, 10000000000000#u128) := by
    unfold scalar.source.spend
    simp only [costs, gains, lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    simp
  have more : scalar.source.successor 0#u64 6#u64 100000#u64 ⟨⟨0#u64, 1#u16, 0#u64, 0#u64⟩, 0#u64, .PacingTimer, 0#u64⟩ packet
      (pacer .Blocked 0#u64 0#u128) (bucket 10000000000000#u128) 3000000000#u128 10000000000000#u128 false 1#u64 =
      ok (.Ok ⟨some (0#u64, 1000#u64), none, false⟩, pacer .Blocked 1000#u64 0#u128, 1#u64) := by
    unfold scalar.source.successor
    simp only [show packet.size_bytes = 1000#u64 from rfl, costs, show (bucket 10000000000000#u128).credit_quanta = 10000000000000#u128 from rfl, gains_again]
    evaluate [bucket, pacer, source, packet]
  have size : scalar.source.next_packet packet 1000#u64 1250#u64 0#u64 = ok (.Ok ()) := by evaluate [packet]
  simp only [bucket, pacer, source, packet] at more size ⊢
  refine ⟨⟨false, some (0#u64, 1000#u64), none, false, ⟨⟨0#u64, 1#u16, 0#u64, 0#u64⟩, 0#u64, 0#u64, 0#u64, 100000#u64, 1000#u64,
    ⟨1000#u64, 1000#u64, 1250#u64, 10000000000#u64, 3#u64⟩, ⟨0#u64, 0#u64, 0#u128, .Blocked, 0#u64⟩,
    ⟨0#u64, 0#u64, 10000000000000#u128, .Blocked, 1000#u64⟩⟩⟩, _, ?_, rfl, rfl, rfl⟩
  unfold scalar.source.rate
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus,
    image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, event.PayloadId.Insts.CoreCmpPartialEqPayloadId,
    event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, image.GeneratorStatus.read_discriminant, size, scaled, ticked, spent, more, lift, bind_ok,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, bne_self_eq_false, decide_true, more, bind_ok]
  simp [more]

/-- **The image passes the checks of its rate source.** -/
theorem rates : OnSpec.Rates rated := by
  intro s ms _ g mg r kind
  look [] at ms
  rcases ms with rfl | rfl <;> look [] at mg
  subst mg
  cases kind
  refine ⟨2#u64, ?_, Unit, Unit, always (some packet), always 1#usize, (), (), true, ?_⟩
  · evaluate [bucket, U128.checked_mul, core.option.Option.map]
  · exact checked

/-- **The premises of `meters_steady` about the image hold together.** -/
theorem rate_premises : OnSpec.Rates rated ∧ OnSpec.Silent rated ∧ OnSpec.Unstaged rated :=
  ⟨rates, fun q mq notice => (by look [] at mq; subst mq; cases notice), flat (g := pacer .Blocked 0#u64 0#u128) (by look [])⟩

end DispatchProof.Small.Source
