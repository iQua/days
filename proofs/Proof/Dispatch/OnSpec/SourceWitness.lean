import Proof.Dispatch.OnSpec.SourceSound
import Proof.Dispatch.SwiftImageWitness
import Proof.Accept.Images.Constant

/-! # A compiled image meets the premises about its constant source

`constant` is the image that the compiler makes of `tests/accept/Constant.toml`: one source that sends 4000 bytes in packets of
1000 bytes, one each 1000 ns. The LPs, links and flows are those of [SmallSwiftImage.lean](../SmallSwiftImage.lean). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start

namespace DispatchProof.Small.Source

/-- A host with one sender, which the compiler made from the first host of `Swift.compiled`. -/
def sending (g : image.FlowGeneratorState) : image.HostState :=
  { egress_link := 0#u64, queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false, generators := vec [g] (by simp), stages := vec [],
    tcp_receivers := .Plain (slice []), roce_receivers := none, roce_selective := none, swift_receivers := none, pfc := none,
    next_origin_seq := 1#u64, next_payload_seq := 1#u64, sourced_packets := 0#u64, departed_packets := 0#u64, received_packets := 0#u64 }

def idle : image.HostState :=
  { egress_link := 1#u64, queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false, generators := vec [], stages := vec [],
    tcp_receivers := .Plain (slice []), roce_receivers := none, roce_selective := none, swift_receivers := none, pfc := none,
    next_origin_seq := 0#u64, next_payload_seq := 0#u64, sourced_packets := 0#u64, departed_packets := 0#u64, received_packets := 0#u64 }

def shape : image.ConstantGenerator :=
  { first_departure_ns := 0#u64, interval_ns := 1000#u64, packet_size_bytes := 1000#u64, termination := .Bytes 4000#u64 }

def source : image.FlowGeneratorState :=
  { flow := 0#u64, packets_emitted := 0#u64, bytes_emitted := 0#u64,
    next_emission := { status := .Scheduled, departure_time_ns := 0#u64, payload := 0#u64 }, rng_state := 4939558372875889712#u64,
    feedback := { arrivals := 0#u64, outstanding_bytes := 0#u64, unacknowledged_bytes := 0#u64 }, kind := .Constant shape }

/-- The first packet. -/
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

/-- Decide a fact about the lists of the image. -/
local macro "look" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (config := {maxSteps := 1000000, decide := true, failIfUnchanged := false}) [constant, vec_val, slice_val', sending, idle,
    source, packet, $ls,*] $[$loc]?)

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

/-- **The compiled image passes the checks of its constant source.** -/
theorem constants : OnSpec.ConstantsAll constant := by
  constructor
  · intro s ms i g at' _ c kind
    have mg := List.mem_of_getElem? at'
    look [] at ms
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    cases kind
    refine ⟨?_, 4#u64, ?_, Unit, Unit, always (some packet), always 1#usize, (), (), true, ?_⟩
    · evaluate [shape]
    · evaluate [shape]
    · evaluate [shape, packet, always, constant]
  · intro q mq s ms i g at' _ c kind _
    have mg := List.mem_of_getElem? at'
    look [] at mq ms
    subst mq
    rcases ms with rfl | rfl <;> look [] at mg
    subst mg
    cases kind
    evaluate [packet, shape]

/-- The image is the one that `tests/accept_images.rs` writes. -/
theorem constant_compiled : constant = Accept.Constant.compiled := rfl

/-- The shipped step of this source at its first departure returns, and the next packet leaves 1000 ns later. -/
theorem constant_returns : ∃ d g seq, scalar.source.constant 0#u64 6#u64 100000#u64 ⟨⟨0#u64, 0#u16, 0#u64, 0#u64⟩, 0#u64, .PacketArrival, 0#u64⟩
    packet source 1#u64 = ok (.Ok (some (d, 1000#u64)), g, seq) := by
  evaluate [source, shape, packet]

/-- **What the theorems on a run assume of the sources of the image holds together.** -/
theorem constant_premises : OnSpec.ConstantsAll constant ∧ OnSpec.PacketsApart constant ∧ OnSpec.Silent constant ∧ OnSpec.Uncut constant ∧ HostArm.OneSender constant :=
  ⟨constants, .of (by decide +kernel), fun q mq notice => (by look [] at mq; subst mq; cases notice),
    fun q mq cut => (by look [] at mq; subst mq; cases cut), alone (g := source) (by look [])⟩

end DispatchProof.Small.Source
