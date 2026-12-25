import Proof.Dispatch.OnSpec.HostStands
import Proof.Dispatch.OnSpec.SourceSound

/-! # The tick of a source with a fixed rate

[SourceStands.lean](SourceStands.lean) has the state of such a source between two events. Each of its ticks is a step of the
specification `SourceSpec.Rate.tick`. No compiled image has such a source, so no concrete run is checked for this file. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Start

variable {net : image.SimulationImage} {slot : Nat}

/-! ## The row -/

/-- **A tick of a rate source.** `token` is the flow of the timer. The run fixes the packet `d` that the timer carries (`timed`): it is the next data
    packet of the source, with the size of its place. The shipped call `scalar.source.rate` gives each output. `Refines` says that they are those
    of the tick `SourceSpec.Rate.tick` of the specification: the bucket gets the credit of one interval, and `d` leaves if the bucket pays for
    it. The new state names the next tick. `Follows` fixes the rest of the step. -/
def RateTick (net : image.SimulationImage) (timed : Nat → Option Content) (token : Nat) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (time : Option Nat) (d : image.PacketDescriptor) (position : Usize) (g g' : image.FlowGeneratorState) (s : image.RateGenerator)
    (count next sourced : U64) (t : scalar.source.Tick) (own : Option image.PacketDescriptor) (b : Born),
    timed a.payload.val = some (time, d) ∧ d.kind = .Data ∧ d.flow = g.flow ∧ SourceProof.Next d s g ∧
    k.owned d.flow (.Rate, position) ∧ k.state.generators.val[position.val]? = some g ∧ g.flow.val = token ∧ g.kind = .Rate s ∧
    SourceProof.Due g s a ∧ count.val = net.nodes.val.length ∧
    scalar.source.rate a.target count net.stop_time_ns a d g k.state.next_payload_seq k.state.sourced_packets = ok (.Ok t, g', next, sourced) ∧
    SourceProof.Refines a.target count net.stop_time_ns a d g s k.state.next_payload_seq k.state.sourced_packets t g' next sourced ∧
    own = (if t.emitted then some d else none) ∧
    b = ⟨{ k.state with generators := k.state.generators.set position g', next_payload_seq := next, sourced_packets := sourced },
      k.segments, [], t.fresh.toList.map (·.id.val), (SourceTick.next a.target t.next).toList ++ readyOps a (idle input) own⟩ ∧
    Follows input a mark seq (tickPlan input a own b) res

/-- **Each tick of a rate source is a step of the specification.** -/
theorem rate_tick {timed : Nat → Option Content} {token : Nat} {a : Raw} {mark : Bool} {seq : Nat} {input : RoleState Rows .host}
    {res : TransitionResult Rows .host} {time : Option Nat} {d : image.PacketDescriptor} {position : Usize} {g g' : image.FlowGeneratorState}
    {o : SourceTick.Decision} {next sourced : U64} (now : OccursAt net slot input.privateState.rest) (old : HostStands net input.privateState.rest)
    (known : timed a.payload.val = some (time, d)) (data : d.kind = .Data) (flow : d.flow.val = token)
    (mine : input.privateState.rest.owned d.flow (.Rate, position))
    (at' : input.privateState.rest.state.generators.val[position.val]? = some g)
    (step : SourceSteps input.privateState.rest.net a d g input.privateState.rest.state.next_payload_seq
      input.privateState.rest.state.sourced_packets o g' next sourced .Rate)
    (follows : Follows input a mark seq (tickPlan input a (if o.1 then some d else none)
      ⟨{ input.privateState.rest.state with
          generators := input.privateState.rest.state.generators.set position g', next_payload_seq := next, sourced_packets := sourced },
        input.privateState.rest.segments, [], o.2.2.1.toList.map (·.id.val),
        (SourceTick.next a.target o.2.1).toList ++ readyOps a (idle input) (if o.1 then some d else none)⟩) res) :
    RateTick net timed token a mark seq input res := by
  obtain ⟨count, t, size, run, rfl⟩ := step
  rw [now.occurs.image] at size run
  obtain ⟨s, is⟩ := rate_due run
  have ⟨pays, good⟩ := old.senders.rates at' is.1
  have own : g.flow = d.flow := by
    obtain ⟨i, owners, index, read, ⟨_, head⟩, _⟩ := mine
    exact now.occurs.named index (owner_first read head) at'
  exact ⟨time, d, position, g, g', s, count, next, sourced, t, _, _, known, data, own.symm, rate_whole is.1 _ run _ rfl, mine, at', own ▸ flow,
    is.1, is, size, run, (rate_ticks run is.1 pays good).1, rfl, rfl, follows⟩

/-- **The row fixes the whole step**: the state after it, the events that it sends and the timer that it cancels. -/
theorem RateTick.once {timed : Nat → Option Content} {token : Nat} {a : Raw} {mark : Bool} {seq : Nat} {input : RoleState Rows .host}
    {res res' : TransitionResult Rows .host} (one : RateTick net timed token a mark seq input res) (two : RateTick net timed token a mark seq input res') :
    res.nextState = res'.nextState ∧ res.children = res'.children ∧ res.supersededTimer = res'.supersededTimer := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, known, _, _, _, mine, at', _, _, _, size, run, _, rfl, rfl, follows⟩ := one
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, known', _, _, _, mine', at2, _, _, _, size', run', _, rfl, rfl, follows'⟩ := two
  cases Option.some.inj (known.symm.trans known')
  cases Kept.owned_once mine mine'
  cases Option.some.inj (at'.symm.trans at2)
  cases UScalar.eq_of_val_eq (size.trans size'.symm)
  cases Completion.same (run.symm.trans run')
  exact follows.once follows'

/-- **Only the packet of the timer leaves.** A step that puts another packet `other` into the queue is no tick of a rate source: the packets that
    wait after the step are those of the step with the packet `d` of the timer. -/
theorem other_tick_refused {timed : Nat → Option Content} {token : Nat} {a : Raw} {mark : Bool} {seq : Nat} {input : RoleState Rows .host}
    {res wrong : TransitionResult Rows .host} (right : RateTick net timed token a mark seq input res)
    (other : wrong.nextState.privateState.waiting ≠ res.nextState.privateState.waiting) : ¬ RateTick net timed token a mark seq input wrong :=
  fun row => other (by rw [(row.once right).1])

/-- A timer of another flow, or a timer that carries no packet, has no tick of a rate source. -/
theorem other_timer_refused {timed : Nat → Option Content} {token : Nat} {a : Raw} {mark : Bool} {seq : Nat} {input : RoleState Rows .host}
    {res : TransitionResult Rows .host} (other : ∀ g ∈ input.privateState.rest.state.generators.val, g.flow.val = token → ∀ s, g.kind ≠ .Rate s) :
    ¬ RateTick net timed token a mark seq input res := by
  rintro ⟨_, _, _, g, _, s, _, _, _, _, _, _, _, _, _, _, _, at', flow, kind, _⟩
  exact other g (List.mem_of_getElem? at') flow s kind

end DispatchProof.OnSpec
