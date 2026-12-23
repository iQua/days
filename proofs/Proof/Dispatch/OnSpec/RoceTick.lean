import Proof.Dispatch.OnSpec.Senders
import Proof.Dispatch.Paces

/-! # The pacing tick of a Go-back-N sender -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **A pacing tick of a Go-back-N sender.** `TickedOnSpec` is the step of the specification. The pair sends its next
    packet, or waits for its window or for the link. The packet joins the queue at once. -/
def RoceTick (HPCC : Bool) (net : image.SimulationImage) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (flow : event.FlowId) (position : Usize) (g g' : image.FlowGeneratorState) (r r' : image.RoceGenerator) (count next sourced : U64)
    (step : scalar.host.pair.Tick) (pfc : Option image.HostPfcState) (b : Born),
    k.state.generators.val[position.val]? = some g ∧ g.flow = flow ∧ g.kind = .Roce r ∧ Bare k.state.roce_selective g.flow ∧ count.val = net.nodes.val.length ∧
    TickedOnSpec HPCC net flow position count k.state.pfc pfc g r a k.state.next_payload_seq k.state.sourced_packets next sourced
      step g' r' ∧ g'.kind = .Roce r' ∧
    b = ⟨{ k.state with
            generators := k.state.generators.set position g', next_payload_seq := next, sourced_packets := sourced, pfc := pfc },
      k.segments, step.data.toList, [], timerOps a step.tick_ns step.timer_ns ++ readyOps a (idle input) step.data⟩ ∧
    Follows input a mark seq (takes input a none b) res

/-- **Each tick of a Go-back-N sender is a step of the specification.** The other queue pairs have rows of their own. -/
theorem roce_tick {HPCC : Bool} {net : image.SimulationImage} {a : Raw} {mark : Bool} {seq : Nat} {id slot : Nat} {input : RoleState Rows .host}
    {res : TransitionResult Rows .host} {flow : event.FlowId} {b : Born} (now : OccursAt net slot input.privateState.rest)
    (all : Senders net ⟨id, .host, slot⟩ input) (does : PairTicks HPCC flow input.privateState.rest (idle input) a b)
    (follows : Follows input a mark seq (takes input a none b) res) :
    RoceTick HPCC net a mark seq input res ∨ OtherPair input.privateState.rest flow.val := by
  obtain ⟨found, position, g, count, step, g', next, sourced, pfc, sel, finds, at', which, size, run, rfl⟩ := does
  have mem := List.mem_of_getElem? at'
  have own : g.flow = flow := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
  by_cases back : GoesBack input.privateState.rest g
  case neg => exact .inr ⟨g, mem, congrArg (·.val) own, back⟩
  obtain ⟨r, kind, bare⟩ := back
  have bare' := bare
  have good := all.good now mem kind bare
  have order := good.prefix kind bare (now.occurs.counted g mem)
  obtain ⟨back, borrow⟩ := bare
  rw [own] at borrow
  obtain rfl := found_same which borrow
  rw [kind] at run
  change scalar.host.pair.tick scalar.host.pair.GO_BACK_N _ _ _ _ _ _ _ _ = _ at run
  unfold scalar.host.pair.tick at run
  rw [ite_eq_left rfl] at run
  obtain ⟨⟨_, _, _, _, _, _⟩, run, done⟩ := bound run
  cases same done
  rw [now.occurs.image] at run size
  obtain ⟨r', spec, kind', _, _⟩ := good.ticks kind own order run
  exact .inl ⟨flow, position, g, g', r, r', count, next, sourced, step, pfc, _, at', own, kind, bare', size, spec, kind', rfl, follows⟩

end DispatchProof.OnSpec
