import Proof.Dispatch.OnSpec

/-! # Steps of a constant source that the specification refuses

`right` is the step that `OnSpec` has for the arrival of a packet at a constant source. The theorem says that `OnSpec` has no other: another packet
in the queue, another next packet or another protocol state is a step of no row. The same for a rate source is `other_tick_refused` in
[SourceRate.lean](SourceRate.lean), for its own row. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {id slot : Nat}
  {input : RoleState Rows .host} {right wrong : TransitionResult Rows .host}

/-- **No row has another step for the arrival of a packet at a constant source.** -/
theorem other_constant_refused (on : a.kind = .PacketArrival)
    (row : ConstantSends r.net r.brings r.values.marks r.values.carried a mark seq input right)
    (other : wrong.nextState ≠ right.nextState ∨ wrong.children ≠ right.children ∨ wrong.supersededTimer ≠ right.supersededTimer) :
    ¬ OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, wrong⟩ := by
  intro h
  generalize eq : wire a mark = e at h
  cases h
  case constantSends row' =>
    obtain ⟨rfl, rfl⟩ := wire_injective eq
    obtain ⟨state, children, timer⟩ := row'.once row
    exact other.elim (· state) (·.elim (· children) (· timer))
  case tcpFirst row' =>
    obtain ⟨rfl, rfl⟩ := wire_injective eq
    obtain ⟨_, _, header, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, is, _⟩ := row'
    exact segment_departure_refused came is row
  case hostIdle why =>
    obtain ⟨rfl, rfl⟩ := wire_injective eq
    cases why with
    | preloaded _ time packet _ brought alone =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, came, _, _, ⟨i', index', first'⟩, _⟩ := row
      obtain ⟨i, index, first⟩ := alone
      cases Option.some.inj (brought.symm.trans came)
      cases Option.some.inj (index.symm.trans index')
      cases Completion.same (first.symm.trans first')
    | _ kind => cases on.symm.trans kind
  all_goals
    obtain ⟨rfl, rfl⟩ := wire_injective eq
    cases on.symm.trans ‹_ = _›

end DispatchProof.OnSpec
