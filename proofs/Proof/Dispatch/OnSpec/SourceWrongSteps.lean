import Proof.Dispatch.OnSpec

/-! # Steps of a constant source and of a rate source that the specification refuses

`right` is the step that `OnSpec` has for the arrival of a packet at a constant source. The theorem says that `OnSpec` has no other: another packet
in the queue, another next packet or another protocol state is a step of no row. `other_rate_refused` says the same of the timer of a rate source, at
a host that has only such sources and no stages. For each host, `RateTick.once` in [SourceRate.lean](SourceRate.lean) says it of the row. -/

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

/-- **No row has another step for the timer of a rate source**, at a host with only such sources and without stages. So a tick that sends another
    packet than the one that its timer carries has no row. -/
theorem other_rate_refused (on : a.kind = .PacingTimer) (rates : ∀ g ∈ input.privateState.rest.state.generators.val, ∃ s, g.kind = .Rate s)
    (stageless : ∀ i : Nat, input.privateState.rest.state.stages.val[i]?.join = none)
    (row : RateTick r.net r.values.timed (tokenFlow r.image a) a mark seq input right)
    (other : wrong.nextState ≠ right.nextState ∨ wrong.children ≠ right.children ∨ wrong.supersededTimer ≠ right.supersededTimer) :
    ¬ OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, wrong⟩ := by
  intro h
  generalize eq : wire a mark = e at h
  have rate : ∀ {i : Usize} {g : image.FlowGeneratorState}, input.privateState.rest.state.generators.val[i.val]? = some g → ∃ s, g.kind = .Rate s :=
    fun at' => rates _ (List.mem_of_getElem? at')
  cases h
  case rateTick row' =>
    obtain ⟨rfl, rfl⟩ := wire_injective eq
    obtain ⟨state, children, timer⟩ := row'.once row
    exact other.elim (· state) (·.elim (· children) (· timer))
  case dcqcnTick row' =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, at', kind, _⟩ := row'
    obtain ⟨_, is⟩ := rate at'; cases kind.symm.trans is
  case roceTick row' =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, at', _, kind, _⟩ := row'
    obtain ⟨_, is⟩ := rate at'; cases kind.symm.trans is
  case selectiveTick row' =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, at', kind, _⟩ := row'
    obtain ⟨_, is⟩ := rate at'; cases kind.symm.trans is
  case hpccTick row' =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', kind, _⟩ := row'
    obtain ⟨_, is⟩ := rate at'; cases kind.symm.trans is
  case stageTimer row' =>
    obtain ⟨_, _, position, _, _, _, _, _, _, _, at', _, expires, _⟩ := row'
    rw [stageless] at expires
    cases expires with
    | compute own => cases own
    | message kind => obtain ⟨_, is⟩ := rate at'; cases kind.symm.trans is
  case hostIdle why =>
    obtain ⟨rfl, rfl⟩ := wire_injective eq
    cases why <;> cases on.symm.trans ‹_ = _›
  all_goals
    obtain ⟨rfl, rfl⟩ := wire_injective eq
    cases on.symm.trans ‹_ = _›

end DispatchProof.OnSpec
