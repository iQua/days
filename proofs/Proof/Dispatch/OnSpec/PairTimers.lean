import Proof.Dispatch.HostAlarm
import Proof.Dispatch.OnSpec.HostLink
import Proof.Dispatch.OnSpec.HostStands
import Proof.Dispatch.OnSpec.State

/-! # The two timers of a queue pair

A queue pair has a tick, which ends its wait for the time of its next frame, and a timeout. Both are timer events that name the token of the
pair. `PairTick` and `PairTimeout` are the two steps, for all four transports, and `PairStale` is a timeout that the pair has replaced since: it
changes nothing. No frame leaves at a timer. After it the pair waits at the card of its host if it has a frame to send now, and
the host wakes its transmitter if that was idle. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {net : image.SimulationImage} {position : Usize} {a : Raw}

/-! ## A pair whose stage has not started has no timer -/

theorem PairFresh.tickless {new : Renewal} (fresh : PairFresh sel g) (step : tickQp net g.flow sel position g a (some new)) : False := by
  have off : ∀ {armed token c}, scalar.host.pair.expected c g armed token = ok (.Ok ()) → armed ≠ false :=
    fun run is => absurd ((CardProof.expected_spec run).armed.symm.trans is) (by simp)
  obtain ⟨_, class', rows, is, _, run, _⟩ := step
  cases Option.some.inj is
  unfold scalar.host.pair.tick at run
  cases fresh with
  | goBackN kind _ _ _ fresh | selective kind _ _ _ _ fresh | hpcc kind _ fresh | swift kind _ fresh =>
    rw [kind] at run
    dsimp only at run
    obtain ⟨res, expected, run⟩ := bound run
    cases res with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok => exact off expected (by first | exact fresh.armed | exact fresh.queue.armed | exact fresh)

/-- A pair whose stage has not started has nothing on its way, so no timer event is its timeout. -/
theorem PairFresh.not_live (fresh : PairFresh sel g) : ¬PairLive sel g a := by
  intro live
  cases fresh with
  | goBackN kind record _ _ fresh =>
    cases live with
    | goBackN kind' _ live =>
      cases kind.symm.trans kind'
      simp [RoceSpec.liveTimeout, RoceProof.senderState, fresh.bytes, fresh.una] at live
    | selective _ record' => cases record.symm.trans record'
    | hpcc kind' => cases kind.symm.trans kind'
    | swift kind' => cases kind.symm.trans kind'
  | selective kind record _ _ _ fresh =>
    cases live with
    | goBackN _ record' => cases record.symm.trans record'
    | selective kind' record' live =>
      cases kind.symm.trans kind'
      cases record.symm.trans record'
      have := live.1
      simp [LeanGuard.Days.RoceSelective.liveTimeout, SelectiveProof.selectiveSenderState, fresh.una, fresh.high] at this
    | hpcc kind' => cases kind.symm.trans kind'
    | swift kind' => cases kind.symm.trans kind'
  | hpcc kind _ fresh =>
    cases live with
    | goBackN kind' => cases kind.symm.trans kind'
    | selective kind' => cases kind.symm.trans kind'
    | hpcc kind' live =>
      cases kind.symm.trans kind'
      have := live.1
      simp [HpccProof.senderOf, fresh.bytes] at this
    | swift kind' => cases kind.symm.trans kind'
  | swift kind _ _ quiet =>
    cases live with
    | goBackN kind' => cases kind.symm.trans kind'
    | selective kind' => cases kind.symm.trans kind'
    | hpcc kind' => cases kind.symm.trans kind'
    | swift kind' live =>
      cases kind.symm.trans kind'
      simp [SwiftSpec.liveTimeout, SwiftSpec.onItsWay, SwiftProof.senderOf, SwiftProof.senderStateOf, quiet] at live

/-- The engine takes a timer event as the timeout of a pair only if it is. -/
theorem live_of {new : Renewal} (step : anyQp net g.flow sel position g a (some new)) : PairLive sel g a := by
  rcases step with ⟨none', r, kind, on, _⟩ | ⟨r, s, back, kind, found, on, _⟩ | ⟨q, kind, on, _⟩ | ⟨q, kind, ⟨on, token⟩, _⟩
  · exact .goBackN kind (plain_none none') (same ((RoceProof.live_timeout_spec g r a).symm.trans on))
  · refine .selective kind (recordFor_some found) ⟨?_, ?_⟩
    · rw [SelectiveProof.live_selective_timeout_refines (g := g), ok.injEq] at on
      simp only [Bool.and_eq_true] at on
      exact on.1
    · rw [SelectiveProof.live_selective_timeout_refines (g := g), ok.injEq] at on
      simp only [Bool.and_eq_true, decide_eq_true_eq] at on
      exact on.2
  · obtain ⟨b, test, exact'⟩ := HpccProof.live_timeout_spec g q [] a
    exact .hpcc kind (exact'.mp (same (test.symm.trans on)))
  · have test : swift.live_timeout q a.key.time_ns = _ := SwiftProof.live_timeout_spec g q a.key.time_ns
    exact .swift kind (same (test.symm.trans on)) token

theorem SendersStand.ticks {stop : U64} {gens : List image.FlowGeneratorState} {stages : Records} (old : SendersStand stop sel gens stages) {p : Nat}
    (at' : gens[p]? = some g) {new : Renewal} (step : tickQp net g.flow sel position g a (some new)) : ¬Dormant stages p ∧ PairStands sel g := by
  have awake : ¬Dormant stages p := fun d => (old.fresh at' (.of_tick step) d).tickless step
  exact ⟨awake, old.stands at' (.of_tick step) awake⟩

theorem SendersStand.expires {stop : U64} {gens : List image.FlowGeneratorState} {stages : Records} (old : SendersStand stop sel gens stages) {p : Nat}
    (at' : gens[p]? = some g) {new : Renewal} (step : anyQp net g.flow sel position g a (some new)) : ¬Dormant stages p ∧ PairStands sel g := by
  have awake : ¬Dormant stages p := fun d => (old.fresh at' (.of_timeout step) d).not_live (live_of step)
  exact ⟨awake, old.stands at' (.of_timeout step) awake⟩

/-! ## The rows -/

/-- **The host after a timer of the pair at `place`**, which has become `new.generator`. The pair waits at the card if it has a frame to send now, and
    the link is as before otherwise (`LinkStep`). The step sends the timers that the pair asks for, and a wake-up token if the transmitter
    is idle and the card has something to send. -/
def PairRests (net : image.SimulationImage) (a : Raw) (seq : Nat) (input : RoleState Rows .host) (place : Usize) (new : Renewal)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ port rest, LinkStep net (k.state.generators.val.set place.val new.generator) none none k.state.pfc port ∧
    rest = { k with state := { k.state with
      generators := k.state.generators.set place new.generator, pfc := port, roce_selective := new.selective } } ∧
    Fires input a seq rest (Alarm.timers new.tick new.deadline) (tokenAt input rest) res

/-- **The tick of a queue pair.** `PairTicks` is the step of the specification of its transport: the pair decides again whether it
    sends now, later or not at all. -/
def PairTick (im : SimulationImage Rows) (net : image.SimulationImage) (a : Raw) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let s := input.privateState.rest.state
  ∃ (place : Usize) (g : image.FlowGeneratorState) (class' : U8) (new : Renewal),
    s.generators.val[place.val]? = some g ∧ g.flow.val = tokenFlow im a ∧ scalar.image_flow_priority net g.flow = ok (.Ok class') ∧
    PairTicks (tickContext net g.flow a class') s.roce_selective g new ∧ new.deadline = none ∧ Left g.flow s.roce_selective new ∧
    PairRests net a seq input place new res

/-- **The timeout of a queue pair.** `PairExpires` is the step of the specification of its transport: the pair sends again what was on its way. -/
def PairTimeout (im : SimulationImage Rows) (net : image.SimulationImage) (a : Raw) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let s := input.privateState.rest.state
  ∃ (place : Usize) (g : image.FlowGeneratorState) (new : Renewal),
    s.generators.val[place.val]? = some g ∧ g.flow.val = tokenFlow im a ∧ PairLive s.roce_selective g a ∧
    PairExpires net.stop_time_ns s.roce_selective g a new ∧ Left g.flow s.roce_selective new ∧ PairRests net a seq input place new res

/-- **A timeout that the pair has replaced or removed since.** Nothing changes. -/
def PairStale (im : SimulationImage Rows) (a : Raw) (seq : Nat) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let s := input.privateState.rest.state
  ∃ (place : Usize) (g : image.FlowGeneratorState), s.generators.val[place.val]? = some g ∧ g.flow.val = tokenFlow im a ∧ QueuePair g ∧
    ¬PairLive s.roce_selective g a ∧ Fires input a seq input.privateState.rest [] none res

section
variable {image : SimulationImage Rows} {h : model.TransitionHandler} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host}

/-- What the engine does after the step of the pair (`Placed`) is `PairRests`. -/
theorem placed_rests (now : OccursAt net slot input.privateState.rest) (at' : input.privateState.rest.state.generators.val[position.val]? = some g)
    {new : Renewal} (own : new.generator.flow = g.flow) {rest : HostArm.Kept} (placed : Placed input.privateState.rest g.flow position g a new rest) :
    PairRests net a seq.val input position new (Alarm.rung (n := ⟨id, .host, slot⟩) image a seq.val input rest
      (Alarm.timers new.tick new.deadline) (tokenAt input rest)) := by
  obtain ⟨class', waited, port, prio, waits, seated, rfl⟩ := placed
  rw [now.occurs.image] at prio
  exact ⟨port, _, .reseat now.attended at' own prio waits seated, rfl, rfl, rfl, rfl⟩

/-- **Each tick of a queue pair is the tick of its specification.** -/
theorem pair_tick (now : OccursAt net slot input.privateState.rest)
    (old : SendersStand net.stop_time_ns input.privateState.rest.state.roce_selective input.privateState.rest.state.generators.val
      input.privateState.rest.state.stages.val)
    (call : Alarm.Alarms image (Renews (tokenFlow image) tickQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    PairTick image net a seq.val input res := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, token, _, _, renews, _, _, _, _, rfl⟩ := call
  obtain ⟨flow, position, i, g, out, carried, index, first, at', step, how⟩ := renews
  obtain rfl : g.flow = flow := now.occurs.named index first at'
  rw [now.occurs.image] at step
  cases out with
  | none => obtain ⟨_, _, _, is, _⟩ := step; cases is
  | some new =>
    obtain ⟨rfl, placed, rfl⟩ := how
    obtain ⟨late, class', prio, does, left⟩ := (old.ticks at' step).2.ticks step
    exact ⟨position, g, class', new, at', carried, prio, does, late, left, placed_rests now at' left.own placed⟩

/-- **Each timeout of a queue pair is the timeout of its specification**, or the pair has replaced it and nothing changes. -/
theorem pair_timeout (now : OccursAt net slot input.privateState.rest)
    (old : SendersStand net.stop_time_ns input.privateState.rest.state.roce_selective input.privateState.rest.state.generators.val
      input.privateState.rest.state.stages.val)
    (call : Alarm.Alarms image (Renews (tokenFlow image) anyQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    PairTimeout image net a seq.val input res ∨ PairStale image a seq.val input res := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, ops, token, _, _, renews, _, _, _, _, rfl⟩ := call
  obtain ⟨flow, position, i, g, out, carried, index, first, at', step, how⟩ := renews
  obtain rfl : g.flow = flow := now.occurs.named index first at'
  rw [now.occurs.image] at step
  cases out with
  | none =>
    obtain ⟨rfl, rfl, rfl⟩ := how
    have pair : QueuePair g := .of_timeout step
    refine .inr ⟨position, g, at', carried, pair, ?_, by simp [Alarm.rung], rfl, rfl⟩
    by_cases d : Dormant input.privateState.rest.state.stages.val position.val
    · exact (old.fresh at' pair d).not_live
    · exact (old.stands at' pair d).expires step
  | some new =>
    obtain ⟨rfl, placed, rfl⟩ := how
    obtain ⟨live, does, left⟩ := (old.expires at' step).2.expires step
    exact .inl ⟨position, g, new, at', carried, live, does, left, placed_rests now at' left.own placed⟩

end

end DispatchProof.OnSpec
