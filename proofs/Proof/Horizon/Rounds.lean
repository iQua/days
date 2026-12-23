import Proof.Dispatch.RoundExists
import Proof.Dispatch.Export
import Proof.Horizon.Rule

/-! # The rounds with the horizons of `next_horizon` give the serial result

`next_horizon_is_global`: if the replies of the workers, taken together, name the least pending time (`Reports`), then `next_horizon` returns
the horizon of the model (`globalHorizon`, the horizon of `Execution.horizon`), and it returns `None` exactly when the run is over.
`Coordinated` is the loop of the coordinator: replies, `next_horizon`, one round to the time that it returned. `coordinated_result` says that
every such loop ends in the result of the serial run, and that there is one. `Reports` for the threads of the engine is a premise
([ASSUMPTIONS.md](ASSUMPTIONS.md)). -/

namespace HorizonProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live DispatchProof

variable {S : StateFamily} {image : SimulationImage S} {step : TransitionRelation S}

/-- **The replies of the workers, taken together.** Each reported time is the time of a pending event, and each pending event has a reported time
    that is not after it. Nothing is said about which worker reports an event: a worker also reports the events that it has just sent. -/
structure Reports (replies : List (Option U64)) (pending : List Event) : Prop where
  real : ∀ t, some t ∈ replies → ∃ e ∈ pending, e.key.timeNs = t.val
  all : ∀ e ∈ pending, ∃ t, some t ∈ replies ∧ t.val ≤ e.key.timeNs

/-- What a fold of `extendedMin` returns. -/
theorem fold_least {α : Type} (measure : α → ExtendedTime) (items : List α) (start : ExtendedTime) (t : Nat) :
    items.foldl (fun current item => extendedMin current (measure item)) start = some t ↔
      (start = some t ∨ ∃ item ∈ items, measure item = some t) ∧ (∀ u, start = some u → t ≤ u) ∧
        ∀ item ∈ items, ∀ u, measure item = some u → t ≤ u := by
  induction items generalizing start with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false, false_implies, implies_true, and_true]
           exact ⟨fun is => ⟨is, fun u at' => by rw [is] at at'; cases at'; exact Nat.le_refl _⟩, And.left⟩
  | cons item rest ih =>
    rw [List.foldl_cons, ih]
    simp only [List.mem_cons, exists_eq_or_imp, forall_eq_or_imp]
    cases start <;> cases measure item <;> simp only [extendedMin, Option.some.injEq, reduceCtorEq, false_or, false_implies, implies_true,
      true_and, forall_eq']
    rename_i a b
    rcases Nat.le_total a b with le | le
    · rw [show Nat.min a b = a from Nat.min_eq_left le]
      constructor
      · rintro ⟨h, l, r⟩; exact ⟨h.elim .inl fun h => .inr (.inr h), l, by omega, r⟩
      · rintro ⟨h, l, m, r⟩
        exact ⟨h.elim .inl fun h => h.elim (fun h => .inl (by omega)) .inr, l, r⟩
    · rw [show Nat.min a b = b from Nat.min_eq_right le]
      constructor
      · rintro ⟨h, l, r⟩; exact ⟨h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h), by omega, l, r⟩
      · rintro ⟨h, l, m, r⟩
        exact ⟨h.elim (fun h => .inl (by omega)) fun h => h, m, r⟩

/-- The least reported time is the least pending time of the model. -/
theorem Reports.frontier {machine : MachineState S} {replies : List (Option U64)} {first : U64} (reports : Reports replies machine.pending)
    (wf : MachineWellFormed image machine) (least : LeastTime replies (some first)) : minimumLPFrontier image machine = some first.val := by
  have none_before : ∀ e ∈ machine.pending, first.val ≤ e.key.timeNs := fun e mem =>
    have ⟨t, told, le⟩ := reports.all e mem
    (least.2 t told).trans le
  obtain ⟨e, mem, time⟩ := reports.real first least.1
  obtain ⟨_, node, known, target, _⟩ := wf.2.2.2.1 e mem
  refine (fold_least (fun n : NodeDescriptor => leastPendingTimeFor machine.pending n.id) image.nodes none first.val).mpr
    ⟨.inr ⟨node, known, ?_⟩, by simp, fun n _ u own => ?_⟩
  · exact (fold_least (fun e : Event => some e.key.timeNs) _ none first.val).mpr
      ⟨.inr ⟨e, List.mem_filter.mpr ⟨mem, by simpa using target⟩, congrArg some time⟩, by simp, fun f held u is => by
        cases is; exact none_before f (List.mem_filter.mp held).1⟩
  · rcases ((fold_least (fun e : Event => some e.key.timeNs) _ none u).mp own).1 with none' | ⟨f, held, is⟩
    · cases none'
    · cases is; exact none_before f (List.mem_filter.mp held).1

/-- **The shipped rule returns the horizon of the model.** `delay` is the least delay of a channel, and `stop` is one after the stop time. If the replies
    are right (`Reports`), `next_horizon` returns `None` exactly when no event is pending up to the stop time, and otherwise the
    least pending time and `globalHorizon`. The cap at 2^64 has no effect here. -/
theorem next_horizon_is_global {state : RoundState S} {minima : Slice (Option U64)} {delay : Option U64} {stop : U128}
    (ready : PostExchangeStart image state) (reports : Reports minima.val state.machine.pending)
    (least : delay.map (·.val) = minimumChannelDelay image) (ends : stop.val = image.stopTimeNs + 1) (fits : stop.val ≤ 2 ^ 64) :
    ∃ r, cpu.next_horizon minima delay stop = ok r ∧ (r = none ↔ StoppedThroughInclusiveStop image state) ∧
      ∀ first horizon, r = some (first, horizon) →
        minimumLPFrontier image state.machine = some first.val ∧ horizon.val = globalHorizon image state.machine := by
  obtain ⟨r, run, over, goes⟩ := next_horizon_refines minima delay stop
  refine ⟨r, run, over.trans ⟨fun late e mem within => ?_, fun stopped t told => ?_⟩, fun first horizon is => ?_⟩
  · obtain ⟨t, told, le⟩ := reports.all e mem
    have := late t told
    simp only [withinInclusiveStop] at within
    omega
  · obtain ⟨e, mem, time⟩ := reports.real t told
    have := stopped e mem
    simp only [withinInclusiveStop] at this
    omega
  · obtain ⟨first', at'⟩ := goes first horizon is
    have frontier := reports.frontier ready.2.1 first'
    refine ⟨frontier, at'.trans ?_⟩
    simp only [globalHorizon, frontier, ← least, stopExclusive, horizonFrom]
    cases delay with
    | none => simp only [Option.map_none, frontierPlusLookahead]; omega
    | some d => simp only [Option.map_some, frontierPlusLookahead]; change _ = min _ _; omega

/-- A round in which every LP runs to `horizon`. `HorizonRound` is this round with `globalHorizon` of its first state. -/
def RoundTo (image : SimulationImage S) (step : TransitionRelation S) (horizon : Nat) (start : RoundState S) (events : List Event)
    (finish : RoundState S) : Prop :=
  ∃ drained emissions cut, SequentialRoundDrain image step (fun _ => horizon) start events drained ∧
    RoundEmissionDelta start.machine drained.machine emissions ∧
    DrainedConsistentCut emissions start.machine.pending events (fun _ => horizon) cut (drained.cancelled.drop start.cancelled.length) ∧
    CompleteCanonicalExchange image drained finish ∧ PostExchangeStart image finish

/-- **The loop of the coordinator.** At the start of each round the replies are right, and `next_horizon` is called with them. If it returns
    `None` the loop ends. Otherwise every LP runs to the horizon that it returned, and the loop goes on. -/
inductive Coordinated (image : SimulationImage S) (step : TransitionRelation S) (delay : Option U64) (stop : U128) :
    RoundState S → RoundState S → Prop
  | over {state : RoundState S} {minima : Slice (Option U64)} (reports : Reports minima.val state.machine.pending)
      (told : cpu.next_horizon minima delay stop = ok none) : Coordinated image step delay stop state state
  | round {start finish last : RoundState S} {minima : Slice (Option U64)} {first : U64} {horizon : U128} {events : List Event}
      (reports : Reports minima.val start.machine.pending) (told : cpu.next_horizon minima delay stop = ok (some (first, horizon)))
      (round : RoundTo image step horizon.val start events finish) (rest : Coordinated image step delay stop finish last) :
      Coordinated image step delay stop start last

/-- The rounds of the coordinator are the rounds of the model, up to the stop. -/
theorem Coordinated.rounds {delay : Option U64} {stop : U128} {start finish : RoundState S}
    (least : delay.map (·.val) = minimumChannelDelay image) (ends : stop.val = image.stopTimeNs + 1) (fits : stop.val ≤ 2 ^ 64)
    (loop : Coordinated image step delay stop start finish) (ready : PostExchangeStart image start) :
    HorizonRounds image step start finish ∧ StoppedThroughInclusiveStop image finish := by
  induction loop with
  | over reports told =>
    obtain ⟨r, run, over, _⟩ := next_horizon_is_global ready reports least ends fits
    obtain rfl : none = r := by simpa using told.symm.trans run
    exact ⟨.refl _, over.mp rfl⟩
  | round reports told round _ ih =>
    obtain ⟨r, run, _, goes⟩ := next_horizon_is_global ready reports least ends fits
    obtain rfl : some _ = r := by simpa using told.symm.trans run
    rw [(goes _ _ rfl).2] at round
    obtain ⟨rest, stopped⟩ := ih (HorizonRound.ready round)
    exact ⟨.step round rest, stopped⟩

/-- There are right replies when the least pending time fits in 64 bits: one worker reports it. -/
private theorem reports_exist {machine : MachineState S} (wf : MachineWellFormed image machine)
    (fits : ∀ e ∈ machine.pending, (∀ f ∈ machine.pending, e.key.timeNs ≤ f.key.timeNs) → e.key.timeNs < 2 ^ 64) :
    ∃ minima : Slice (Option U64), Reports minima.val machine.pending := by
  have one : 1 ≤ Usize.max := by scalar_tac
  have sorted := wf.1
  cases at' : machine.pending with
  | nil => exact ⟨Slice.from [] (by simp), by rw [Slice.from_val]; exact ⟨by simp, by simp⟩⟩
  | cons e rest =>
    rw [at'] at sorted fits
    have least : ∀ f ∈ e :: rest, e.key.timeNs ≤ f.key.timeNs := by
      intro f mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.le_refl _
      · have := (List.pairwise_cons.mp sorted).1 f mem
        change EventKey.lexLT _ _ at this
        unfold EventKey.lexLT at this
        omega
    have small := fits e (List.mem_cons_self ..) least
    refine ⟨Slice.from [some (U64.ofNat e.key.timeNs (by scalar_tac))] (by simpa using one), ?_⟩
    rw [Slice.from_val]
    refine ⟨fun t told => ⟨e, List.mem_cons_self .., ?_⟩, fun f mem => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    · cases List.mem_singleton.mp told; simp
    · simpa using least f mem

/-- Rounds of the model that end at the stop give a loop of the coordinator. It ends in the first state in which the run is over. -/
private theorem coordinated_of {delay : Option U64} {stop : U128} (least : delay.map (·.val) = minimumChannelDelay image)
    (ends : stop.val = image.stopTimeNs + 1) (fits : stop.val ≤ 2 ^ 64) {start finish : RoundState S}
    (rounds : HorizonRounds image step start finish) (stopped : StoppedThroughInclusiveStop image finish)
    (ready : PostExchangeStart image start)
    (words : ∀ state, HorizonRounds image step start state → StoppedThroughInclusiveStop image state → ∀ e ∈ state.machine.pending, e.key.timeNs < 2 ^ 64) :
    ∃ last, Coordinated image step delay stop start last := by
  induction rounds with
  | refl state =>
    obtain ⟨minima, reports⟩ := reports_exist ready.2.1 fun e mem _ => words state (.refl _) stopped e mem
    obtain ⟨r, run, over, _⟩ := next_horizon_is_global ready reports least ends fits
    exact ⟨state, .over reports (over.mpr stopped ▸ run)⟩
  | @step start middle last events round _ ih =>
    obtain ⟨minima, reports⟩ := reports_exist ready.2.1 fun e mem least => by
      by_cases early : StoppedThroughInclusiveStop image start
      · exact words start (.refl _) early e mem
      · obtain ⟨f, held, within⟩ : ∃ f ∈ start.machine.pending, withinInclusiveStop image.stopTimeNs f := by
          simpa [StoppedThroughInclusiveStop, NoEligibleEvent] using early
        have := least f held
        simp only [withinInclusiveStop] at within
        omega
    obtain ⟨r, run, _, goes⟩ := next_horizon_is_global ready reports least ends fits
    cases r with
    | none => exact ⟨start, .over reports run⟩
    | some pair =>
      obtain ⟨first, horizon⟩ := pair
      obtain ⟨last, rest⟩ := ih stopped (HorizonRound.ready round) fun state more over => words state (.step round more) over
      refine ⟨last, .round reports run (?_ : RoundTo image step horizon.val start events middle) rest⟩
      rw [(goes _ _ rfl).2]
      exact round

section Results

variable {H M A X Y : Type} {c : Containers H M A} {d : Driver A X Y} {v : View S X}
    {body : Body S} {cursor : ∀ {k : NodeKind}, RoleState S k → Nat}
    {before after : MachineState S} {q last : Queue H M} {x final : X} {y : Y}
    {log : List (Visit H M X)} {frames : List (Frame S)} {choice : Choice S}
    (ex : Execution c d image (pinned body cursor) v q before x y last final log frames after)
    (lawful : Lawful image choice body)

include ex lawful

/-- Rounds with the horizon of the model that end at the stop end in the result of the serial run, whatever the caller of the run set as its
    horizon, if that is after the stop. `Execution.horizon` says this for a run without such a horizon. -/
private theorem rounds_result (init : InitialMachine image before) (full : ∀ cut, d.cut = some cut → image.stopTimeNs < cut)
    (positive : PositiveChannelBounds image) {finish : RoundState S}
    (rounds : HorizonRounds image (graph (pinned body cursor)) (barrier before) finish) (stopped : StoppedThroughInclusiveStop image finish) :
    SameMachineResult image after finish.machine := by
  have safety := ex.replayable lawful
  have certified : CertifiedBoundSoundness image (graph (pinned body cursor)) := fun _ _ _ _ tr => by
    obtain ⟨_, _, _, rfl, ret⟩ := tr
    exact lawful.channels ret.called.1
  have safe {state : RoundState S} (ready : PostExchangeStart image state) :
      ConstantGlobalBoundsValid image (graph (pinned body cursor)) state.machine :=
    constantGlobalBoundsValid_of_channels image _ (EventProof.role_correct (realized _))
      (EventProof.child_obligations (realized _)).1 certified _ ready
  have start := barrier_ready ex.start.machine
  obtain ⟨schedule, safeRounds⟩ : ∃ schedule, SafeHorizonRounds image (graph (pinned body cursor)) (barrier before) schedule finish := by
    clear init
    generalize barrier before = state at rounds start
    induction rounds with
    | refl => exact ⟨_, .refl _⟩
    | step round _ ih =>
      obtain ⟨schedule, rest⟩ := ih stopped (HorizonRound.ready round)
      obtain ⟨cut, round⟩ := round.safe positive start (safe start)
      exact ⟨_, .step round rest⟩
  obtain ⟨order, serial, execution, eq⟩ := runComposition_proved image _ safety _ _ _ init start safeRounds stopped
  have whole : FelSpec.Eligible image.stopTimeNs d.cut = withinInclusiveStop image.stopTimeNs := by
    funext e
    refine propext ⟨And.left, fun within => ⟨within, ?_⟩⟩
    cases at' : d.cut with
    | none => trivial
    | some cut => exact (belowConstantTimeBound_iff cut e).mpr (Nat.lt_of_le_of_lt within (full cut at'))
  have actual := ex.serial.1
  rw [whole] at actual
  exact (canonical_result safety (withinInclusiveStop image.stopTimeNs) ex.start.machine actual execution finish.machine eq).2

/-- **The loop of the coordinator gives the result of the serial run.** Each loop with right replies ends in it, and there is such a loop. -/
theorem coordinated_result (init : InitialMachine image before) (full : ∀ cut, d.cut = some cut → image.stopTimeNs < cut)
    (positive : PositiveChannelBounds image) (carries : ∀ channel ∈ image.channels, channel.eventKind = .remoteArrival)
    {delay : Option U64} {stop : U128} (least : delay.map (·.val) = minimumChannelDelay image)
    (ends : stop.val = image.stopTimeNs + 1) (fits : stop.val ≤ 2 ^ 64) :
    (∀ finish, Coordinated image (graph (pinned body cursor)) delay stop (barrier before) finish → SameMachineResult image after finish.machine) ∧
      ∃ finish, Coordinated image (graph (pinned body cursor)) delay stop (barrier before) finish := by
  have ready := barrier_ready ex.start.machine
  refine ⟨fun finish loop => ?_, ?_⟩
  · obtain ⟨rounds, stopped⟩ := loop.rounds least ends fits ready
    exact rounds_result ex lawful init full positive rounds stopped
  · obtain ⟨finish, rounds, stopped, _⟩ := (ex.rounds_exist lawful full positive carries).2
    refine coordinated_of least ends fits rounds stopped ready fun state reached over e mem => ?_
    have same := rounds_result ex lawful init full positive reached over
    have pending : after.pending = state.machine.pending := congrArg RunResultView.pendingEvents same.2.2
    rw [← pending] at mem
    have held := (contains ex.pending.model e).mpr mem
    have word {items : List Raw} (inside : e ∈ items.map (project c.marks)) : e.key.timeNs < 2 ^ 64 := by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp inside
      exact FelProof.Live.fits c.marks a
    unfold stored at held
    cases last with
    | Small s => exact held.elim word word
    | Radix r => exact held.elim word fun h => h.elim word fun ⟨_, _, h⟩ => word h

end Results

end HorizonProof
