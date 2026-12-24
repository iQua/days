import Proof.Dispatch.Occurs
import Proof.Dispatch.OnSpec.DcqcnSound
import Proof.Dispatch.OnSpec.PairStart
import Proof.Dispatch.OnSpec.PairSteps
import Proof.Dispatch.OnSpec.StageCounts

/-! # The senders of a host between two events

Each step of a sender needs that the sender is in a state that its specification allows. `SendersStand` says this for all senders of
a host. A queue pair whose stage has not started is fresh (`PairFresh`): it has sent nothing. Each other queue pair stands (`PairStands`),
and each DCQCN source is admitted (`Fed`). This file proves that the steps of one pair, the steps of the other sources and the
counters of the stages keep it. [StageCalls.lean](StageCalls.lean) puts them together for each call of a host. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

/-- The stage at the position `i` has not started. -/
def Dormant (stages : Records) (i : Nat) : Prop := ∃ s, stages[i]? = some (some s) ∧ s.activated = false

/-- **The senders of a host between two events.** `stop` is the end of the run. The host has the selective records `sel` and the
    stages `stages`. -/
structure SendersStand (stop : U64) (sel : Option roce_selective.HostSelectiveRoceState) (gens : List image.FlowGeneratorState)
    (stages : Records) : Prop where
  fresh : ∀ {i : Nat} {g}, gens[i]? = some g → QueuePair g → Dormant stages i → PairFresh sel g
  stands : ∀ {i : Nat} {g}, gens[i]? = some g → QueuePair g → ¬Dormant stages i → PairStands sel g
  sources : ∀ {i : Nat} {g d}, gens[i]? = some g → g.kind = .Dcqcn d → Fed stop g d

/-- **The state of a host between two events**: its senders, its stages and its receivers with selective recovery. -/
structure HostStands (net : image.SimulationImage) (k : HostArm.Kept) : Prop where
  senders : SendersStand net.stop_time_ns k.state.roce_selective k.state.generators.val k.state.stages.val
  within : Within k.state.stages.val
  receivers : ∀ state, k.state.roce_selective = some state → ∀ p ∈ state.receivers.val, SelectiveProof.ReceiverInv p

variable {stop : U64} {sel sel' : Option roce_selective.HostSelectiveRoceState} {gens gens' : List image.FlowGeneratorState}
  {stages stages' : Records} {g g' : image.FlowGeneratorState}

theorem at_place {l : List image.FlowGeneratorState} {p i : Nat} {old new h : image.FlowGeneratorState} (here : l[p]? = some old)
    (at' : (l.set p new)[i]? = some h) : (i = p ∧ h = new) ∨ (i ≠ p ∧ l[i]? = some h) := by
  by_cases eq : p = i
  · subst eq
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at at'
    exact .inl ⟨rfl, (Option.some.inj at').symm⟩
  · rw [List.getElem?_set_ne eq] at at'
    exact .inr ⟨Ne.symm eq, at'⟩

namespace SendersStand

/-- The stage of a pair that waits at the card has started. -/
theorem awake (old : SendersStand stop sel gens stages) {i : Nat} (at' : gens[i]? = some g) (waits : scalar.card.waits g = ok true) :
    ¬Dormant stages i := fun dormant => by
  have := waits.symm.trans (old.fresh at' (.of_waits waits rfl) dormant).waits
  simp at this

/-- A pair that waits at the card stands. -/
theorem waits (old : SendersStand stop sel gens stages) {i : Nat} (at' : gens[i]? = some g) (waits : scalar.card.waits g = ok true) :
    PairStands sel g := old.stands at' (.of_waits waits rfl) (old.awake at' waits)

/-- **One step of the pair at the position `p`.** -/
theorem pair (old : SendersStand stop sel gens stages) {p : Nat} (at' : gens[p]? = some g) {new : Renewal} (left : Left g.flow sel new)
    (awake : ¬Dormant stages p) (single : ∀ {i : Nat} {h}, gens[i]? = some h → h.flow = g.flow → i = p) :
    SendersStand stop new.selective (gens.set p new.generator) stages := by
  have away : ∀ {i : Nat} {h}, i ≠ p → gens[i]? = some h → recordFor new.selective h.flow = recordFor sel h.flow :=
    fun other there => left.others _ fun eq => other (single there eq)
  refine ⟨fun there pair d => ?_, fun there pair d => ?_, fun there kind => ?_⟩
  · rcases at_place at' there with ⟨rfl, _⟩ | ⟨other, there⟩
    · exact absurd d awake
    · exact (old.fresh there pair d).beside (away other there)
  · rcases at_place at' there with ⟨_, rfl⟩ | ⟨other, there⟩
    · exact left.stands
    · exact (old.stands there pair d).beside (away other there)
  · rcases at_place at' there with ⟨_, rfl⟩ | ⟨_, there⟩
    · rcases left.stands.pair with ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩ <;> cases kind.symm.trans is
    · exact old.sources there kind

/-- The records of the receivers are no part of it. -/
theorem recorded (old : SendersStand stop sel gens stages) (same : ∀ f, recordFor sel' f = recordFor sel f) : SendersStand stop sel' gens stages :=
  ⟨fun at' pair d => (old.fresh at' pair d).beside (same _), fun at' pair d => (old.stands at' pair d).beside (same _), old.sources⟩

/-- Counters of stages change nothing, because they start no stage. -/
theorem counted {joins side count flow step} (old : SendersStand stop sel gens stages) (one : CountedAt joins side count flow step stages stages') :
    SendersStand stop sel gens stages' ∧ ∀ i, Dormant stages' i ↔ Dormant stages i := by
  have same' : ∀ i, Dormant stages' i ↔ Dormant stages i := fun i => by
    constructor
    · rintro ⟨s', at', off⟩
      obtain ⟨s, was, _⟩ := planned_back one.planned at'
      obtain ⟨_, there, live, _⟩ := one.counts i s was
      cases at'.symm.trans there
      exact ⟨s, was, live.symm.trans off⟩
    · rintro ⟨s, was, off⟩
      obtain ⟨s', there, live, _⟩ := one.counts i s was
      exact ⟨s', there, live.trans off⟩
  exact ⟨⟨fun at' pair d => old.fresh at' pair ((same' _).mp d), fun at' pair d => old.stands at' pair fun h => d ((same' _).mpr h),
    old.sources⟩, same'⟩

end SendersStand

/-! ## The other senders -/

/-- **A step of a sender that is no queue pair.** A DCQCN source stays admitted. -/
structure Sourced (stop : U64) (g g' : image.FlowGeneratorState) : Prop where
  other : ¬QueuePair g'
  fed : (∀ d, g.kind = .Dcqcn d → Fed stop g d) → ∀ d, g'.kind = .Dcqcn d → Fed stop g' d

theorem SendersStand.others (old : SendersStand stop sel gens stages) (path : Path (Sourced stop) gens gens') : SendersStand stop sel gens' stages := by
  have sizes : gens.length = gens'.length := List.Forall₂.length_eq path
  have each : ∀ {i : Nat} {g'}, gens'[i]? = some g' → ∃ g, gens[i]? = some g ∧ Relation.ReflTransGen (Sourced stop) g g' := fun {i g'} at' => by
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at'
    refine ⟨gens[i]'(sizes ▸ inside), List.getElem?_eq_getElem _, ?_⟩
    have := (List.forall₂_iff_get.mp path).2 i (sizes ▸ inside) inside
    simpa only [List.get_eq_getElem] using this
  have same' : ∀ {i : Nat} {g'}, gens'[i]? = some g' → QueuePair g' → gens[i]? = some g' := fun at' pair => by
    obtain ⟨g, was, steps⟩ := each at'
    rcases Relation.ReflTransGen.cases_tail steps with eq | ⟨_, _, last⟩
    · rw [eq]; exact was
    · exact absurd pair last.other
  refine ⟨fun at' pair => old.fresh (same' at' pair) pair, fun at' pair => old.stands (same' at' pair) pair, fun at' => ?_⟩
  obtain ⟨g, was, steps⟩ := each at'
  intro kind
  have all : ∀ {g g' : image.FlowGeneratorState}, Relation.ReflTransGen (Sourced stop) g g' → (∀ d, g.kind = .Dcqcn d → Fed stop g d) →
      ∀ d, g'.kind = .Dcqcn d → Fed stop g' d := fun steps start => by
    induction steps with
    | refl => exact start
    | tail _ last ih => exact last.fed ih
  exact all steps (fun d is => old.sources was is) _ kind

/-- A TCP sender, a constant source and a rate source are no queue pairs, and `Fed` says nothing of them. -/
theorem Sourced.tcp {t} (kind : g'.kind = .Tcp t) : Sourced stop g g' :=
  ⟨(by rintro (⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) <;> cases kind.symm.trans is), fun _ _ is => (by cases kind.symm.trans is)⟩

/-- A call that keeps the fixed part of a sender keeps its transport. -/
theorem tcp_fixed {t} (same' : fixedOf g' = fixedOf g) (kind : g.kind = .Tcp t) : ∃ t', g'.kind = .Tcp t' := by
  unfold fixedOf at same'; cases new : g'.kind <;> simp_all

theorem constant_fixed {c} (same' : fixedOf g' = fixedOf g) (kind : g.kind = .Constant c) : ∃ c', g'.kind = .Constant c' := by
  unfold fixedOf at same'; cases new : g'.kind <;> simp_all

theorem rate_fixed {r} (same' : fixedOf g' = fixedOf g) (kind : g.kind = .Rate r) : ∃ r', g'.kind = .Rate r' := by
  unfold fixedOf at same'; cases new : g'.kind <;> simp_all

theorem Sourced.constant {c} (kind : g'.kind = .Constant c) : Sourced stop g g' :=
  ⟨(by rintro (⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) <;> cases kind.symm.trans is), fun _ _ is => (by cases kind.symm.trans is)⟩

theorem Sourced.rate {r} (kind : g'.kind = .Rate r) : Sourced stop g g' :=
  ⟨(by rintro (⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩) <;> cases kind.symm.trans is), fun _ _ is => (by cases kind.symm.trans is)⟩

/-! ## A feedback packet that the host only counts -/

theorem PairStands.tallied (stands : PairStands sel g) (count : U64) :
    PairStands sel { g with feedback := { g.feedback with arrivals := count } } := by
  cases stands with
  | goBackN record s => exact .goBackN record { s with order := { s.order with } }
  | selective record s => exact .selective record { s with inv := { s.inv with } }
  | hpcc s => exact .hpcc { s with valid := { s.valid with } }
  | swift s => exact .swift { s with }

theorem SendersStand.tallied (old : SendersStand stop sel gens stages) {p : Nat} (at' : gens[p]? = some g)
    (awake : QueuePair g → ¬Dormant stages p) (count : U64) :
    SendersStand stop sel (gens.set p { g with feedback := { g.feedback with arrivals := count } }) stages := by
  refine ⟨fun there pair d => ?_, fun there pair d => ?_, fun there kind => ?_⟩
  · rcases at_place at' there with ⟨rfl, rfl⟩ | ⟨_, there⟩
    · exact absurd d (awake pair)
    · exact old.fresh there pair d
  · rcases at_place at' there with ⟨rfl, rfl⟩ | ⟨_, there⟩
    · exact (old.stands at' pair d).tallied count
    · exact old.stands there pair d
  · rcases at_place at' there with ⟨rfl, rfl⟩ | ⟨_, there⟩
    · obtain ⟨limit, le, h⟩ := old.sources at' kind
      exact ⟨limit, le, kind, h.config, h.valid, h.den, h.mirror, h.bytes, h.predicted, h.interval, h.window, h.room⟩
    · exact old.sources there kind

end DispatchProof.OnSpec
