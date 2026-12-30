import Proof.Dispatch.SwitchCreditArm
import Proof.Dispatch.SwitchArrive

/-! # The one fact about every switch port

All arms of a run assume the same fact about each port. `Ported` is that fact: the link
control of the port (`Linked`), and what the validator checks and no call changes (`Firm`).
A start and a completion keep it, and so does the byte counter of HPCC (`Ported.metering`). -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchArrive
open HostArm (Paths Wired Listed Known pathsOf)
open scoped HostArm

/-- **What no call changes at a port**: the validator accepted its ECN policy, it has
    telemetry only in a run with HPCC, and only a FIFO queue with PFC has a class order. -/
def Firm (HPCC : Bool) (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → QueueRole.Admitted q.drop_mark ∧ Telemetric HPCC q.pfc ∧
    ((pfcOf q.pfc).isSome = true → kept.order.isSome = true → q.scheduler = .Fifo)

/-- A port that trims has no WFQ. The validator says so, and no call changes it. -/
def Unstamped (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → trimOf q.pfc ≠ none → ∀ wfq, q.scheduler ≠ .WeightedFairQueue wfq

/-- **The fact that every arm of a run keeps.** -/
def Ported (HPCC TRIM : Bool) (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) : Prop :=
  Linked HPCC TRIM image net kept ∧ Firm HPCC kept ∧ Unstamped kept

variable {HPCC TRIM : Bool}

/-- A call that keeps the wires and the WFQ state of a port keeps `Unstamped`. -/
theorem Unstamped.along {kept kept' : Kept} (old : Unstamped kept)
    (wires : HostArm.wiresOf kept'.queues = HostArm.wiresOf kept.queues)
    (wfq : ∀ w, wfqOf kept' = some w → ∃ w0, wfqOf kept = some w0) : Unstamped kept' := by
  intro q' one' trims w is
  rw [one'] at wires
  obtain ⟨q, one, eq⟩ := List.map_eq_singleton_iff.mp wires.symm
  have tuned : tuningOf q = tuningOf q' := (Prod.mk.inj (Prod.mk.inj eq).2).2
  obtain ⟨w0, was⟩ := wfq w (by simp only [wfqOf, one', is])
  simp only [wfqOf, one] at was
  refine old q one (fun none' => trims ?_) w0 (by revert was; cases q.scheduler <;> simp)
  have := congrArg Tuning.trims tuned
  simp only [tuningOf, none', Option.isSome_none] at this
  exact Option.isSome_eq_false_iff.mp this.symm |> Option.isNone_iff_eq_none.mp

/-- `kept'` has the queue of `kept`, with a new scheduler and a new link control at most. -/
theorem Firm.along {kept kept' : Kept} (firm : Firm HPCC kept)
    (step : ∀ q', kept'.queues = [q'] → ∃ q, kept.queues = [q] ∧ q'.drop_mark = q.drop_mark ∧
      (intOf q.pfc = none → intOf q'.pfc = none) ∧ ((pfcOf q'.pfc).isSome = true → (pfcOf q.pfc).isSome = true) ∧
      (kept'.order.isSome = true → kept.order.isSome = true ∧ (q.scheduler = .Fifo → q'.scheduler = .Fifo))) :
    Firm HPCC kept' := by
  intro q' one'
  obtain ⟨q, one, policy, plain, paused, order⟩ := step q' one'
  obtain ⟨adm, none', fifo⟩ := firm q one
  exact ⟨policy ▸ adm, fun off => plain (none' off), fun is some => (order some).2 (fifo (paused is) (order some).1)⟩

/-- A FIFO queue serves its head. -/
theorem fifo_heads {q : RustTime.image.SwitchQueueState} (fair : servesHead q = false) : q.scheduler ≠ .Fifo :=
  fun is => by simp [servesHead, is] at fair

theorem intOf_withPfc {c : Option RustTime.image.SwitchLinkControl} (p : RustTime.image.PfcQueueState)
    (none' : intOf c = none) : intOf (withPfc c p) = none := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> simp_all [intOf, withPfc]

theorem intOf_withCredit {c : Option RustTime.image.SwitchLinkControl} (p : RustTime.image.CreditQueueState)
    (none' : intOf c = none) : intOf (withCredit c p) = none := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> simp_all [intOf, withCredit]

/-- A credit state replaces no PFC state. -/
theorem pfcOf_withCredit {c : Option RustTime.image.SwitchLinkControl} (p : RustTime.image.CreditQueueState)
    (is : (pfcOf (withCredit c p)).isSome = true) : (pfcOf c).isSome = true := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> simp_all [pfcOf, withCredit]

theorem Firm.bare {kept : Kept} (firm : Firm HPCC kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    Firm HPCC (bare.start kept seen i parent) := by
  rcases bare_start kept seen i parent with eq | ⟨q, scheduler, one, fair, _, eq⟩ <;> rw [eq]
  · exact firm
  · refine firm.along fun q' one' => ?_
    obtain rfl := List.singleton_inj.mp one'
    exact ⟨q, one, rfl, id, id, fun some => ⟨some, fun is => absurd is (fifo_heads fair)⟩⟩

/-- The start of a port that may trim. -/
theorem Firm.trimmed {kept : Kept} (firm : Firm HPCC kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    Firm HPCC ((trimmed SwitchReady.bare).start kept seen i parent) := by
  simp only [SwitchReady.trimmed]
  split
  · exact firm.bare seen i parent
  · obtain ⟨order, _, same | ⟨size, same⟩⟩ := headersFirst_start kept seen i parent
    · exact firm.along fun q' one' => ⟨q', same ▸ one', rfl, id, id, fun some => ⟨order ▸ some, id⟩⟩
    · refine firm.along fun q' one' => ?_
      rw [same] at one'
      obtain ⟨q, one, rfl⟩ := List.map_eq_singleton_iff.mp one'
      refine ⟨q, one, rfl, fun none' => ?_, fun is => by rwa [pfc_shortened] at is, fun some => ⟨order ▸ some, id⟩⟩
      rw [← none']
      rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> rfl

theorem Firm.draining {via : Paths} {kept : Kept} (firm : Firm HPCC kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    Firm HPCC (draining via kept seen i parent) := by
  rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
    ⟨q, p, _, _, _, _, _, _, p', one, which, _, _, _, _, _, eq⟩ <;> rw [eq]
  · exact firm.along fun q one => ⟨q, one, rfl, id, id, fun no => by cases no⟩
  · refine firm.along fun q' one' => ?_
    obtain rfl := List.singleton_inj.mp one'
    exact ⟨q, one, rfl, intOf_withPfc p', fun _ => by rw [which]; rfl,
      fun some => ⟨by simpa only [dequeued, Option.isSome_map] using some, id⟩⟩

theorem Firm.started {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage} {via : Paths}
    {kept : Kept} (good : Ported HPCC TRIM image net kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    Firm HPCC ((switched via).start kept seen i parent) := by
  obtain ⟨linked, firm, _⟩ := good
  cases credit : onCredit kept with
  | true =>
    rw [switched, (Policy.by_yes credit).2.1]
    have base := firm.bare seen i parent
    rcases credited_start via kept seen i parent with eq | ⟨q, _, c, one, _, eq⟩ <;> rw [eq]
    · exact base
    · refine base.along fun q' one' => ?_
      obtain rfl := List.singleton_inj.mp one'
      exact ⟨q, one, rfl, intOf_withCredit c, pfcOf_withCredit c, fun some => ⟨some, id⟩⟩
  | false =>
    rw [switched, (Policy.by_no credit).2.1, controlled]
    have free := linked.free credit
    cases pfc : paused kept with
    | false => rw [(Policy.by_no pfc).2.1]; exact firm.trimmed seen i parent
    | true =>
      rw [(Policy.by_yes pfc).2.1]
      have base := firm.draining (via := via) seen i parent
      cases head : byHead kept with
      | true => rw [(Policy.by_yes head).2.1]; exact base
      | false =>
        rw [(Policy.by_no head).2.1]
        obtain ⟨port, _, _⟩ := (opens_head (free.paused pfc)).2 head
        rcases openRounds_start via kept seen i parent with eq | ⟨q, scheduler, one, _, eq⟩ <;> rw [eq]
        · exact base
        · refine base.along fun q' one' => ?_
          obtain rfl := List.singleton_inj.mp one'
          exact ⟨q, one, rfl, id, id, fun some => ⟨some, fun is =>
            absurd is (fifo_heads (draining_port (via := via) (seen := seen) (i := i) (parent := parent) port q one).2)⟩⟩

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage} {SPRAY : Bool}

/-- New telemetry keeps the fact. -/
theorem Ported.metering {kept : Kept} (on : HPCC = true) (good : Ported HPCC TRIM image net kept) (int : hpcc.SwitchIntState) :
    Ported HPCC TRIM image net (metering kept int) := by
  refine ⟨good.1.counted on int, fun q one => ?_, fun q one trims => ?_⟩
  · obtain ⟨q0, one0, rfl⟩ := metering_queue one
    obtain ⟨policy, _, fifo⟩ := good.2.1 q0 one0
    exact ⟨policy, fun off => (by rw [on] at off; cases off), fun is => fifo (by rwa [pfcOf_int] at is)⟩
  · obtain ⟨q0, one0, rfl⟩ := metering_queue one
    refine good.2.2 q0 one0 fun none' => trims ?_
    rw [← none']
    rcases q0.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;> rfl

/-- **A start keeps the fact.** -/
theorem ported_starts (via : Paths) : Starts (switched via) (Ported HPCC TRIM image net) := by
  have base := switched_starts (HPCC := HPCC) (TRIM := TRIM) (image := image) (net := net) via
  exact {
    keeps := fun {_ seen i parent} good => ⟨base.keeps good.1, Firm.started good seen i parent,
      good.2.2.along (base.wires good.1) fun w is => ⟨w, (base.clock good.1).symm.trans is⟩⟩
    clock := fun good => base.clock good.1
    order := fun good => base.order good.1
    mixed := fun good => base.mixed good.1
    wires := fun good => base.wires good.1
    classes := fun good => base.classes good.1 }

end DispatchProof.SwitchReady
