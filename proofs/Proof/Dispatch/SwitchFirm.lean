import Proof.Dispatch.SwitchCreditArm
import Proof.Dispatch.SwitchArrive

/-! # The one fact about every switch port

All arms of a run assume the same fact about each port. `Ported` is that fact for a run
without HPCC: the link control of the port (`Linked`), and what the validator checks and no
call changes (`Firm`). A start and a completion keep it. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchArrive
open HostArm (Paths Wired Listed Known pathsOf)

/-- **What no call changes at a port**: the validator accepted its ECN policy, it has no
    telemetry, and only a FIFO queue with PFC has a class order. -/
def Firm (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → QueueRole.Admitted q.drop_mark ∧ intOf q.pfc = none ∧
    ((pfcOf q.pfc).isSome = true → kept.order.isSome = true → q.scheduler = .Fifo)

/-- **The fact that every arm of a run without HPCC keeps.** -/
def Ported (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) : Prop :=
  Linked image net kept ∧ Firm kept

/-- `kept'` has the queue of `kept`, with a new scheduler and a new link control at most. -/
theorem Firm.along {kept kept' : Kept} (firm : Firm kept)
    (step : ∀ q', kept'.queues = [q'] → ∃ q, kept.queues = [q] ∧ q'.drop_mark = q.drop_mark ∧
      (intOf q.pfc = none → intOf q'.pfc = none) ∧ ((pfcOf q'.pfc).isSome = true → (pfcOf q.pfc).isSome = true) ∧
      (kept'.order.isSome = true → kept.order.isSome = true ∧ (q.scheduler = .Fifo → q'.scheduler = .Fifo))) :
    Firm kept' := by
  intro q' one'
  obtain ⟨q, one, policy, plain, paused, order⟩ := step q' one'
  obtain ⟨adm, none', fifo⟩ := firm q one
  exact ⟨policy ▸ adm, plain none', fun is some => (order some).2 (fifo (paused is) (order some).1)⟩

/-- A FIFO queue serves its head. -/
theorem fifo_heads {q : RustTime.image.SwitchQueueState} (fair : servesHead q = false) : q.scheduler ≠ .Fifo :=
  fun is => by simp [servesHead, is] at fair

theorem intOf_withPfc {c : Option RustTime.image.SwitchLinkControl} (p : RustTime.image.PfcQueueState)
    (none' : intOf c = none) : intOf (withPfc c p) = none := by
  rcases c with _ | (_ | _ | _ | _ | _) <;> simp_all [intOf, withPfc]

theorem intOf_withCredit {c : Option RustTime.image.SwitchLinkControl} (p : RustTime.image.CreditQueueState)
    (none' : intOf c = none) : intOf (withCredit c p) = none := by
  rcases c with _ | (_ | _ | _ | _ | _) <;> simp_all [intOf, withCredit]

/-- A credit state replaces no PFC state. -/
theorem pfcOf_withCredit {c : Option RustTime.image.SwitchLinkControl} (p : RustTime.image.CreditQueueState)
    (is : (pfcOf (withCredit c p)).isSome = true) : (pfcOf c).isSome = true := by
  rcases c with _ | (_ | _ | _ | _ | _) <;> simp_all [pfcOf, withCredit]

theorem Firm.bare {kept : Kept} (firm : Firm kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    Firm (bare.start kept seen i parent) := by
  rcases bare_start kept seen i parent with eq | ⟨q, scheduler, one, fair, _, eq⟩ <;> rw [eq]
  · exact firm
  · refine firm.along fun q' one' => ?_
    obtain rfl := List.singleton_inj.mp one'
    exact ⟨q, one, rfl, id, id, fun some => ⟨some, fun is => absurd is (fifo_heads fair)⟩⟩

theorem Firm.draining {via : Paths} {kept : Kept} (firm : Firm kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    Firm (draining via kept seen i parent) := by
  rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
    ⟨q, p, _, _, _, _, _, _, p', one, which, _, _, _, _, _, eq⟩ <;> rw [eq]
  · exact firm.along fun q one => ⟨q, one, rfl, id, id, fun no => by cases no⟩
  · refine firm.along fun q' one' => ?_
    obtain rfl := List.singleton_inj.mp one'
    exact ⟨q, one, rfl, intOf_withPfc p', fun _ => by rw [which]; rfl,
      fun some => ⟨by simpa only [dequeued, Option.isSome_map] using some, id⟩⟩

theorem Firm.started {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage} {via : Paths}
    {kept : Kept} (good : Ported image net kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    Firm ((switched via).start kept seen i parent) := by
  obtain ⟨linked, firm⟩ := good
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
    | false => rw [(Policy.by_no pfc).2.1]; exact firm.bare seen i parent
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
  {hosts : Rust → List (Row H)}

/-- **A start keeps the fact.** -/
theorem ported_starts (via : Paths) : Starts (switched via) (Ported image net) where
  keeps {_ seen i parent} good := ⟨(switched_starts via).keeps good.1, Firm.started good seen i parent⟩
  clock good := (switched_starts (image := image) (net := net) via).clock good.1
  order good := (switched_starts (image := image) (net := net) via).order good.1
  wires good := (switched_starts (image := image) (net := net) via).wires good.1
  classes good := (switched_starts (image := image) (net := net) via).classes good.1

/-- **The arm `switch_tx_ready` in every run without HPCC**: FIFO, static priority,
    WFQ, DRR and WRR, each without link control, with PFC and with credits.
    Per-packet spraying may be on or off. -/
theorem ported_arm {A Y : Type} {d : Driver A Rust Y}
    {course : Course} {payloads : RoleState (family (Role H)) .host → Nat} {reached : Reached H}
    {fits : SwitchArm.Facts → Prop} {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
    (other : Port (Role H))
    (agree : ∀ x y : Rust, x.hosts = y.hosts → x.tcp_sent_segments = y.tcp_sent_segments →
      x.image = y.image → hosts x = hosts y)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchTxReady (step false SPRAY))
    (wired : Wired image net (pathsOf fix.chosen) course (Known reached)) (listed : Listed image fix.identity)
    (controls : Controls image net course fits)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchTxReady
      (Serves image (switchPort (pathsOf fix.chosen) (switched (pathsOf fix.chosen)) other)) reached)
    (filled : ∀ {x s}, reached x s → ∀ k, ((storage fix.sent hosts).rows x k).length = (image.stateArena k).length)
    (moded : ∀ {x s}, reached x s → x.spray.isSome = SPRAY)
    (buf : TimerBuffer d (view (storage fix.sent hosts) image
      (Inv fix.sent image hosts (Ported image net) course payloads reached)))
    (held : buf.held = (storage fix.sent hosts).timers)
    (rest' : buf.rest = Rest (storage fix.sent hosts) image
      (Inv fix.sent image hosts (Ported image net) course payloads reached)) :
    Arm buf image (Serves image (switchPort (pathsOf fix.chosen) (switched (pathsOf fix.chosen)) other)) fix.marks
      .SwitchTxReady :=
  ⟨Serves.protocol ids oracle,
    ready_handles agree owned ids distinct routes
      (fun real good here owner single run => switched_took real (fun r at' => (good r at').1) (fun r at' => (single r at').1)
        (fun r at' => (single r at').2) (moded here.choose_spec) owner run)
      (ported_starts _)
      (fun mem owner good => switched_frames controls mem owner good.1) filled wired listed run buf held rest'⟩

end DispatchProof.SwitchReady
