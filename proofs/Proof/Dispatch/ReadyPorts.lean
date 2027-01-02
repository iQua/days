import Proof.Dispatch.SwitchReadyArm
import Proof.Dispatch.Uncontrolled

/-! # Switch service in controlled and adaptive images -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchArrive
open scoped HostArm
open HostArm (Paths Wired Listed Known pathsOf)

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage} {HPCC SPRAY TRIM : Bool}

/-- **The arm `switch_tx_ready` in every run**: FIFO, static priority,
    WFQ, DRR and WRR, each without link control, with PFC and with credits.
    HPCC and per-packet spraying may be on or off. The port serves the packet that the specification
    of its discipline selects. -/
theorem ported_arm {A Y : Type} {d : Driver A Rust Y}
    {course : Course} {payloads : RoleState (family (Role H)) .host → Nat} {reached : Reached H}
    {fits : SwitchArm.Facts → Prop} {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    (other : Port (Role H))
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (sprayed : net.spray.isSome = SPRAY) (alone : HPCC = true → SPRAY = false)
    (uncontrolled : Routing.Uncontrolled net)
    (routes : Routes d .SwitchTxReady (step HPCC SPRAY TRIM))
    (wired : Wired image net (pathsOf fix.chosen) course (Known reached)) (listed : Listed image fix.identity)
    (controls : Controls image net course fits) (rooted : SwitchArrive.Rooted image net)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchTxReady
      (Serves image (portOf HPCC TRIM fix (disciplined (pathsOf fix.chosen)) other)) reached)
    (tuned : Tuned image net TRIM)
    (filled : ∀ {x s}, reached x s → ∀ k, ((hostStorage fix.sent).rows x k).length = (image.stateArena k).length)
    (moded : ∀ {x s}, reached x s → x.spray.isSome = SPRAY)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image
      (Inv fix.sent image (HostArm.hosts fix.sent) (Ported HPCC TRIM image net) course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image
      (Inv fix.sent image (HostArm.hosts fix.sent) (Ported HPCC TRIM image net) course payloads reached)) :
    Arm buf image (Serves image (portOf HPCC TRIM fix (disciplined (pathsOf fix.chosen)) other)) fix.marks
      .SwitchTxReady :=
  ⟨Serves.protocol ids oracle,
    ready_handles owned ids distinct routes
      (fun {x y node a blank out} real still good here owner switch member selected lanes input ahead run => by
        cases on : Routing.adaptive x.image with
        | false =>
          have localOne := fun r h => (input r h).one (switch_layout real on h) on
          have linked : ∀ r ∈ (hostStorage fix.sent).rows x .switch, Linked HPCC TRIM image net r.rest := by
            intro r mem
            obtain ⟨_, hit⟩ := List.mem_iff_getElem?.mp mem
            exact ((Configured.one (switch_layout real on hit)).mp (good r mem)).1
          obtain ⟨R, N, T⟩ := switched_took real on switch (fun r h => (localOne r h).1) linked
            (fun r h => (localOne r h).2.1) (fun r h => (localOne r h).2.2) ahead.one
            (moded here.choose_spec) owner run
          obtain ⟨_, ⟨_, named, _⟩, lines⟩ := localOne R T.moved.old
          rw [selected.one real on run]
          have step := T.names (policy' := disciplined (pathsOf fix.chosen))
            (disciplined_pick _ lines.order lines.controls named) rfl rfl rfl
          refine ⟨R, N, fieldsOf R, R, N, ?_⟩
          rw [Policy.atRow_one (switch_layout real on T.moved.old)]
          refine ⟨step.one (switch_layout real on T.moved.old), ?_⟩
          intro i first pick was active
          have net : R.rest.net = x.image := (step.one (switch_layout real on T.moved.old)).moved.network
          rw [net, on] at active
          cases active
        | true =>
          rw [still.image] at on
          obtain ⟨plan, is, _⟩ := Routing.adaptive_iff.mp on
          obtain rfl : true = SPRAY := by simpa only [is, Option.isSome_some] using sprayed
          obtain rfl : false = HPCC := by cases HPCC <;> first | rfl | cases alone rfl
          exact adaptive_ready (Uncontrolled.of_image uncontrolled on still) real switch selected still rooted member lanes input ahead run)
      ((disciplined_starts _).counting Ported.metering) (fun _ _ _ h => h)
      (fun mem owner good onNet out source sent => switched_frames controls mem owner good.1 onNet out source sent) tuned filled wired listed run buf held rest'⟩

end DispatchProof.SwitchReady
