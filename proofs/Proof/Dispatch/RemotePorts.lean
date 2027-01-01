import Proof.Dispatch.AdaptiveLanding

/-! # The remote arrival arm for single and multiple ports -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (decodes kindOf Listed pathsOf)
open scoped HostArm

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage} {HPCC SPRAY TRIM : Bool}

variable {course : Course} {fits : SwitchArm.Facts → Prop}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {a : event.Event} {before out : alloc.vec.Vec event.Event} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

/-- **The arm `switch_remote_arrival` in every run**: FIFO,
    static priority, WFQ, DRR and WRR, each without link control, with PFC and with credits,
    and every packet kind that visits a switch. `rooted` says of the image that the
    link out of a port with link control starts at its LP. -/
theorem remote_arm {A Y : Type} {d : Driver A Rust Y} {payloads : RoleState (family (Role H)) .host → Nat}
    {reached : Reached H}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchRemoteArrival (Routing.arrive HPCC SPRAY TRIM))
    (listed : Listed image fix.identity) (controls : Controls image net course fits) (classes : Classed net)
    (roads : ∀ m ∈ image.nodes, m.kind = .switch → ∀ p, m.id ∈ course p →
      (image.packetIdentity p).kind ≠ .stageNotify ∧ (image.packetIdentity p).kind ≠ .rocePacingTimer)
    (rooted : Rooted image net) (tuned : Tuned image net TRIM) (attempts : Edges.Attempts net fits)
    (sprayed : net.spray.isSome = SPRAY) (alone : HPCC = true → SPRAY = false)
    (uncontrolled : Routing.Uncontrolled net) (prepared : AdaptiveArm.Prepared net fits)
    (courseEq : course = Wiring.courseOf image net (pathsOf fix.chosen))
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchRemoteArrival
      (Lands image (landingsAt (pathsOf fix.chosen) fix.content fix.carried fix.slot)) reached)
    (filled : ∀ {x s}, reached x s → ∀ k, ((hostStorage fix.sent).rows x k).length = (image.stateArena k).length)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image
      (Inv fix.sent image (HostArm.hosts fix.sent) (Ported HPCC TRIM image net) course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image
      (Inv fix.sent image (HostArm.hosts fix.sent) (Ported HPCC TRIM image net) course payloads reached)) :
    Arm buf image (Lands image (landingsAt (pathsOf fix.chosen) fix.content fix.carried fix.slot)) fix.marks .SwitchRemoteArrival := by
  refine ⟨Lands.protocol ids oracle, lands_handles owned ids distinct routes ?_ filled listed attempts run buf held rest'⟩
  · rintro x y node a before out R e empty real ⟨s, there⟩ same owner switch timeless fitted present member visits F ran
    have road := roads _ member rfl _ visits
    -- A cut packet is data, so a packet without a lane shows its own kind.
    have shows : kindOf e.descriptor.kind ≠ .roceTrimmed → (image.packetIdentity a.payload.val).kind = kindOf e.descriptor.kind := by
      intro whole
      rw [listed.packet F.known, Facts.intact whole]; rfl
    have notice : kindOf e.descriptor.kind ≠ .stageNotify :=
      fun is => road.1 (by rw [shows (by rw [is]; decide), is])
    have token : kindOf e.descriptor.kind ≠ .rocePacingTimer :=
      fun is => road.2 (by rw [shows (by rw [is]; decide), is])
    subst net
    have still := run.still there
    cases on : Routing.adaptive x.image with
    | false =>
      rw [Routing.ordinary on] at ran
      have one := switch_layout real on F.old
      have home := rooted.homed still member F.old
      have suited := suited_of tuned still member rfl F.old
      obtain ⟨N, l, seq, T, does⟩ :=
        remote_took controls classes real on empty owner member (F.one one on) home suited notice token ran
      exact ⟨x, N, l, seq, .unchanged still.choosing, T.one one,
        by rw [landingsAt_one _ _ _ _ _ _ (by exact one)]; exact does⟩
    | true =>
      obtain ⟨plan, is, mode⟩ := Routing.adaptive_iff.mp on
      obtain rfl : true = SPRAY := by simpa only [is, Option.isSome_some] using sprayed
      obtain rfl : false = HPCC := by cases HPCC <;> first | rfl | cases alone rfl
      obtain ⟨w, decision, choice, step⟩ :=
        AdaptiveArm.prepare prepared on tuned.nodes courseEq distinct listed still real owner switch member
          visits fitted F.toBeforeArrival ran
      have ws := choice.still still
      have off := SwitchReady.Uncontrolled.of_image uncontrolled on ws
      have input := at_queue F.toAtQueue choice
      have selected : ∀ s j, scalar.TransitionState.switch_port w node a.payload = ok (.Ok (s, j)) →
          fix.slot a = j.val := fun _ _ got =>
        F.slotRead.trans (portRead_arrival ids tuned.nodes (by simp only [descriptor, owner, switch]; exact member)
          owner timeless F.kind (by exact decision) got)
      have ways := adaptive_ingress prepared tuned.nodes owner switch member F.toBeforeArrival present choice
      obtain ⟨_, rfl⟩ := choice.frame
      obtain ⟨N, l, seq, T, does⟩ := adaptive_took (course := course) (fits := fits) off ws tuned rooted controls classes
        (fun goes _ decoded _ _ found home _ flow => ways goes decoded found home flow)
        ⟨real.whole, real.single, real.store, real.counted, real.idle, real.leaves⟩ empty owner
        member input F.ports selected notice token step
      exact ⟨_, N, l, seq, choice, T, does⟩

end DispatchProof.SwitchArrive
