import Proof.Dispatch.SwitchCreditArrival
import Proof.Dispatch.SwitchFirm
import Proof.Dispatch.SwitchPaused
import Proof.Dispatch.SwitchPfcArrival
import Proof.Dispatch.SwitchRepaid
import Proof.Dispatch.Wired

/-! # The arm `switch_remote_arrival`

A pause frame, a resume frame and a credit return change the link control of the port that
they name. Every other packet joins the queue of the port or is dropped. `landings` says so,
and `remote_arm` proves that the shipped function does it. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (decodes kindOf Listed pathsOf)
open scoped HostArm

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage} {HPCC SPRAY TRIM : Bool}

/-! ## The protocol -/

/-- An arriving packet at a port, by the link control of the port. -/
def queueing (via : HostArm.Paths) (kept : Kept) : Bool → Bool → List Seen → Option Content → Raw → U64 → Option (Landing Kept) :=
  if onCredit kept = true then creditedArrival via kept else if SwitchReady.paused kept = true then meteredArrival via kept else arrival kept

/-- **What a switch does with an arriving packet.** `via` is the path of a sprayed packet, `content` is each packet as it was sent,
    and `carried` its telemetry record, if there is one. A packet that joins the queue brings its
    record (`Landing.bring`); the record of a packet that is dropped goes with it. -/
noncomputable def landings (via : HostArm.Paths) (content : Nat → Nat → Option Content) (carried : Nat → Nat → SideRecords) : Landings (Role H)
  | .host, _, _, _ => none
  | .switch, input, a, seq =>
    match (content a.payload.val a.target.val).map fun c => c.2.kind with
    | some (RustTime.image.PacketKind.Pfc _) => pauses content .switch input a seq
    | some (RustTime.image.PacketKind.CreditReturn _) => repays content .switch input a seq
    | _ => (queueing via input.privateState.rest input.privateState.wake input.committedService.isEmpty
        input.privateState.waiting (content a.payload.val a.target.val) a seq).map
          (·.bring a.payload.val (carried a.payload.val a.target.val))

/-! ## The one fact about a port -/

theorem ported_metered {kept : Kept} (good : Ported HPCC TRIM image net kept) (is : SwitchReady.paused kept = true) :
    Metered HPCC image net kept := by
  have free : onCredit kept = false := by
    by_contra credit
    have credit := (good.1.credited (by simpa using credit)).2
    unfold SwitchReady.paused at is
    split at is
    · rename_i q one
      obtain ⟨c, which, _⟩ := credit q one
      rw [credit_alone which] at is; cases is
    · cases is
  rcases (good.1.free free).paused is with ⟨port, watched⟩ | ⟨port, _, watched⟩ <;>
    exact ⟨fun q one => ⟨(good.2.1 q one).1, (port q one).1.1, (good.2.1 q one).2.1, (good.2.1 q one).2.2 (by
      obtain ⟨p, which⟩ := (port q one).1.1; rw [which]; rfl)⟩, watched⟩

/-- A port with PFC or credits does not trim. -/
theorem untrimmed {kept : Kept} (mixed : ∀ q, kept.queues = [q] → Compatible q.pfc)
    (link : ∀ q, kept.queues = [q] → pfcOf q.pfc ≠ none ∨ creditOf q.pfc ≠ none) : Unstamped kept := by
  intro q one trims
  have mix := mixed q one
  rcases link q one with pfc | credit
  · refine absurd ?_ pfc
    rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | port) <;> rw [h] at mix trims <;>
      first | exact absurd rfl trims | rfl | exact (mix trims).1
  · refine absurd ?_ credit
    rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | port) <;> rw [h] at trims <;> first | exact absurd rfl trims | rfl

theorem metered_linked {kept : Kept} (good : Metered HPCC image net kept) : Linked HPCC TRIM image net kept ∧ Firm HPCC kept := by
  obtain ⟨port, watched⟩ := good
  refine ⟨.inl (.inr ?_), fun q one => ?_⟩
  · by_cases one : ∃ q, kept.queues = [q]
    · obtain ⟨q, one⟩ := one
      obtain ⟨_, control, known, fifo⟩ := port q one
      cases head : servesHead q with
      | true =>
        refine .inl ⟨fun q' one' => ?_, watched⟩
        obtain rfl := List.singleton_inj.mp (one.symm.trans one')
        exact ⟨⟨control, known⟩, head⟩
      | false =>
        refine .inr ⟨fun q' one' => ?_, ?_, watched⟩
        · obtain rfl := List.singleton_inj.mp (one.symm.trans one')
          exact ⟨⟨control, known⟩, head⟩
        · cases order : kept.order with
          | none => rfl
          | some o => exact absurd (fifo (by rw [order]; rfl)) (fifo_heads head)
    · exact .inl ⟨fun q eq => (one ⟨q, eq⟩).elim, watched⟩
  · obtain ⟨adm, _, known, fifo⟩ := port q one
    exact ⟨adm, known, fun _ => fifo⟩

theorem metered_ported {kept : Kept} (good : Metered HPCC image net kept)
    (mixed : ∀ q, kept.queues = [q] → Compatible q.pfc) : Ported HPCC TRIM image net kept :=
  ⟨(metered_linked good).1, (metered_linked (TRIM := true) good).2, untrimmed mixed fun q one => .inl fun no => by
    obtain ⟨_, ⟨p, which⟩, _⟩ := good.1 q one
    rw [which] at no; cases no⟩

theorem ported_funded {kept : Kept} (good : Ported HPCC TRIM image net kept) (is : onCredit kept = true) :
    Funded HPCC image net kept :=
  ⟨(good.1.credited is).2, fun q one => (good.2.1 q one).1⟩

theorem funded_ported {kept : Kept} (off : TRIM = false) (good : Funded HPCC image net kept) : Ported HPCC TRIM image net kept := by
  refine ⟨.inr ⟨off, good.1⟩, fun q one => ?_, fun q one trims => ?_⟩
  rotate_right
  · obtain ⟨c, which, _⟩ := good.1 q one
    refine absurd ?_ trims
    rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | port) <;> rw [h] at which <;> first | rfl | cases which
  obtain ⟨c, which, told, _⟩ := good.1 q one
  exact ⟨good.2 q one, told, fun no => by rw [credit_alone which] at no; cases no⟩

theorem ported_bare {kept : Kept} (good : Ported HPCC TRIM image net kept) (credit : onCredit kept = false)
    (pfc : SwitchReady.paused kept = false) : Bare kept ∧ Steady HPCC kept :=
  ⟨(good.1.free credit).free pfc, fun q one => ⟨(good.2.1 q one).1, (good.2.1 q one).2.1, good.2.2 q one⟩⟩

theorem bare_ported {kept : Kept} (good : Bare kept ∧ Steady HPCC kept) : Ported HPCC TRIM image net kept := by
  refine ⟨.inl (.inl good.1), fun q one => ⟨(good.2 q one).1, (good.2 q one).2.1, fun no => ?_⟩,
    fun q one => (good.2 q one).2.2⟩
  rw [(good.1 q one).1] at no; cases no

/-- A pause or resume frame keeps the fact. -/
theorem ported_paused (rest : Kept) (q : RustTime.image.SwitchQueueState) (control : RustTime.image.PfcQueueState)
    (sets : _) (order : Option Order) (good : Ported HPCC TRIM image net rest) (one : rest.queues = [q])
    (which : pfcOf q.pfc = some control) (same : order = rest.order ∨ q.scheduler = .Fifo) :
    Ported HPCC TRIM image net
      { rest with queues := [{ q with pfc := withPfc q.pfc { control with paused_by_controller := sets } }], order := order } := by
  have metered := ported_metered good (by simp only [SwitchReady.paused, one, which]; rfl)
  obtain ⟨port, watched⟩ := metered
  obtain ⟨adm, _, known, fifo⟩ := port q one
  suffices again : Metered HPCC image net
      { rest with queues := [{ q with pfc := withPfc q.pfc { control with paused_by_controller := sets } }], order := order } by
    refine ⟨(metered_linked again).1, (metered_linked (TRIM := true) again).2, fun q' one' trims w is => ?_⟩
    obtain rfl := List.singleton_inj.mp one'
    refine good.2.2 q one (fun none' => trims ?_) w is
    revert none'
    rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | port) <;> intro none' <;> first | rfl | exact none'
  refine ⟨fun q' one' => ?_, fun q' p' egress l one' has link look m mem => ?_⟩ <;>
    obtain rfl := List.singleton_inj.mp one'
  · refine ⟨adm, ⟨_, pfcOf_with _ _⟩, fun off => (withPfc_int which _).1.trans (known off), fun some => ?_⟩
    rcases same with same | head
    · exact fifo (same ▸ some)
    · exact head
  · obtain rfl := Option.some.inj ((pfcOf_with _ _).symm.trans has)
    exact watched q control egress l one which link look m mem

/-- A credit return keeps the fact. -/
theorem ported_repaid (rest : Kept) (q : RustTime.image.SwitchQueueState) (c c' : RustTime.image.CreditQueueState)
    (good : Ported HPCC TRIM image net rest) (one : rest.queues = [q]) (which : creditOf q.pfc = some c)
    (same : c'.ingresses = c.ingresses) :
    Ported HPCC TRIM image net { rest with queues := [{ q with pfc := withCredit q.pfc c' }] } := by
  have on : onCredit rest = true := by simp only [onCredit, one, which]; rfl
  obtain ⟨port, adm⟩ := ported_funded good on
  obtain ⟨c0, is, told, lanes⟩ := port q one
  obtain rfl : c0 = c := by rw [is] at which; exact Option.some.inj which
  refine funded_ported (good.1.credited on).1 ⟨fun q' one' => ?_, fun q' one' => ?_⟩ <;> obtain rfl := List.singleton_inj.mp one'
  · exact ⟨c', creditOf_with _ _, fun off => (withCredit_int is _).1.trans (told off), fun egress l link look m mem => lanes egress l link look m (same ▸ mem)⟩
  · exact adm q one

/-! ## The effect -/

variable {course : Course} {fits : SwitchArm.Facts → Prop}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {x y : Rust}
  {node : RustTime.image.NodeDescriptor} {a : event.Event} {before out : alloc.vec.Vec event.Event} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

theorem _root_.DispatchProof.SwitchReady.Touched.to {good good' : Kept → Prop} {m : NodeDescriptor} {N : Row Kept} {l : Landing Kept} {seq : U64}
    (T : Touched image course fits fix.sent good x y m a R N e l seq before out) (fine : good' l.rest) :
    Touched image course fits fix.sent good' x y m a R N e l seq before out :=
  { T with good := fine }

/-- A packet that joins a queue is data or feedback. -/
theorem queueing_travels {kind : RustTime.image.PacketKind} (pfc : ∀ h, kind ≠ .Pfc h)
    (credit : ∀ h, kind ≠ .CreditReturn h) (notice : kindOf kind ≠ .stageNotify) (token : kindOf kind ≠ .rocePacingTimer) :
    (kindOf kind).deliveryLane = some .service := by
  cases kind <;> first | rfl | exact absurd rfl (pfc _) | exact absurd rfl (credit _) | exact absurd rfl notice | exact absurd rfl token

/-- **The effect of the shipped function** at each switch port. -/
theorem remote_took (controls : Controls image x.image course fits) (classes : Classed x.image)
    (real : Real (hostStorage fix.sent) x) (empty : before.val = []) (owner : node.id = a.target)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (F : Facing SPRAY x.image (Ported HPCC TRIM image x.image) fix x a node.state_slot.val R e)
    (home : Homed x.image a.target R.rest) (suited : Suited image TRIM a.target.val R.rest)
    (notice : kindOf e.descriptor.kind ≠ .stageNotify) (token : kindOf e.descriptor.kind ≠ .rocePacingTimer)
    (run : scalar.switch.TransitionState.switch_remote_arrival HPCC SPRAY TRIM x node a before = ok (.Ok (), y, out)) :
    ∃ N l seq, Touched image course fits fix.sent (Ported HPCC TRIM image x.image) x y
        ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq before out ∧
      landings (pathsOf fix.chosen) fix.content fix.carried .switch (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq
        = some l := by
  unfold scalar.switch.TransitionState.switch_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok d =>
  obtain ⟨e', stored, rfl⟩ := HostArm.packet_read real.store read
  obtain rfl : e' = e := Option.some.inj (stored.symm.trans F.stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have idle : R.busy.toList.isEmpty = R.busy.isNone := by cases R.busy <;> rfl
  -- A packet that joins the queue.
  have joins (pfc : ∀ h, e'.descriptor.kind ≠ .Pfc h) (credit : ∀ h, e'.descriptor.kind ≠ .CreditReturn h)
      (run : scalar.switch.TransitionState.queued_arrival HPCC SPRAY TRIM x node a e'.descriptor before = ok (.Ok (), y, out)) :
      ∃ N l seq, Touched image course fits fix.sent (Ported HPCC TRIM image x.image) x y
          ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e' l seq before out ∧
        landings (pathsOf fix.chosen) fix.content fix.carried .switch (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq
          = some l := by
    have goes : (factsOf e'.descriptor).travels := queueing_travels pfc credit notice token
    have shows : ∀ seq, landings (pathsOf fix.chosen) fix.content fix.carried .switch
        (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq =
          (queueing (pathsOf fix.chosen) R.rest R.wake R.busy.isNone (seenIn x R.queue) (some (e'.sourceTime, e'.descriptor)) a seq).map
            (·.bring a.payload.val (fix.carried a.payload.val a.target.val)) := by
      intro seq
      simp only [landings, F.sent, Option.map_some]
      cases is : e'.descriptor.kind <;>
        first | exact absurd is (pfc _) | exact absurd is (credit _) | (rw [← idle]; rfl)
    unfold queueing at shows
    cases onC : onCredit R.rest with
    | true =>
      obtain ⟨N, l, seq, T, does⟩ := credited_touched (course := course) (fits := fits) real owner F
        (ported_funded F.good onC) suited goes run
      exact ⟨N, l, seq, T.to (funded_ported (F.good.1.credited onC).1 T.good), by rw [shows, onC]; exact does⟩
    | false =>
    cases onP : SwitchReady.paused R.rest with
    | true =>
      obtain ⟨N, l, seq, T, does⟩ := metered_touched controls classes real empty owner member F
        (ported_metered F.good onP) home suited goes run
      exact ⟨N, l, seq, T.to (metered_ported T.good T.lines.controls), by rw [shows, onC, onP]; exact does⟩
    | false =>
      obtain ⟨bare, steady⟩ := ported_bare F.good onC onP
      obtain ⟨N, l, seq, T, does⟩ := bare_touched (image := image) (course := course) (fits := fits) real empty owner F
        bare steady suited goes run
      exact ⟨N, l, seq, T.to (bare_ported T.good), by rw [shows, onC, onP]; exact does⟩
  cases is : e'.descriptor.kind with
  | Pfc header =>
    rw [is] at run
    obtain ⟨N, l, seq, T, does⟩ := paused_took (image := image) (course := course) (fits := fits) ported_paused real F is run
    exact ⟨N, l, seq, T, by simp only [landings, F.sent, Option.map_some, is]; exact does⟩
  | CreditReturn header =>
    rw [is] at run
    obtain ⟨N, l, seq, T, does⟩ := repaid_took (image := image) (course := course) (fits := fits) ported_repaid real owner F is run
    exact ⟨N, l, seq, T, by simp only [landings, F.sent, Option.map_some, is]; exact does⟩
  | _ =>
    rw [is] at run joins
    exact joins (fun _ no => by cases no) (fun _ no => by cases no) run

/-! ## The arm -/

/-- **The arm `switch_remote_arrival` in every run**: FIFO,
    static priority, WFQ, DRR and WRR, each without link control, with PFC and with credits,
    and every packet kind that visits a switch. `rooted` says of the image that the
    link out of a port with link control starts at its LP. -/
theorem remote_arm {A Y : Type} {d : Driver A Rust Y} {payloads : RoleState (family (Role H)) .host → Nat}
    {reached : Reached H}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchRemoteArrival (scalar.switch.TransitionState.switch_remote_arrival HPCC SPRAY TRIM))
    (listed : Listed image fix.identity) (controls : Controls image net course fits) (classes : Classed net)
    (roads : ∀ m ∈ image.nodes, m.kind = .switch → ∀ p, m.id ∈ course p →
      (image.packetIdentity p).kind ≠ .stageNotify ∧ (image.packetIdentity p).kind ≠ .rocePacingTimer)
    (rooted : Rooted image net) (tuned : Tuned image net TRIM) (attempts : Edges.Attempts net fits)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchRemoteArrival
      (Lands image (landings (pathsOf fix.chosen) fix.content fix.carried)) reached)
    (filled : ∀ {x s}, reached x s → ∀ k, ((hostStorage fix.sent).rows x k).length = (image.stateArena k).length)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image
      (Inv fix.sent image (HostArm.hosts fix.sent) (Ported HPCC TRIM image net) course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image
      (Inv fix.sent image (HostArm.hosts fix.sent) (Ported HPCC TRIM image net) course payloads reached)) :
    Arm buf image (Lands image (landings (pathsOf fix.chosen) fix.content fix.carried)) fix.marks .SwitchRemoteArrival := by
  refine ⟨Lands.protocol ids oracle, lands_handles owned ids distinct routes ?_ filled listed attempts run buf held rest'⟩
  · rintro x y node a before out R e empty real ⟨s, there⟩ same owner member visits F ran
    have road := roads _ member rfl _ visits
    -- A cut packet is data, so a packet without a lane shows its own kind.
    have shows : kindOf e.descriptor.kind ≠ .roceTrimmed → (image.packetIdentity a.payload.val).kind = kindOf e.descriptor.kind := by
      intro whole
      rw [listed.packet F.known, Facts.intact whole]; rfl
    have home := rooted.homed (run.still there) member F.old
    have suited := suited_of tuned (run.still there) member rfl F.old
    subst same
    exact remote_took controls classes real empty owner member F home suited
      (fun is => road.1 (by rw [shows (by rw [is]; decide), is])) (fun is => road.2 (by rw [shows (by rw [is]; decide), is])) ran

end DispatchProof.SwitchArrive
