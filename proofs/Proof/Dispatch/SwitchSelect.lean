import Proof.Dispatch.SwitchFirm

/-! # Which packet a switch port serves

The policies of [SwitchFirm.lean](SwitchFirm.lean) say what the shipped function does: under
FIFO, static priority and WFQ it takes the first packet that may leave. `disciplined` names the
same packet by the specification of the discipline: `SpSpec.select` or `WfqSpec.winner` among
the packets whose class is not paused. The service order of the queue (`InOrder`) makes the
two equal in every state of a run, so `disciplined` has the same arm. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchArrive
open scoped HostArm
open HostArm (Paths Wired Listed Known pathsOf)

/-- PFC does not hold the packet back. -/
def unpaused (kept : Kept) (d : RustTime.image.PacketDescriptor) : Bool :=
  match kept.queues with
  | [q] => (pfcOf q.pfc).all fun p => (flowAt kept.net d.flow).all fun f =>
      openAt p.paused_by_controller (PfcControl.Admission.packetClass f d.kind)
  | _ => true

/-- **The packet that a switch port serves**, at its place in the queue. A header or a reply in the
    high FIFO goes first. Among the data packets, under FIFO, static
    priority and WFQ it is the one that the specification of the discipline selects among the
    packets whose class is not paused, if the credits of the link pay for it. DRR and WRR
    already name theirs by `RoundSpec.choose`. -/
noncomputable def disciplined (via : Paths) : Policy where
  pick kept queue seen :=
    if SwitchArm.headers kept ≠ 0 then some 0 else match kept.queues with
    | [q] =>
      if servesHead q then
        ((selects kept (unpaused kept) seen).map queue.idxOf).filter fun i => !onCredit kept || affords kept seen i
      else (switched via).pick kept queue seen
    | _ => (switched via).pick kept queue seen
  start := (switched via).start
  sends := (switched via).sends
  owes := (switched via).owes

/-- The head of a queue that names its packets. -/
theorem head_place {queue : List Nat} {seen : List Seen}
    (named : seen.map (fun x => x.map fun y => y.2.id.val) = queue.map some) :
    ((descriptors seen).head?.map fun d => d.id.val).map queue.idxOf = if queue = [] then none else some 0 := by
  obtain ⟨names, _, _⟩ := descriptors_named named
  rw [← List.head?_map, names]
  cases queue <;> simp

/-- A port with a packet in its high FIFO has no credits, and its data obeys no pause frame. -/
theorem heads_alone {kept : Kept} (mixed : ∀ q, kept.queues = [q] → Compatible q.pfc) (some' : SwitchArm.headers kept ≠ 0) :
    onCredit kept = false ∧ SwitchReady.paused kept = false := by
  unfold SwitchArm.headers at some'
  unfold onCredit SwitchReady.paused
  split at some'
  · rename_i q one
    have mix := mixed q one
    simp only [one]
    constructor
    · cases c : creditOf q.pfc with
      | none => rfl
      | some c => exact absurd (by rw [high_paid c]; rfl) some'
    · cases p : pfcOf q.pfc with
      | none => rfl
      | some p => exact absurd (by rw [high_pause mix p]; rfl) some'
  · exact absurd rfl some'

/-- With a packet in the high FIFO, both policies name its head. -/
theorem high_pick (via : Paths) {kept : Kept} {queue : List Nat} {seen : List Seen}
    (mixed : ∀ q, kept.queues = [q] → Compatible q.pfc) (some' : SwitchArm.headers kept ≠ 0) :
    (switched via).pick kept queue seen = (disciplined via).pick kept queue seen := by
  obtain ⟨credit, pfc⟩ := heads_alone mixed some'
  simp only [disciplined]
  rw [ite_eq_left some', switched, (Policy.by_no credit).1, controlled, (Policy.by_no pfc).1]
  simp only [SwitchReady.trimmed, ite_eq_right some']; rfl

/-- **On an ordered queue the specification selects the packet that the function takes.** -/
theorem disciplined_pick (via : Paths) {kept : Kept} {queue : List Nat} {seen : List Seen} (order : InOrder kept (behind kept seen))
    (mixed : ∀ q, kept.queues = [q] → Compatible q.pfc)
    (named : seen.map (fun x => x.map fun y => y.2.id.val) = queue.map some) :
    (switched via).pick kept queue seen = (disciplined via).pick kept queue seen := by
  by_cases high : SwitchArm.headers kept = 0
  swap
  · exact high_pick via mixed high
  simp only [disciplined]
  rw [ite_eq_right (fun no => no high)]
  rw [behind_all high] at order
  split
  · rename_i q one
    split
    · rename_i head
      have byH : byHead kept = true := by simpa only [byHead, one] using head
      have first : pfcOf q.pfc = none → (selects kept (unpaused kept) seen).map queue.idxOf = heads.pick kept queue seen := by
        intro none'
        have all : unpaused kept = fun _ => true := funext fun d => by simp only [unpaused, one, none']; rfl
        rw [all, ← order.head one, head_place named]; rfl
      cases credit : onCredit kept with
      | true =>
        have none' : pfcOf q.pfc = none := by
          simp only [onCredit, one] at credit
          rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp only [h, creditOf] at credit <;>
            first | rfl | cases credit
        rw [switched, (Policy.by_yes credit).1, first none']
        simp only [credited, bare, byH, ite_true, Bool.not_true, Bool.false_or]
      | false =>
        have all : ∀ o : Option Nat, o.filter (fun _ => true) = o := fun o => by cases o <;> rfl
        simp only [Bool.not_false, Bool.true_or, all]
        rw [switched, (Policy.by_no credit).1, controlled]
        cases pfc : pfcOf q.pfc with
        | none =>
          have free : SwitchReady.paused kept = false := by simp only [SwitchReady.paused, one, pfc]; rfl
          rw [(Policy.by_no free).1, first pfc]
          simp only [SwitchReady.trimmed, high, bare, byH, ite_true]
        | some p =>
          have held : SwitchReady.paused kept = true := by simp only [SwitchReady.paused, one, pfc]; rfl
          rw [(Policy.by_yes held).1, (Policy.by_yes byH).1, ← order.served one]
          have same : unpaused kept = fun d => (flowAt kept.net d.flow).all fun f =>
              openAt p.paused_by_controller (PfcControl.Admission.packetClass f d.kind) :=
            funext fun d => by simp only [unpaused, one, pfc]; rfl
          simp only [openHeads, one, pfc, Option.bind_some, firstOpen, same]
    · rfl
  · rfl

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage} {HPCC SPRAY TRIM : Bool}

/-- Two policies that differ in how they name the packet have the same effect. -/
theorem Took.names {sentBits : SentBits} {policy policy' : Policy}
    {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
    {slot : Nat} {R N : Row Kept} (T : Took sentBits HPCC SPRAY TRIM policy x y node parent before out slot R N)
    (pick : policy.pick R.rest R.queue (seenIn x R.queue) = policy'.pick R.rest R.queue (seenIn x R.queue))
    (start : policy.start = policy'.start) (sends : policy.sends = policy'.sends)
    (owes : policy.owes = policy'.owes) :
    Took sentBits HPCC SPRAY TRIM policy' x y node parent before out slot R N := by
  have counts : (counting HPCC policy).start = (counting HPCC policy').start := by simp only [counting, start]
  have marks : marksLeaving policy = marksLeaving policy' := by
    funext kept seen i a; simp only [marksLeaving, start]
  cases T with
  | idle moved free nothing after packets none records silent =>
    exact .idle moved free (pick ▸ nothing) after packets none records silent
  | serve moved free picks at' fits after stored named store frame novel table lengths source choice path arrives departs
      started prior send records handed sacked settled wrote =>
    exact .serve moved free (pick ▸ picks) at' fits (counts ▸ after) stored named store (sends ▸ frame) novel (marks ▸ table)
      lengths source choice path arrives departs started prior send records handed sacked (owes ▸ settled) (marks ▸ wrote)

/-- At a port with an empty high FIFO each start keeps the discipline, or leaves a queue without an order to keep. -/
theorem switched_order (via : Paths) {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event}
    (good : Linked HPCC TRIM image net kept) (low : SwitchArm.headers kept = 0) (rest : List Seen) :
    SameOrder kept ((switched via).start kept seen i parent) rest := by
  refine .turn (fun q' one' => ?_) rest
  cases credit : onCredit kept with
  | true =>
    rw [switched, (Policy.by_yes credit).2.1] at one'
    exact credited_order via one'
  | false =>
    rw [switched, (Policy.by_no credit).2.1, controlled] at one'
    have free := good.free credit
    cases pfc : SwitchReady.paused kept with
    | false =>
      rw [(Policy.by_no pfc).2.1] at one'
      simp only [SwitchReady.trimmed, low, ite_true] at one'
      exact bare_order one'
    | true =>
      rw [(Policy.by_yes pfc).2.1] at one'
      cases head : byHead kept with
      | true => rw [(Policy.by_yes head).2.1] at one'; exact draining_order via one'
      | false =>
        rw [(Policy.by_no head).2.1] at one'
        exact openRounds_order via ((opens_head (free.paused pfc)).2 head).1 one'

theorem disciplined_starts (via : Paths) : Starts (disciplined via) (Ported HPCC TRIM image net) where
  keeps := (ported_starts via).keeps
  clock := (ported_starts (HPCC := HPCC) (TRIM := TRIM) (image := image) (net := net) via).clock
  order {kept _ _ _ _} good mix picks := by
    by_cases low : SwitchArm.headers kept = 0
    · exact ⟨switched_order via good.1 low, behind_low low _ _ _⟩
    · exact (ported_starts via).order good mix ((high_pick via mix low).trans picks)
  mixed := (ported_starts (HPCC := HPCC) (TRIM := TRIM) (image := image) (net := net) via).mixed
  wires := (ported_starts (HPCC := HPCC) (TRIM := TRIM) (image := image) (net := net) via).wires
  classes good lines unique named picks short later :=
    (ported_starts (HPCC := HPCC) (TRIM := TRIM) (image := image) (net := net) via).classes good lines unique named
      ((disciplined_pick via lines.order lines.controls named).trans picks) short later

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
    (routes : Routes d .SwitchTxReady (step HPCC SPRAY TRIM))
    (wired : Wired image net (pathsOf fix.chosen) course (Known reached)) (listed : Listed image fix.identity)
    (controls : Controls image net course fits)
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
      (fun real good here owner switch fitted single ahead run => by
        obtain ⟨R, N, T⟩ := switched_took real switch fitted (fun r at' => (good r at').1) (fun r at' => (single r at').1)
          (fun r at' => (single r at').2) ahead (moded here.choose_spec) owner run
        obtain ⟨⟨_, named, _⟩, lines⟩ := single R T.moved.old
        exact ⟨R, N, T.names (disciplined_pick _ lines.order lines.controls named) rfl rfl rfl⟩)
      ((disciplined_starts _).counting Ported.metering)
      (fun mem owner good onNet out source sent => switched_frames controls mem owner good.1 onNet out source sent) tuned filled wired listed run buf held rest'⟩

end DispatchProof.SwitchReady
