import Proof.Dispatch.OnSpec.Monitors

/-! # A switch port with pause frames

An arriving packet is counted at the monitor of its incoming link and class, and it can cause a pause frame. The port serves
a packet that its discipline chooses among the classes that are not paused, and the departure can cause a resume frame.
A pause or resume frame that arrives changes the set of controllers of its class. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive Assembly
open PfcControl
open HostArm (Paths flowOf)
open ControlFrame (frameOf)

/-- The port has pause frames, and neither credits nor telemetry. -/
def Metered (HPCC : Bool) (kept : Kept) : Prop := onCredit kept = false ∧ SwitchReady.paused kept = true ∧ HPCC = false

/-- **The children of a step at a monitored port**: first the pause or resume frame that the monitor asks for, then `rest`.
    `frameOf` is none if the monitor asks for no frame, or if its id or its time do not fit a word. -/
def Answers (net : image.SimulationImage) (a : Raw) (signals : Threshold.Signals) (children : List DaysExecutor.Event)
    (rest : DaysExecutor.Event → Prop) : Prop :=
  ∃ seq own, children = ((frameOf net signals.1 a seq).toList.map fun f => f.1.wire) ++ own ∧ ∀ e ∈ own, rest e

/-- The packet stays in the queue. -/
def Stays (policy : Option LeanGuard.Days.Semantics.Aqm.Action) : Prop := policy = some .enqueue ∨ policy = some .mark

instance (policy : Option LeanGuard.Days.Semantics.Aqm.Action) : Decidable (Stays policy) := inferInstanceAs (Decidable (_ ∨ _))

/-- **What a monitored port does with a packet.** The monitor is the one of the link that the packet came over. A packet that
    does not fit the buffer of its class is dropped without a decision. For any other packet TailDrop or ECN decides, and a packet
    that stays is counted. -/
def MeteredTakes (via : Paths) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (input : RoleState Rows .switch)
    (res : TransitionResult Rows .switch) : Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ q p time packet f v bytes arrived lane small signals u policy p', kept.queues = [q] ∧ pfcOf q.pfc = some p ∧
    content a.payload.val a.target.val = some (time, packet) ∧ flowOf kept.net packet.flow = some f ∧
    kept.bytes = some v ∧ v.val[0]? = some bytes ∧ arrived.val = kept.arrived.val + 1 ∧
    lane.val = Admission.packetClass f packet.kind ∧
    let incoming := enteredOver kept.net (via packet.id) a.target q.egress_link f packet.kind
    Threshold.arrive (counts a packet incoming lane) (meter p incoming lane small) (Threshold.decision (QueueRole.verdict a.target
      ((QueueRole.policyOf q.drop_mark q.queue_capacity_packets).decide waiting.length bytes.val (QueueRole.onEntry q.drop_mark packet)
        (QueueSpec.variate kept.net.seed.val a.target.val 0 a.payload.val)))) = .ok ⟨policy, u⟩ ∧
    Gauged p p' incoming lane small signals u ∧ Answers kept.net a signals res.children (·.kind = .txReady) ∧
    if Stays policy then ∃ place after charged, ∃ record : SideRecords, Placed kept.net q after waiting packet a.key.time_ns place ∧
      charged.val = bytes.val + packet.size_bytes.val ∧
      res.nextState.serviceQueue = input.serviceQueue.insertIdx place a.payload.val ∧
      (a.payload.val ∈ res.nextState.marked ↔ mark = true ∨ policy = some .mark) ∧
      res.nextState.privateState.rest =
        { kept with queues := [{ after with pfc := withPfc q.pfc p' }], arrived := arrived, bytes := some (v.set 0#usize charged)
                    order := queued kept.order lane, records := brought kept.records a.payload.val record.1
                    options := brought kept.options a.payload.val record.2 }
    else ∃ dropped, dropped.val = kept.dropped.val + 1 ∧ res.nextState.serviceQueue = input.serviceQueue ∧
      res.nextState.privateState.rest =
        { kept with queues := [{ q with pfc := withPfc q.pfc p' }], arrived := arrived, dropped := dropped }

/-- **What a monitored port sends.** The discipline chooses among the packets whose class is not paused. The packet leaves the
    queue and the monitor of its incoming link. -/
def MeteredSends (via : Paths) (a : Raw) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch) : Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ q p after i id time packet egress lane incoming small signals u p', kept.queues = [q] ∧ pfcOf q.pfc = some p ∧
    Chosen q (unpaused kept) waiting id after ∧ input.serviceQueue[i]? = some id ∧
    waiting[i]? = some (some (time, packet)) ∧ q.egress_link = some egress ∧
    SwitchReady.laneOf kept.net (via packet.id) egress packet = some (lane, incoming) ∧
    Threshold.drain (counts a packet incoming lane) (meter p incoming lane small) = some u ∧
    Gauged p p' incoming lane small signals u ∧ Answers kept.net a signals res.children (·.payload = id) ∧
    res.nextState.committedService = [id] ∧ res.nextState.serviceQueue = input.serviceQueue.eraseIdx i ∧
    res.nextState.privateState.rest =
      { leaving kept waiting i with queues := [{ after with pfc := withPfc q.pfc p' }], order := dequeued kept.order lane }

/-- The frame that the event `a` brings, as the PFC specification reads it. -/
def frameAt (a : Raw) (header : image.PfcHeader) : PfcControl.Frame :=
  ⟨a.target.val, a.key.time_ns.val, a.key.origin_node.val, a.key.origin_seq.val, a.payload.val,
    ⟨header.controlled_link.val, header.priority.val, header.pause⟩⟩

/-- **What a pause or resume frame does at a switch port.** The sets of controllers, the ready bit and the wake-up are the ones of
    the PFC specification for every mask that reads as the sets. The first pause frame at a FIFO port also builds the order of the
    classes. The queue, the monitors and the packet in service stay. -/
def Commanded (content : Nat → Nat → Option Content) (a : Raw) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch) :
    Prop :=
  let kept := input.privateState.rest
  let waiting := input.privateState.waiting
  ∃ q p time packet header, ∃ sets : SwitchArm.Paused, ∃ seq, kept.queues = [q] ∧ pfcOf q.pfc = some p ∧
    content a.payload.val a.target.val = some (time, packet) ∧ packet.kind = .Pfc header ∧
    q.egress_link = some header.controlled_link ∧
    (∀ mask : LeanGuard.Days.Semantics.Pfc.PauseMask, Reception.Holds HostArm.holders p.paused_by_controller mask → (∀ i, 8 ≤ i → mask.getD i [] = []) →
      let step := PfcControl.step
        ⟨mask, HostArm.queuedAs kept.net input.serviceQueue waiting, input.committedService.head?, input.privateState.wake, seq⟩ (frameAt a header)
      Reception.Holds HostArm.holders sets step.port.mask ∧ res.nextState.privateState.wake = step.port.ready ∧ res.children = step.children) ∧
    res.nextState.serviceQueue = input.serviceQueue ∧ res.nextState.committedService = input.committedService ∧
    res.nextState.privateState.waiting = waiting ∧
    res.nextState.privateState.rest =
      { kept with queues := [{ q with pfc := withPfc q.pfc { p with paused_by_controller := sets } }]
                  order := ordered header.pause q.scheduler kept.net kept.order waiting }

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
  {h : model.TransitionHandler}

/-- Every flow has valid classes. -/
theorem class_small {net : image.SimulationImage} (classes : Classed net) {packet : image.PacketDescriptor} {f : image.FlowDescriptor}
    (known : flowOf net packet.flow = some f) : Admission.packetClass f packet.kind < 8 := by
  obtain ⟨c, _, value, _, which⟩ := Admission.packet_priority_refines f packet.kind
  obtain ⟨one, two⟩ := classes _ _ known
  rw [← value]
  rcases which with rfl | rfl
  exacts [one, two]

/-- High and cut admissions belong to the trimming gate. Only an ordinary enqueue or mark stays here. -/
theorem stays_iff (choice : Option scalar.QueueAdmissionAction) :
    stays choice = true ↔ choice = some .Enqueue ∨ choice = some .Mark := by
  rcases choice with _ | (_ | _ | _ | _ | _) <;> simp [stays]

theorem marks_iff (choice : Option scalar.QueueAdmissionAction) :
    SwitchArrive.marks choice = true ↔ choice.map Threshold.policyAction = some .mark := by
  rcases choice with _ | (_ | _ | _ | _ | _) <;> simp [SwitchArrive.marks, Threshold.policyAction]

private theorem stays_raw (policy : Option LeanGuard.Days.Semantics.Aqm.Action) :
    stays (policy.map Threshold.raw) = true ↔ Stays policy := by
  rw [stays_iff]
  rcases policy with _ | (_ | _ | _) <;> simp [Stays, Threshold.raw]

private theorem marks_raw (policy : Option LeanGuard.Days.Semantics.Aqm.Action) :
    SwitchArrive.marks (policy.map Threshold.raw) = true ↔ policy = some .mark := by
  rw [marks_iff]
  rcases policy with _ | (_ | _ | _) <;> rfl

/-- A packet that does not stay causes no frame. -/
theorem quiet_drop {ε : Type} {t : Threshold.Trigger} {m : Option LeanGuard.Days.LinkReplay.Monitor}
    {d : Except ε LeanGuard.Days.Semantics.Aqm.Action} {policy u} (step : Threshold.arrive t m d = .ok ⟨policy, u⟩)
    (gone : ¬Stays policy) : u.record = none := by
  unfold Threshold.arrive at step
  split at step
  · cases step; rfl
  · cases d with
    | error => cases step
    | ok action =>
      simp only [Except.map, Except.ok.injEq, Threshold.Arrival.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      have : action = .drop := by cases action <;> simp_all [Stays]
      subst this
      cases m <;> simp

/-- **Each packet at a monitored switch port is a step of the PFC monitor, of the queue policy and of the discipline.** -/
theorem metered_takes (port : OnSpec.Port a.key.time_ns.val input) (plain : Metered r.HPCC input.privateState.rest)
    (classes : Classed input.privateState.rest.net)
    (good : ∀ q p, input.privateState.rest.queues = [q] → pfcOf q.pfc = some p → PauseSound p)
    (frame : ∀ time packet, r.values.content a.payload.val a.target.val = some (time, packet) → ∀ header, packet.kind ≠ .Pfc header)
    (call : Lands r.image (landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried) h
      (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    MeteredTakes (HostArm.pathsOf r.values.chosen) r.values.content a mark input res := by
  obtain ⟨credit, pfc, telemetry⟩ := plain
  obtain ⟨⟨q0, one⟩, clock, _, _⟩ := port
  obtain ⟨p, q, busy, marks, l, call⟩ := call
  have absent := call.absent
  have valid := call.valid
  rw [call.result]
  obtain rfl := call.read
  have one : p.rest.queues = [q0] := one
  have repaid : creditOf q0.pfc = none := by simpa only [onCredit, one, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using credit
  obtain ⟨l, arrive, rfl⟩ := joining one (fun time packet came header kind => absurd kind (frame time packet came header))
    (fun _ _ _ _ _ => repaid) call.does
  have plain (via) : queueing via p.rest = meteredArrival via p.rest := by
    unfold queueing; rw [show onCredit p.rest = false from credit, show SwitchReady.paused p.rest = true from pfc]; rfl
  rw [plain] at arrive
  unfold meteredArrival meteredArrivalAt at arrive
  rw [one] at arrive
  split at arrive
  rotate_left
  · cases arrive
  rename_i q1 v time packet eq bytes came
  obtain rfl := List.singleton_inj.mp eq
  split at arrive
  rotate_left
  · cases arrive
  rename_i ps held arrived f which first count known
  split at arrive
  · cases arrive
  rename_i lane classed
  split at arrive
  · cases arrive
  rename_i choice signals ps' gauged
  have value := lane_value classed
  have small : lane.val < 8 := value ▸ class_small classes known
  obtain ⟨policy, u, rfl, spec, moved⟩ := gauge_spec (good _ _ one which) small gauged
  refine ⟨q0, ps, time, packet, f, v, held, arrived, lane, small, signals, u, policy, ps', one, which, came,
    known, bytes, first, sum_of count, value, spec, moved, ?_⟩
  split at arrive
  · rename_i kept
    rw [ite_eq_left ((stays_raw _).mp kept)]
    dsimp only at arrive
    split at arrive
    rotate_left
    · cases arrive
    rename_i place after charged next joins charge _
    obtain rfl := Option.some.inj arrive
    refine ⟨⟨seq, ?own, ?all, ?ready⟩, place, after, charged, r.values.carried a.payload.val a.target.val, placed one clock.valid joins,
      sum_of charge, rfl, ?_, rfl⟩
    case own => exact (if (q0.egress_link.isSome && busy.isEmpty && !p.wake && openAt ps.paused_by_controller lane.val) = true
      then [Host.wake a next] else []).map Recorded.wire
    case all =>
      change List.map _ ((Option.map _ _).toList ++ _) = _
      rw [List.map_append]
      congr 1
      rw [meteredPlan_one (by simp : ([] : List image.SwitchQueueState).length ≤ 1)]
      cases frameOf p.rest.net signals.1 a seq <;> rfl
    case ready =>
      intro e mem
      obtain ⟨x, mem, rfl⟩ := List.mem_map.mp mem
      split at mem
      · rw [List.mem_singleton.mp mem]; rfl
      · cases mem
    exact (marks_of (marked := SwitchArrive.marks (policy.map Threshold.raw)) absent valid rfl rfl call.mem).trans (by rw [marks_raw])
  · rename_i dropped
    have dropped : ¬Stays policy := fun s => dropped ((stays_raw _).mpr s)
    rw [ite_eq_right dropped]
    obtain ⟨lost, count, rfl⟩ := Option.map_eq_some_iff.mp arrive
    have still : signals.1 = none := by
      have := moved.1.output.frame
      rw [quiet_drop spec dropped] at this
      simpa using this
    refine ⟨⟨seq, [], ?_, fun _ no => by cases no⟩, lost, sum_of count, rfl, rfl⟩
    rw [still]; rfl

/-- What the link control settles at a port with pause frames. -/
theorem owes_open {via : Paths} {kept : Kept} {waiting : List Seen} {i : Nat} (credit : onCredit kept = false)
    (pfc : SwitchReady.paused kept = true) (owes : (switched via).owes kept waiting i a) :
    (SwitchReady.drained via kept waiting i a).isSome = true := by
  rw [switched, Policy.owes_no credit, controlled, Policy.owes_yes pfc] at owes
  cases head : byHead kept with
  | true => rw [Policy.owes_yes head] at owes; exact owes
  | false => rw [Policy.owes_no head] at owes; exact owes

/-- The frame that such a port sends. -/
theorem sends_open {via : Paths} {kept : Kept} {waiting : List Seen} {i : Nat} (credit : onCredit kept = false)
    (pfc : SwitchReady.paused kept = true) : (switched via).sends kept waiting i a seq = resumes via kept waiting i a seq := by
  rw [switched, (Policy.by_no credit).2.2, controlled, (Policy.by_yes pfc).2.2]
  cases head : byHead kept with
  | true => rw [(Policy.by_yes head).2.2]; rfl
  | false => rw [(Policy.by_no head).2.2]; rfl

/-- The packet that such a port picks is the choice of its discipline among the open classes. -/
theorem chosen_open {via : Paths} {kept : Kept} {queue : List Nat} {waiting : List Seen} {i payload : Nat} {lane : Usize}
    {q : image.SwitchQueueState} {p p' : image.PfcQueueState} (one : kept.queues = [q]) (credit : onCredit kept = false)
    (pfc : SwitchReady.paused kept = true) (which : pfcOf q.pfc = some p) (mixed : Compatible q.pfc)
    (picks : (disciplined via).pick kept queue waiting = some i) (at' : queue[i]? = some payload)
    (eq : draining via kept waiting i a = { leaving kept waiting i with
      queues := [{ q with pfc := withPfc q.pfc p' }], order := dequeued kept.order lane }) :
    ∃ after, Chosen q (unpaused kept) waiting payload after ∧
      (disciplined via).start kept waiting i a = { leaving kept waiting i with
        queues := [{ after with pfc := withPfc q.pfc p' }], order := dequeued kept.order lane } := by
  change ∃ after, _ ∧ (switched _).start kept waiting i a = _
  have low : SwitchArm.headers kept = 0 := by simp only [SwitchArm.headers, one, high_pause mixed which, List.length_nil]
  simp only [disciplined, low, ne_eq, not_true_eq_false, ite_false, one] at picks
  rw [switched, (Policy.by_no credit).2.1, controlled, (Policy.by_yes pfc).2.1]
  cases head : servesHead q with
  | true =>
    simp only [head, ite_true, credit, Bool.not_false, Bool.true_or] at picks
    have : (selects kept (unpaused kept) waiting).map queue.idxOf = some i := by
      clear eq
      cases h : (selects kept (unpaused kept) waiting).map queue.idxOf <;> simp_all
    obtain ⟨x, found, place⟩ := Option.map_eq_some_iff.mp this
    obtain rfl := named_at at' place.symm
    refine ⟨q, chosen_head one head found, ?_⟩
    rw [(Policy.by_yes (by simp only [byHead, one, head])).2.1]
    exact eq
  | false =>
    simp only [head, Bool.false_eq_true, ite_false] at picks
    have other : byHead kept = false := by simp only [byHead, one, head]
    rw [switched, (Policy.by_no credit).1, controlled, (Policy.by_yes pfc).1, (Policy.by_no other).1] at picks
    obtain ⟨service, turns, place⟩ := Option.map_eq_some_iff.mp picks
    obtain rfl := named_at at' place.symm
    refine ⟨{ q with scheduler := installed q.scheduler service.after }, ?_, ?_⟩
    · have found := turns
      simp only [openTurn, one, which] at found
      cases round : roundOf q.scheduler with
      | none => rw [round] at found; cases found
      | some state =>
        simp only [round] at found
        split at found
        · rename_i served spec
          subst found
          have open' : unpaused kept = fun d => (flowAt kept.net d.flow).all fun f =>
              openAt p.paused_by_controller (Admission.packetClass f d.kind) := by
            funext d; simp only [unpaused, one, which, Option.all_some]
          rw [open']
          exact chosen_round head round spec
        · cases found
    · rw [(Policy.by_no other).2.1]
      simp only [openRounds, eq, turns]

/-- **Each packet that a monitored switch port sends is the choice of its discipline among the classes that are not paused**, or
    no packet may leave and nothing changes. -/
theorem metered_sends (port : OnSpec.Port a.key.time_ns.val input) (plain : Metered r.HPCC input.privateState.rest)
    (classes : Classed input.privateState.rest.net)
    (good : ∀ q p, input.privateState.rest.queues = [q] → pfcOf q.pfc = some p → PauseSound p)
    (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    MeteredSends (HostArm.pathsOf r.values.chosen) a input res ∨
      SwitchRests a input ∧ res.nextState.privateState.rest = input.privateState.rest := by
  obtain ⟨credit, pfc, telemetry⟩ := plain
  obtain ⟨q0, one⟩ := port.single
  obtain ⟨p, q, marks, _, _, ready, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one port.layout).mp call
  have single : p.layout = none := port.layout
  split at pick
  · rename_i none'
    obtain ⟨_, rfl⟩ := pick
    exact .inr ⟨.wake ready fun q id after one choice => picks_chosen one choice none', by simp [idleFrame, Private.spend, single, spent]⟩
  rename_i i picks
  obtain ⟨s, d, arr, next, leaves, _, _, rfl⟩ := pick
  have one : p.rest.queues = [q0] := one
  have credit : onCredit p.rest = false := credit
  have pfc : SwitchReady.paused p.rest = true := pfc
  have settled := leaves.handed.2.2
  rw [leaves.parent] at settled
  have drains : (SwitchReady.drained (HostArm.pathsOf r.values.chosen) p.rest p.waiting i a).isSome = true := owes_open credit pfc settled
  rcases draining_eq (HostArm.pathsOf r.values.chosen) p.rest p.waiting i a with ⟨none', _⟩ |
    ⟨q1, ps, packet, time, egress, lane, incoming, signals, ps', one', which, here, link, lanes, settles, drain, eq⟩
  · rw [none'] at drains; cases drains
  obtain rfl := List.singleton_inj.mp (one.symm.trans one')
  obtain ⟨f, known, value⟩ := lane_class lanes
  have small : lane.val < 8 := value ▸ class_small classes known
  obtain ⟨u, spec, moved⟩ := settle_spec (good _ _ one which) small settles
  have picks : (disciplined (HostArm.pathsOf r.values.chosen)).pick p.rest q p.waiting = some i := picks
  obtain ⟨after, chosen, start⟩ := chosen_open one credit pfc which (port.lined.controls _ one) picks leaves.at' eq
  refine .inl ⟨q0, ps, after, i, s.payload.val, time, packet, egress, lane, incoming, small, signals, u, ps', one, which, chosen,
    leaves.at', here, link, lanes, spec, moved, ⟨seq, (servicePair s d arr next).map Recorded.wire, ?_, ?_⟩, by simp only [serveFrame, Private.engage, single], rfl, ?_⟩
  · change List.map _ ((Option.map _ ((switched _).sends p.rest p.waiting i a seq)).toList ++ _) = _
    have sends : (switched (HostArm.pathsOf r.values.chosen)).sends p.rest p.waiting i a seq = frameOf p.rest.net signals.1 a seq := by
      refine (sends_open credit pfc).trans ?_
      simp only [resumes, drain, Option.bind_some]
    rw [sends, List.map_append]
    congr 1
    cases frameOf p.rest.net signals.1 a seq <;> rfl
  · intro e mem
    simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  · change (counting r.HPCC (disciplined _)).start p.rest p.waiting i a = _
    simp only [counting, telemetry, Bool.false_eq_true, ite_false]
    exact start

/-- The sets of controllers that a mask reads are in order. -/
theorem ordered_mask {sets : SwitchArm.Paused} (good : ∀ s ∈ sets.val, Ascending s) {mask : LeanGuard.Days.Semantics.Pfc.PauseMask}
    (before : Reception.Holds HostArm.holders sets mask) (i : Nat) (less : i < 8) : (mask.getD i []).Pairwise (· < ·) := by
  obtain ⟨s, at', view⟩ := before i less
  rw [← view]
  exact List.pairwise_map.mpr (good s (List.mem_of_getElem? at'))

/-- The sets of controllers stay in order. -/
theorem ascending_after {f : PfcControl.Frame} {sets sets' : SwitchArm.Paused} (good : ∀ s ∈ sets.val, Ascending s)
    (after : ∀ mask, Reception.Holds HostArm.holders sets mask → (∀ i, 8 ≤ i → mask.getD i [] = []) →
      Reception.Holds HostArm.holders sets' (f.maskAfter mask)) : ∀ s ∈ sets'.val, Ascending s := by
  intro s mem
  obtain ⟨mask, before, outside⟩ := HostArm.mask_exists sets
  obtain ⟨i, less, eq⟩ := List.getElem_of_mem mem
  have less : i < 8 := by simpa using less
  obtain ⟨s', at', view⟩ := after mask before outside i less
  obtain rfl : s' = s := by
    rw [← eq]; exact (List.getElem?_eq_some_iff.mp at').2.symm
  exact List.pairwise_map.mp
    (view ▸ PfcControl.step_strict ⟨mask, [], none, false, 0⟩ f i (ordered_mask good before i less))

theorem sound_after {p : image.PfcQueueState} {f : PfcControl.Frame} {sets : SwitchArm.Paused} (good : PauseSound p)
    (after : ∀ mask, Reception.Holds HostArm.holders p.paused_by_controller mask → (∀ i, 8 ≤ i → mask.getD i [] = []) →
      Reception.Holds HostArm.holders sets (f.maskAfter mask)) : PauseSound { p with paused_by_controller := sets } :=
  ⟨good.monitors, ascending_after good.sets after⟩

/-- What a frame does to the sets of controllers. -/
theorem commanded_sound {old : SwitchArm.Paused} {header : image.PfcHeader} {change : scalar.pfc.Change} {sets : SwitchArm.Paused}
    (arrives : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0) (good : ∀ s ∈ old.val, Ascending s)
    (step : HostArm.Commands a header old change sets) :
    ∀ mask, Reception.Holds HostArm.holders old mask →
      change.released = PfcControl.released ⟨mask, [], none, false, 0⟩ (frameAt a header) ∧
        Switch.Mask change.paused ((frameAt a header).maskAfter mask) ∧ Reception.Holds HostArm.holders sets ((frameAt a header).maskAfter mask) := by
  have small : header.priority.val < 8 := by
    obtain ⟨_, _, _, _, _, at', _⟩ := step
    simpa using (List.getElem?_eq_some_iff.mp at').1
  have control : Reception.Control a header (frameAt a header) := ⟨by
    obtain ⟨⟨_, _, _, _⟩, _, _, _⟩ := a
    cases arrives
    simp only [EventProof.wire, EventProof.key, frameAt, PfcControl.Frame.event, phase]
    rfl, rfl, rfl, rfl, small⟩
  exact fun mask before =>
    HostArm.command_spec (p := ⟨mask, [], none, false, 0⟩) step control before (ordered_mask good before _ small)

/-- The wake-up of the port, as the PFC specification writes it. -/
theorem issued {header : image.PfcHeader} (next : Option event.PayloadId) :
    (next.toList.map fun id => Host.wake { a with payload := id } seq).map Recorded.wire =
      (next.map UScalar.val).toList.map (child (frameAt a header) seq.val) := by
  cases next <;> rfl

/-- The local reservation token of a PAUSE or RESUME, including its
    position in the physical queue. This works for any port index. -/
theorem command_token {old : SwitchArm.Paused} {header : image.PfcHeader}
    {change : scalar.pfc.Change} {sets : SwitchArm.Paused}
    (arrives : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (good : ∀ s ∈ old.val, Ascending s) (step : HostArm.Commands a header old change sets)
    (net : image.SimulationImage) (line : List Seen) (busy : List Nat) (ready : Bool) (seq : U64)
    {q : List Nat} (words : ∀ x ∈ q, ∃ id : event.PayloadId, id.val = x) :
    ∀ mask, Reception.Holds HostArm.holders old mask → (∀ i, 8 ≤ i → mask.getD i [] = []) →
      (if change.released = true ∧ busy = [] ∧ ready = false then
        (HostArm.firstClear net change.paused q line).map tokenOf else none).map UScalar.val =
      PfcControl.wake ⟨mask, HostArm.queuedAs net q line, busy.head?, ready, seq.val⟩ (frameAt a header) := by
  have spec := commanded_sound arrives phase good step
  intro mask before outside
  obtain ⟨released, gates, _⟩ := spec mask before
  have outside' : ∀ i, 8 ≤ i → ((frameAt a header).maskAfter mask).getD i [] = [] := fun i big =>
    (PfcControl.step_other_priority ⟨mask, [], none, false, 0⟩ (frameAt a header)
      (by have := gates; obtain ⟨_, _, _, _, _, at', _⟩ := step
          have : header.priority.val < 8 := by simpa using (List.getElem?_eq_some_iff.mp at').1
          change i ≠ header.priority.val; omega)).trans (outside i big)
  have first : (HostArm.firstClear net change.paused q line) =
      (PfcControl.eligible ((frameAt a header).maskAfter mask) (HostArm.queuedAs net q line)).map PfcControl.Waiting.payload := by
    rw [PfcControl.eligible, HostArm.queuedAs, List.find?_map, Option.map_map, HostArm.firstClear]
    have : (fun q : Nat × Seen => HostArm.clear net change.paused q.2) =
        (fun w : PfcControl.Waiting => LeanGuard.Days.Semantics.Pfc.eligible ((frameAt a header).maskAfter mask) w.priority) ∘
          (fun q => ⟨q.1, HostArm.seenClass net q.2⟩) := funext fun q => HostArm.clear_spec gates outside' q.2
    rw [this]; rfl
  have fits : ∀ x, HostArm.firstClear net change.paused q line = some x → (tokenOf x).val = x := by
    intro x found
    obtain ⟨⟨y, s⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨id, is⟩ := words y (List.of_mem_zip (List.mem_of_find?_eq_some hit)).1
    rw [← is, token_val]
  have same' : change.released = PfcControl.released ⟨mask, HostArm.queuedAs net q line, busy.head?, ready, seq.val⟩ (frameAt a header) :=
    released
  unfold PfcControl.wake
  rw [← same', ← first]
  cases change.released <;> cases busy <;> cases ready <;> simp
  cases found : HostArm.firstClear net change.paused q line with
  | none => rfl
  | some x => simp [fits x found]

/-- **Each pause or resume frame at a switch port is a step of the PFC specification.** -/
theorem commanded (port : OnSpec.Port a.key.time_ns.val input) (phase : a.key.phase.val = 0)
    (good : ∀ q p, input.privateState.rest.queues = [q] → pfcOf q.pfc = some p → PauseSound p)
    {time : Option Nat} {packet : image.PacketDescriptor} {header : image.PfcHeader}
    (came : r.values.content a.payload.val a.target.val = some (time, packet)) (kind : packet.kind = .Pfc header)
    (call : Lands r.image (landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried) h
      (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Commanded r.values.content a input res := by
  obtain ⟨⟨q0, one⟩, _, _, _, words, single⟩ := port
  obtain ⟨p, q, busy, marks, l, call⟩ := call
  have does := call.does
  rw [call.result]
  obtain rfl := call.read
  have one : p.rest.queues = [q0] := one
  change (match (r.values.content a.payload.val a.target.val).map fun c => c.2.kind with
    | some (RustTime.image.PacketKind.Pfc _) => pauses r.values.content .switch _ a seq
    | some (RustTime.image.PacketKind.CreditReturn _) => repays r.values.content .switch _ a seq
    | _ => (queueing _ p.rest p.wake busy.isEmpty p.waiting (r.values.content a.payload.val a.target.val) a seq).map
          (·.bring a.payload.val (r.values.carried a.payload.val a.target.val))) = some l at does
  simp only [came, Option.map_some, kind, pauses, pauseOn, one] at does
  obtain ⟨control, which⟩ : ∃ control, pfcOf q0.pfc = some control := by
    cases h : pfcOf q0.pfc with
    | none => rw [h] at does; cases does
    | some control => exact ⟨control, rfl⟩
  simp only [which] at does
  split at does
  rotate_left
  · cases does
  rename_i egress
  obtain ⟨⟨change, sets⟩, made, rfl⟩ := Option.map_eq_some_iff.mp does
  have step : HostArm.Commands a header control.paused_by_controller change sets := by
    unfold SwitchReady.commanded at made
    split at made
    · rename_i some'
      have := some'.choose_spec
      rw [Option.some.inj made] at this
      exact this
    · cases made
  have spec := commanded_sound call.remote phase (good _ _ one which).sets step
  have key := command_token call.remote phase (good _ _ one which).sets step p.rest.net p.waiting busy p.wake seq words
  refine ⟨q0, control, time, packet, header, sets, seq.val, one, which, came, kind, egress, fun mask before outside => ?_,
    rfl, rfl, rfl, rfl⟩
  have key := key mask before outside
  refine ⟨(spec mask before).2.2, ?_, ?_⟩
  · change p.layout = none at single
    simp only [landed, Landing.firstWake, single, Option.isNone_none, Bool.true_or, ite_true]
    change (p.wake || Option.isSome _) = (p.wake || Option.isSome _)
    refine congrArg _ (Eq.trans ?_ (congrArg Option.isSome key))
    rw [Option.isSome_map]
  · exact (issued _).trans (congrArg (fun w => w.toList.map (child (frameAt a header) seq.val)) key)

end DispatchProof.OnSpec
