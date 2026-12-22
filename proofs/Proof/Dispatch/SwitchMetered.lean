import Proof.Dispatch.SwitchWeighed
import Proof.Dispatch.SwitchArrive

/-! # An arrival at a PFC port

`meteredArrival` is the protocol: the monitor of the incoming link counts the packet, the
policy of the queue decides, and the port sends a pause frame when the class of the packet
reaches its threshold. `metered_touched` proves that the shipped call does this at all five
disciplines, in a run without HPCC and without spraying. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (Calm kindOf linkOf flowOf)
open scoped HostArm
open ControlFrame (frameOf)

/-! ## The protocol -/

/-- The sequence number after the control frame. -/
def beyond {T : Type} (frame : Option T) (seq : U64) : Option U64 := match frame with
  | none => some seq
  | some _ => U64.checked_add seq 1#u64

/-- **What an arrival does at a PFC port.** An idle port wakes only if the class of the packet
    is not paused. A packet that is dropped changes no threshold. -/
def meteredArrival (kept : Kept) (wake idle : Bool) (waiting : List Seen) (content : Option Content) (a : Raw)
    (seq : U64) : Option (Landing Kept) :=
  match kept.queues, kept.bytes, content with
  | [q], some v, some (time, packet) =>
    match pfcOf q.pfc, v.val[0]?, U64.checked_add kept.arrived 1#u64, flowOf kept.net packet.flow with
    | some p, some bytes, some arrived, some f =>
      match laneIn f packet.kind with
      | none => none
      | some lane =>
      match gauge p a packet lane (enteredOver kept.net a.target q.egress_link f packet.kind)
          (decides kept q bytes waiting.length packet a) with
      | none => none
      | some (choice, signals, p') =>
        if stays choice = true then
          let frame := frameOf kept.net signals.1 a seq
          let wakes := q.egress_link.isSome && idle && !wake && openAt p.paused_by_controller lane.val
          match joined kept.net q waiting packet a.key.time_ns a.target, U64.checked_add bytes packet.size_bytes,
              beyond frame seq with
          | some (place, q'), some charged, some next =>
            some { rest := { kept with queues := [{ q' with pfc := withPfc q.pfc p' }], arrived := arrived
                                       bytes := some (v.set 0#usize charged), order := queued kept.order lane }
                   wake := wake || wakes, place := some place
                   seen := some (time, { packet with ecn_marked := false })
                   mark := marks choice
                   rows := (frame.map (·.1)).toList ++ if wakes then [Host.wake a next] else [] }
          | _, _, _ => none
        else (U64.checked_add kept.dropped 1#u64).map fun dropped =>
          { rest := { kept with queues := [{ q with pfc := withPfc q.pfc p' }], arrived := arrived, dropped := dropped }
            wake := wake, place := none, seen := none, mark := false, rows := [] }
    | _, _, _, _ => none
  | _, _, _ => none

/-! ## Facts about the port -/

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}

/-- **A PFC port without HPCC.** The validator accepted its ECN policy, only a FIFO queue has a
    class order, and each monitor has its declared channel. -/
def Metered (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) : Prop :=
  (∀ q, kept.queues = [q] → QueueRole.Admitted q.drop_mark ∧ (∃ p, q.pfc = some (.Pfc p)) ∧
    (kept.order.isSome = true → q.scheduler = .Fifo)) ∧ Monitored image net kept

/-- The link out of a port with link control starts at the port's LP. -/
def Homed (net : RustTime.image.SimulationImage) (node : event.NodeId) (kept : Kept) : Prop :=
  ∀ q, kept.queues = [q] → q.pfc.isSome = true →
    ∃ egress l, q.egress_link = some egress ∧ linkOf net egress = some l ∧ l.source = node

/-- **In the image, the link out of each port with link control starts at the LP of the port.** -/
def Rooted (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) : Prop :=
  ∀ (id : event.NodeId) (slot : Nat) (s : RustTime.image.SwitchState), (⟨id.val, .switch, slot⟩ : NodeDescriptor) ∈ image.nodes →
    net.switch_states.val[slot]? = some s → ∀ q ∈ s.queues.val, q.pfc.isSome = true →
      ∃ egress l, q.egress_link = some egress ∧ linkOf net egress = some l ∧ l.source = id

/-- **It does so in each state of the run**, because no call changes a link. -/
theorem Rooted.homed (rooted : Rooted image net) {bits : SentBits} {x : Rust}
    (still : HostArm.Still net x) {id : event.NodeId} {slot : Nat} {R : Row Kept}
    (mem : (⟨id.val, .switch, slot⟩ : NodeDescriptor) ∈ image.nodes)
    (old : ((hostStorage bits).rows x .switch)[slot]? = some R) : Homed net id R.rest := by
  intro q one control
  have here : (HostArm.wires x.switch_states.val)[slot]? = (HostArm.wires net.switch_states.val)[slot]? := by
    rw [still.switches]
  have row : (HostArm.wires x.switch_states.val)[slot]? = some (HostArm.wiresOf R.rest.queues) := by
    rw [HostArm.wires_rows bits (HostArm.hosts bits), List.getElem?_map]
    exact congrArg (Option.map fun R : Row Kept => HostArm.wiresOf R.rest.queues) old
  rw [row, HostArm.wires, List.getElem?_map] at here
  obtain ⟨s, at', same⟩ := Option.map_eq_some_iff.mp here.symm
  rw [one] at same
  obtain ⟨q', own, eq⟩ := List.map_eq_singleton_iff.mp same
  obtain ⟨link, on⟩ := Prod.mk.inj eq
  obtain ⟨egress, l, out, look, source⟩ := rooted id slot s mem at' q' (by rw [own]; exact List.mem_singleton_self _)
    (on.trans control)
  exact ⟨egress, l, link.symm.trans out, look, source⟩

/-- Every flow has two valid classes. -/
def Classed (net : RustTime.image.SimulationImage) : Prop :=
  ∀ id f, flowOf net id = some f → f.priority.val < 8 ∧ f.feedback_priority.val < 8

theorem Metered.after {kept kept' : Kept} {q q' : RustTime.image.SwitchQueueState} {p p' : RustTime.image.PfcQueueState}
    (good : Metered image net kept) (one : kept.queues = [erase q]) (one' : kept'.queues = [erase q'])
    (which : q.pfc = some (.Pfc p)) (which' : q'.pfc = some (.Pfc p')) (policy : q'.drop_mark = q.drop_mark)
    (egress : q'.egress_link = q.egress_link)
    (order : kept'.order.isSome = true → kept.order.isSome = true ∧ (q.scheduler = .Fifo → q'.scheduler = .Fifo))
    (alike : ∀ m' ∈ p'.ingresses.val, ∃ m ∈ p.ingresses.val, Alike m m') : Metered image net kept' := by
  obtain ⟨port, watched⟩ := good
  obtain ⟨adm, _, fifo⟩ := port _ one
  constructor
  · intro r eq
    obtain rfl := List.singleton_inj.mp (one'.symm.trans eq)
    refine ⟨by simpa only [erase, policy] using adm, ⟨p', by simp only [erase, which', unrecorded]⟩, fun is => ?_⟩
    obtain ⟨was, keeps⟩ := order is
    exact keeps (fifo was)
  · intro r p0 e l eq has link look m' mem
    obtain rfl := List.singleton_inj.mp (one'.symm.trans eq)
    have has : pfcOf (unrecorded q'.pfc) = some p0 := has
    rw [which'] at has
    obtain rfl : p' = p0 := Option.some.inj has
    obtain ⟨m, mem, same, index⟩ := alike m' mem
    have := watched _ p e l one (by rw [show (erase q).pfc = unrecorded q.pfc from rfl, which]; rfl) (egress ▸ link) look m mem
    unfold Claimed at this ⊢
    rw [same, index]; exact this

/-- **A frame of a monitor of this port is allowed.** -/
theorem pauses_allowed {course : Course} {fits : SwitchArm.Facts → Prop} (controls : Controls image net course fits)
    {kept : Kept} (watched : Monitored image net kept) {q : RustTime.image.SwitchQueueState}
    {p : RustTime.image.PfcQueueState} (one : kept.queues = [q]) (which : pfcOf q.pfc = some p)
    {n : NodeDescriptor} {a : Raw} {seq : U64} {f : Recorded} {d : RustTime.image.PacketDescriptor}
    (mem : n ∈ image.nodes) (owner : n.id = a.target.val) (home : Homed net a.target kept)
    {plan : Option scalar.PfcFramePlan} (plans : ∀ q, plan = some q → ∃ m ∈ p.ingresses.val,
      q.channel_index = m.control_channel_index ∧ q.header.controlled_link = m.controlled_link)
    (sent : frameOf net plan a seq = some (f, d)) : Allowed image course fits n a seq f d := by
  refine frame_allowed controls mem owner (fun q' is => ?_) sent
  obtain ⟨m, mem', index, controlled⟩ := plans q' is
  obtain ⟨egress, l, link, look, source⟩ := home q one (by cases h : q.pfc <;> simp [h, pfcOf] at which ⊢)
  refine ⟨m, ?_, index, controlled⟩
  have := watched q p egress l one which link look m mem'
  rwa [source, ← owner] at this

/-! ## The class order -/

/-- **The class order still agrees with the queue** when a packet joins both at the end. -/
theorem lined_join {net : RustTime.image.SimulationImage} {order : Option Order} {cursor : Nat} {seen : List Seen}
    (lined : Lined net order cursor seen) {f : RustTime.image.FlowDescriptor} {packet d : RustTime.image.PacketDescriptor}
    {lane : Usize} {i : Nat} {time : Option Nat} {later : U64} (classes : Classed net)
    (flow : flowOf net packet.flow = some f) (is : laneIn f packet.kind = some lane) (takes : Takes order lane)
    (same1 : d.id = packet.id) (same2 : d.flow = packet.flow) (same3 : d.kind = packet.kind)
    (within : i ≤ seen.length) (last : order.isSome = true → i = seen.length) (le : cursor ≤ later.val) :
    Lined net (queued order lane) later.val (seen.insertIdx i (some (time, d))) := by
  have flow' : flowAt net d.flow = some f := by rw [same2]; exact flow
  have small := classes _ _ flow
  refine ⟨fun e mem => ?_, fun o mem => ?_⟩
  · have perm : (descriptors (seen.insertIdx i (some (time, d)))).Perm (d :: descriptors seen) :=
      (List.perm_insertIdx (some (time, d)) seen within).filterMap (fun x : Seen => x.map Prod.snd)
    rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | old
    · exact ⟨f, flow', small⟩
    · exact lined.flows e old
  cases order with
  | none => cases mem
  | some o0 =>
  obtain ⟨es, c, clock, table, names⟩ := lined.table o0 rfl
  obtain ⟨o1, push⟩ := takes o0 rfl
  have next : queued (some o0) lane = some o1 := by
    simp only [queued, Option.map_some, push, ControlFrame.result_ok]
  rw [next] at mem
  obtain rfl := Option.some.inj mem
  have value := lane_value is
  have low : lane.val < 8 := by
    obtain ⟨c, _, eq, _, which⟩ := PfcControl.Admission.packet_priority_refines f packet.kind
    rw [value, ← eq]
    rcases which with rfl | rfl
    · exact small.1
    · exact small.2
  obtain ⟨table', _⟩ := joins (w := ⟨d.id.val, lane.val⟩) table rfl low push
  rw [last rfl]
  have tail : descriptors (seen.insertIdx seen.length (some (time, d))) = descriptors seen ++ [d] := by
    rw [List.insertIdx_length_self]; simp [descriptors]
  refine ⟨_, later, rfl, ⟨table'.valid.advance later (clock ▸ le), table'.read⟩, ?_⟩
  rw [tail, List.map_append, List.map_append, names]
  simp only [List.map_cons, List.map_nil, flow', Option.map_some, value, same3]

/-! ## The steps after the decision -/

/-- The record of a threshold crossing is an observation. -/
theorem recorded_row {x y : Rust} {full : Bool} {row : Option mechanism_trace.PfcThresholdTransitionRecord}
    (run : scalar.pfc.egress.record scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink x row =
      ok (full, y)) : Logged x y := by
  unfold scalar.pfc.egress.record at run
  obtain ⟨mode, _, run⟩ := bound run
  cases mode with
  | Summary => cases same run; exact .refl _
  | Full =>
    cases row with
    | none => cases same run; exact .refl _
    | some r =>
      obtain ⟨z, push, run⟩ := bound run
      cases same run
      simp only [scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.push] at push
      obtain ⟨rows, _, push⟩ := bound push
      cases same push
      exact .of ⟨_, _, _, _, rfl⟩

/-- The row after an arrival at a PFC port. -/
theorem row_metered {sentBits : SentBits} {bytes bytes' : Slice (alloc.vec.Vec U64)}
    {orders orders' : Option scalar.PfcClassOrders} {net : RustTime.image.SimulationImage} {slot : Nat}
    {s t : RustTime.image.SwitchState} {q q' : RustTime.image.SwitchQueueState}
    (lone : s.queues.val = [q]) (lone' : t.queues.val = [q']) (busy : q'.in_service = q.in_service)
    (none1 : recordsOf q.pfc = []) (none2 : recordsOf q'.pfc = []) (physical : t.physical_switch = s.physical_switch)
    (departed : t.departed_packets = s.departed_packets) :
    row sentBits bytes' orders' net slot t = { row sentBits bytes orders net slot s with
      queue := q'.queue.contents.map (·.val), wake := q'.tx_ready_pending, cursor := t.next_origin_seq.val
      rest := { (row sentBits bytes orders net slot s).rest with
        queues := [erase q'], arrived := t.arrived_packets, dropped := t.dropped_packets, bytes := bytes'.val[slot]?
        order := orderAt orders' slot } } := by
  simp [row, lone, lone', busy, physical, departed, none1, none2, shown_nil]

theorem marking_free {table : StoreSpec.Map (StoreSpec.Entry RustTime.image.PacketDescriptor)} {p q : Nat} {mark : Bool}
    (free : marking table p mark q = none) : table q = none := by
  unfold marking at free
  split at free
  · exact Option.map_eq_none_iff.mp free
  · exact free

/-- A marked packet was marked by the policy. -/
theorem marked_by {node : event.NodeId} {d : Option QueueSpec.Action} {c : Option scalar.QueueAdmissionAction}
    (is : marks c = true) (agrees : ∀ answer, c = some answer → QueueRole.verdict node d = .Ok answer) :
    d = some .mark := by
  cases c with
  | none => cases is
  | some answer =>
    cases answer with
    | Enqueue | Drop => cases is
    | Mark =>
      have := agrees _ rfl
      cases d with
      | none => cases this
      | some act => cases act <;> first | rfl | cases this

end DispatchProof.SwitchArrive
