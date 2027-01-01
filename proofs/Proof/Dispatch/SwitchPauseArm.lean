import Proof.Dispatch.SwitchBare
import Proof.Dispatch.Channel
import Proof.Dispatch.SwitchPause
import Proof.Dispatch.SwitchRound

/-! # PFC ports in the arm `switch_tx_ready`

Three facts about a start at a PFC port. The class order still agrees with the
queue after the oldest packet of its class left. The monitors keep their links
and channels. The resume frame has the next id of the LP and goes over the
channel that the image declares for its monitor. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf flowOf Paths)
open scoped HostArm
open PfcControl PfcControl.Switch PfcControl.Switch.Storage
open ControlFrame (result nodes pfcPacket pfcFrame sentOver frameOf arrivalOf)

/-! ## Lists -/

theorem Forall2.find {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (agree : ∀ a b, R a b → p a = q b) : ∀ {l : List α} {m : List β}, List.Forall₂ R l m →
    (l.takeWhile fun a => !p a).length = (m.takeWhile fun b => !q b).length ∧
      ∀ b, m.find? q = some b → ∃ a, l.find? p = some a ∧ R a b
  | _, _, .nil => ⟨rfl, fun _ no => by cases no⟩
  | _, _, .cons (a := a) (b := b) here rest => by
    obtain ⟨len, find⟩ := Forall2.find agree rest
    have eq := agree a b here
    cases h : q b with
    | true =>
      rw [h] at eq
      refine ⟨by simp [List.takeWhile, h, eq], fun c found => ?_⟩
      rw [List.find?_cons_of_pos h] at found
      obtain rfl := Option.some.inj found
      exact ⟨a, List.find?_cons_of_pos eq, here⟩
    | false =>
      rw [h] at eq
      refine ⟨by simp [List.takeWhile, h, eq, len], fun c found => ?_⟩
      rw [List.find?_cons_of_neg (by simp [h])] at found
      obtain ⟨a', found, r⟩ := find c found
      exact ⟨a', by rw [List.find?_cons_of_neg (by simp [eq])]; exact found, r⟩

/-- If the table names each packet of a queue, position by position. -/
theorem descriptors_named : ∀ {seen : List Seen} {queue : List Nat},
    seen.map (fun x => x.map fun y => y.2.id.val) = queue.map some →
    (descriptors seen).map (·.id.val) = queue ∧
      (∀ i : Nat, (descriptors seen)[i]? = seen[i]?.join.map Prod.snd) ∧
      ∀ i : Nat, descriptors (seen.eraseIdx i) = (descriptors seen).eraseIdx i
  | [], [], _ => ⟨rfl, fun i => by simp [descriptors], fun i => by simp [descriptors]⟩
  | [], _ :: _, no => by simp at no
  | _ :: _, [], no => by simp at no
  | none :: _, _ :: _, no => by simp at no
  | some d :: seen, a :: queue, named => by
    simp only [List.map_cons, List.cons.injEq, Option.map_some, Option.some.injEq] at named
    obtain ⟨names, reads, rest⟩ := descriptors_named named.2
    have cons : descriptors (some d :: seen) = d.2 :: descriptors seen := rfl
    refine ⟨by rw [cons, List.map_cons, names, named.1], fun i => ?_, fun i => ?_⟩
    · cases i with
      | zero => simp [cons]
      | succ i => simpa [cons] using reads i
    · cases i with
      | zero => simp [cons]
      | succ i => simp only [List.eraseIdx_cons_succ, cons, ← rest i]; rfl

/-! ## The class order -/

/-- A pause mask with the same open classes. -/
theorem masked (sets : Paused) : ∃ m : LeanGuard.Days.Semantics.Pfc.PauseMask,
    ∀ i, LeanGuard.Days.Semantics.Pfc.eligible m i = openAt sets i := by
  let rows := (List.range 8).map fun i => (i, if openAt sets i then ([] : List Nat) else [0])
  have keys : rows.Pairwise fun a b => (a.1 == b.1) = false := by
    refine List.pairwise_map.mpr (List.nodup_range.imp fun ne => ?_)
    simpa using ne
  refine ⟨Std.HashMap.ofList rows, fun i => ?_⟩
  by_cases small : i < 8
  · have look : (Std.HashMap.ofList rows).getD i [] = if openAt sets i then ([] : List Nat) else [0] :=
      Std.HashMap.getD_ofList_of_mem (k := i) (k' := i) (by simp) keys
        (List.mem_map.mpr ⟨i, List.mem_range.mpr small, rfl⟩)
    simp only [LeanGuard.Days.Semantics.Pfc.eligible, look]
    cases openAt sets i <;> rfl
  · have look : (Std.HashMap.ofList rows).getD i [] = [] := by
      refine Std.HashMap.getD_ofList_of_contains_eq_false ?_
      simp only [rows, List.map_map, Function.comp_def, List.map_id', List.contains_eq_mem, decide_eq_false_iff_not,
        List.mem_range]
      exact small
    have none' : sets.val[i]? = none := List.getElem?_eq_none (by
      have := sets.property
      have eight : (8#usize).val = 8 := rfl
      rw [this, eight]; omega)
    simp [LeanGuard.Days.Semantics.Pfc.eligible, look, openAt, none']

/-- The class that `laneOf` gives. -/
theorem lane_class {net : image.SimulationImage} {via : Option spray.DecodedPath} {egress : event.LinkId}
    {packet : image.PacketDescriptor} {lane : Usize} {incoming : Option event.LinkId}
    (run : laneOf net via egress packet = some (lane, incoming)) :
    ∃ f, flowAt net packet.flow = some f ∧ lane.val = Admission.packetClass f packet.kind := by
  obtain ⟨f, look, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨c, prio, value, _⟩ := Admission.packet_priority_refines f packet.kind
  refine ⟨f, look, ?_⟩
  simp only [prio, bind_ok, lift, ControlFrame.result_ok, Option.map_some, Option.some.injEq, Prod.mk.injEq] at run
  rw [← run.1, ← value]
  exact U8.cast_Usize_val_eq c

/-- **The class order still agrees with the queue** when the first packet of an
    open class leaves both. -/
theorem lined_start {net : image.SimulationImage} {order : Option Order} {cursor : Nat} {seen : List Seen}
    {queue : List Nat} {sets : Paused} {i : Nat} {later : U64} {lane : Usize}
    (lined : Lined net order cursor seen) (unique : queue.Nodup)
    (named : seen.map (fun x => x.map fun y => y.2.id.val) = queue.map some)
    (picks : (firstOpen net sets seen).map queue.idxOf = some i) (short : i ≤ Usize.max)
    (spent : cursor + 2 ≤ later.val)
    (which : ∀ d, seen[i]?.join.map Prod.snd = some d → ∃ f, flowAt net d.flow = some f ∧
      lane.val = Admission.packetClass f d.kind) :
    Lined net (dequeued order lane) later.val (seen.eraseIdx i) := by
  obtain ⟨names, reads, rest⟩ := descriptors_named named
  refine ⟨fun d mem => lined.flows d (List.mem_of_mem_eraseIdx (rest i ▸ mem)), fun o mem => ?_⟩
  cases order with
  | none => cases mem
  | some o0 =>
  obtain ⟨es, c, clock, table, same⟩ := lined.table o0 rfl
  obtain ⟨id, first, eq⟩ := Option.map_eq_some_iff.mp picks
  obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp first
  have at' := find_at found
  -- The position among the packets is the position in the queue.
  have place : ((descriptors seen).takeWhile fun d => !(flowAt net d.flow).all fun f =>
      openAt sets (Admission.packetClass f d.kind)).length = i := by
    have waits : queue[((descriptors seen).takeWhile fun d => !(flowAt net d.flow).all fun f =>
      openAt sets (Admission.packetClass f d.kind)).length]? = some d.id.val := by
      rw [← names, List.getElem?_map, at']; rfl
    obtain ⟨fits, here⟩ := List.getElem?_eq_some_iff.mp waits
    rw [← eq, ← here, unique.idxOf_getElem]
  rw [place] at at'
  obtain ⟨m, gates⟩ := masked sets
  have paired : List.Forall₂ (fun (e : Entry) (d : image.PacketDescriptor) => (e.2.payload, some e.2.priority) =
      (d.id.val, (flowAt net d.flow).map fun f => Admission.packetClass f d.kind)) es (descriptors seen) := by
    have := congrArg (fun l => l) same
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at this
    exact this
  have agree : ∀ (e : Entry) (d : image.PacketDescriptor), (e.2.payload, some e.2.priority) =
      (d.id.val, (flowAt net d.flow).map fun f => Admission.packetClass f d.kind) →
      LeanGuard.Days.Semantics.Pfc.eligible m e.2.priority =
        (flowAt net d.flow).all fun f => openAt sets (Admission.packetClass f d.kind) := by
    intro e d eq
    obtain ⟨_, prio⟩ := Prod.mk.inj eq
    obtain ⟨f, look, prio⟩ := Option.map_eq_some_iff.mp prio.symm
    rw [gates, look, ← prio]; rfl
  obtain ⟨len, find⟩ := Forall2.find agree paired
  obtain ⟨w, hit, both⟩ := find d found
  let pos : Usize := UScalar.ofNatCore i (by scalar_tac)
  have posVal : pos.val = i := UScalar.ofNatCore_val_eq _
  have first' : First m (es.map Prod.snd) 0 (some (pos, d.id)) := by
    unfold First
    rw [List.find?_map]
    have hit' : es.find? ((fun w => LeanGuard.Days.Semantics.Pfc.eligible m w.priority) ∘ Prod.snd) = some w := hit
    rw [hit']
    have count : ((es.map Prod.snd).takeWhile fun x => !LeanGuard.Days.Semantics.Pfc.eligible m x.priority).length = i := by
      rw [List.takeWhile_map, List.length_map, ← place, ← len]; rfl
    simp only [Option.map_some, posVal, count, Nat.zero_add, (Prod.mk.inj both).1]
  have classed : ∀ w key, es[pos.val]? = some (key, w) → lane.val = w.priority := by
    intro w key here
    rw [posVal] at here
    have line := congrArg (·[i]?) same
    simp only [List.getElem?_map, here, at', Option.map_some, Option.some.injEq, Prod.mk.injEq] at line
    obtain ⟨f, look, value⟩ := which d ((reads i).symm.trans at')
    rw [look, Option.map_some, Option.some.injEq] at line
    rw [value, line.2]
  obtain ⟨key, o', pop, _, table', _⟩ := table.pop (after := later) rings first' (by rw [clock]; exact spent) lane classed
  have next : dequeued (some o0) lane = some o' := by
    simp only [dequeued, Option.map_some, pop, ControlFrame.result_ok]
  rw [next] at mem
  obtain rfl := Option.some.inj mem
  refine ⟨es.eraseIdx i, later, rfl, posVal ▸ table', ?_⟩
  rw [← List.eraseIdx_map, same, List.eraseIdx_map, rest]

/-! ## The monitors -/

theorem of_result {α : Type} {m : Result α} {a : α} (run : result m = some a) : m = ok a := by
  unfold result at run
  cases h : m with
  | ret r => rw [h] at run; simp only [Result.match.ok] at run; cases run; rfl
  | vis e k => rw [h] at run; simp [Result.match.vis] at run
  | div => rw [h] at run; simp [Result.match.div] at run

/-- A monitor keeps its link and its channel. -/
def Alike (m m' : image.PfcIngressState) : Prop :=
  m'.controlled_link = m.controlled_link ∧ m'.control_channel_index = m.control_channel_index

theorem drain_keeps {m : Option image.PfcIngressState} {t : scalar.pfc.threshold.Trigger} {u : Signals}
    {after : Option image.PfcIngressState} (run : scalar.pfc.threshold.drain m t = ok (.Ok u, after)) :
    (∀ m', after = some m' → ∃ m0, m = some m0 ∧ Alike m0 m') ∧
      ∀ plan, u.1 = some plan → ∃ m0, m = some m0 ∧ plan.channel_index = m0.control_channel_index ∧
        plan.header.controlled_link = m0.controlled_link := by
  unfold scalar.pfc.threshold.drain at run
  cases m with
  | none => cases same run; exact ⟨fun _ no => (by cases no), fun _ no => (by cases no)⟩
  | some m =>
  dsimp only at run
  obtain ⟨xoff, _, run⟩ := bound run
  split at run
  · cases same run
    exact ⟨fun _ is => (by cases is; exact ⟨m, rfl, rfl, rfl⟩), fun _ no => (by cases no)⟩
  obtain ⟨occupied, _, run⟩ := bound run
  simp only [lift, bind_ok] at run
  cases less : U64.checked_sub occupied t.bytes with
  | none =>
    rw [less] at run
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some depth =>
  rw [less] at run
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨u', m'⟩, change, run⟩ := bound run
  cases same run
  unfold scalar.pfc.threshold.change at change
  obtain ⟨_, _, change⟩ := bound change
  obtain ⟨xon, _, change⟩ := bound change
  obtain ⟨_, _, change⟩ := bound change
  obtain ⟨asserted, _, change⟩ := bound change
  obtain ⟨pause, _, change⟩ := bound change
  obtain ⟨⟨frame, emitted⟩, plan, change⟩ := bound change
  obtain ⟨_, _, change⟩ := bound change
  obtain ⟨_, _, change⟩ := bound change
  obtain ⟨_, _, change⟩ := bound change
  obtain ⟨_, _, change⟩ := bound change
  cases same change
  refine ⟨fun _ is => (by cases is; exact ⟨m, rfl, rfl, rfl⟩), fun p is => ⟨m, rfl, ?_⟩⟩
  have is : frame = some p := is
  subst is
  split at plan
  · cases same plan
  · obtain ⟨_, _, plan⟩ := bound plan
    obtain ⟨_, _, plan⟩ := bound plan
    cases same plan
    exact ⟨rfl, rfl⟩

/-- **The monitors keep their links and channels**, and a frame is that of one of them. -/
theorem settle_keeps {p p' : image.PfcQueueState} {parent : event.Event} {packet : image.PacketDescriptor}
    {lane : Usize} {incoming : Option event.LinkId} {u : Signals}
    (run : settle p parent packet lane incoming = some (u, p')) :
    (∀ m' ∈ p'.ingresses.val, ∃ m ∈ p.ingresses.val, Alike m m') ∧
      ∀ plan, u.1 = some plan → ∃ m ∈ p.ingresses.val, plan.channel_index = m.control_channel_index ∧
        plan.header.controlled_link = m.controlled_link := by
  unfold settle at run
  replace run := of_result (Option.join_eq_some_iff.mp run)
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry] at run
  obtain ⟨⟨watch, write⟩, look, run⟩ := bound run
  obtain ⟨t, _, run⟩ := bound run
  obtain ⟨⟨r, watch'⟩, drain, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok u' =>
  cases same run
  obtain ⟨keeps, plans⟩ := drain_keeps drain
  unfold scalar.pfc.egress.monitor at look
  obtain ⟨position, _, look⟩ := bound look
  cases position with
  | none =>
    cases same look
    refine ⟨fun m' mem => ⟨m', mem, rfl, rfl⟩, fun plan is => ?_⟩
    obtain ⟨_, no, _⟩ := plans plan is
    cases no
  | some j =>
    dsimp only at look
    obtain ⟨⟨m, back⟩, read, look⟩ := bound look
    cases same look
    obtain ⟨at', put⟩ := slice_taken read
    have mem : m ∈ p.ingresses.val := List.mem_of_getElem? at'
    refine ⟨fun m' mem' => ?_, fun plan is => ?_⟩
    · have mem' : m' ∈ (back _).val := mem'
      rw [put] at mem'
      rcases List.mem_or_eq_of_mem_set mem' with old | rfl
      · exact ⟨m', old, rfl, rfl⟩
      · cases watch' with
        | none => exact ⟨m, mem, rfl, rfl⟩
        | some m1 =>
          obtain ⟨_, is, alike⟩ := keeps m1 rfl
          cases is
          exact ⟨m, mem, alike⟩
    · obtain ⟨_, is, eq⟩ := plans plan is
      cases is
      exact ⟨m, mem, eq⟩

/-! ## The frame -/

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}

/-- **The channel `index` leads to the LP that sends on link `controlled`**: the image
    declares it for the control frames of LP `source`. -/
def Reaches (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (source : Nat)
    (index : U32) (controlled : event.LinkId) : Prop :=
  ∃ c l, net.channels.val[index.val]? = some c ∧ linkOf net controlled = some l ∧
    l.source = c.target ∧ c.source.val = source ∧ c.target.val ≠ source ∧
    (∃ peer ∈ image.nodes, c.target.val = peer.id) ∧ c.event_kind = .RemoteArrival ∧
    { TimeProof.serviceChannel c with lane := .pfc controlled.val } ∈ image.channels

/-- **The channel of a monitor**, at the port whose link starts at `source`: the
    declared lane to the LP that sends on the monitored link. -/
def Claimed (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (source : Nat)
    (m : RustTime.image.PfcIngressState) : Prop :=
  Reaches image net source m.control_channel_index m.controlled_link

/-- Every monitor of a PFC port has its channel. -/
def Monitored (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) :
    Prop :=
  ∀ q p egress l, kept.queues = [q] → pfcOf q.pfc = some p → q.egress_link = some egress →
    linkOf net egress = some l → ∀ m ∈ p.ingresses.val, Claimed image net l.source.val m

/-- **What the image says of all control frames.** A pause frame, a resume frame and a
    credit frame end at the LP that sends on the controlled link. -/
structure Controls (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage)
    (course : Course) (fits : SwitchArm.Facts → Prop) : Prop where
  count : net.nodes.val.length = image.nodes.length
  small : ∀ n ∈ image.nodes, n.id < image.nodes.length
  fits : ∀ flow h, fits ⟨64#u64, flow, .pfc h, none, false, false, false⟩
  course : ∀ {p h egress l}, (image.packetIdentity p).kind = .pfc h → egress.val = h.controlledLink →
    linkOf net egress = some l → l.source.val ∈ course p

theorem nodes_val {count : U64} (run : nodes net = some count) : count.val = net.nodes.val.length := by
  replace run := of_result run
  obtain ⟨r, convert, run⟩ := bound run
  unfold U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from at convert
  simp only [lift, bind_ok] at convert run
  cases same convert
  cases same run
  exact (slot_back _).trans (by simp)

/-- **A control frame over such a channel is allowed.** -/
theorem sent_allowed {course : Course} {fits : SwitchArm.Facts → Prop} (controls : Controls image net course fits)
    {n : NodeDescriptor} {a : Raw} {seq : U64} {index : U32} {controlled : event.LinkId} {f : Recorded}
    {d : RustTime.image.PacketDescriptor} {h : PfcHeader} (mem : n ∈ image.nodes) (owner : n.id = a.target.val)
    (reach : Reaches image net n.id index controlled) (bit : d.ecn_marked = false) (size : d.size_bytes = 64#u64)
    (kind : HostArm.kindOf d.kind = .pfc h) (link : h.controlledLink = controlled.val) (named : f.event.payload = d.id)
    (made : sentOver net index a seq = some f) : Allowed image course fits n a seq f d := by
  obtain ⟨c, l, at', monitored, ends, source, away, peer, kind', declared⟩ := reach
  unfold sentOver at made
  rw [at'] at made
  obtain ⟨_, one, made⟩ := Option.bind_eq_some_iff.mp made
  cases one
  obtain ⟨count, counted, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨id, issue, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨due, add, made⟩ := Option.bind_eq_some_iff.mp made
  obtain rfl := Option.some.inj made
  have named : id = d.id := named
  have issue := of_result (Option.join_eq_some_iff.mp issue)
  have value := DispatchProof.made issue
  rw [nodes_val counted, controls.count, ← owner] at value
  have small := controls.small n mem
  have edge : SwitchArm.edgeOf d = none := by
    revert kind
    unfold SwitchArm.edgeOf
    cases d.kind <;> simp [HostArm.kindOf]
  have swift : SwitchArm.dated d.kind = false := by
    revert kind
    cases d.kind <;> simp [HostArm.kindOf, SwitchArm.dated]
  have ack : HostArm.nsccAck true d.kind = false := by
    revert kind
    cases d.kind <;> simp [HostArm.kindOf, HostArm.nsccAck]
  have falcon : SwitchArm.falconPacket d.kind = false := by
    revert kind
    cases d.kind <;> simp [HostArm.kindOf, SwitchArm.falconPacket]
  refine { kind := rfl, packet := named, plain := rfl, bit := bit, id := ?_
           fits := by unfold SwitchArm.factsOf; rw [size, kind, edge, swift, ack, falcon]; exact controls.fits _ _
           lane := (by rw [kind]; simp [PacketKind.deliveryLane])
           away := away, peer := peer, onward := fun known => ?_ }
  · rw [← named, value]; exact ⟨idOf_mod small, idOf_div small⟩
  · rw [kind] at known
    refine ⟨?_, _, declared, ⟨source, rfl, ?_, ?_⟩, ?_⟩
    · change c.target.val ∈ _
      rw [← ends]
      exact controls.course (h := h) (by rw [known]) link.symm monitored
    · simp only [TimeProof.serviceChannel, kind']; rfl
    · change some (DeliveryLane.pfc controlled.val) = (image.packetIdentity id.val).kind.deliveryLane
      rw [named, known, ← link]; rfl
    · change due.val = a.key.time_ns.val + c.min_delay_ns.val
      have := U64.checked_add_bv_spec a.key.time_ns c.min_delay_ns
      rw [add] at this
      exact this.2.1

/-- **A frame of one of the monitors is allowed.** -/
theorem frame_allowed {course : Course} {fits : SwitchArm.Facts → Prop} (controls : Controls image net course fits)
    {n : NodeDescriptor} {a : Raw} {seq : U64} {plan : Option scalar.PfcFramePlan} {f : Recorded}
    {d : RustTime.image.PacketDescriptor} (mem : n ∈ image.nodes) (owner : n.id = a.target.val)
    (claimed : ∀ p, plan = some p → ∃ m, Claimed image net n.id m ∧ p.channel_index = m.control_channel_index ∧
      p.header.controlled_link = m.controlled_link)
    (sent : frameOf net plan a seq = some (f, d)) : Allowed image course fits n a seq f d := by
  obtain ⟨p, rfl, sent⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨f', made, eq⟩ := Option.map_eq_some_iff.mp sent
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨m, reach, index, link⟩ := claimed p rfl
  rw [pfcFrame, index] at made
  exact sent_allowed controls (h := ⟨p.header.controlled_link.val, p.header.priority.val, p.header.pause⟩) mem owner
    reach rfl rfl rfl (by rw [link]) rfl made

/-- The queue of a PFC port after a start. -/
theorem draining_eq (via : Paths) (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    (drained via kept seen i parent = none ∧ draining via kept seen i parent = { leaving kept seen i with order := none }) ∨
      ∃ q p d s egress lane incoming u p', kept.queues = [q] ∧ pfcOf q.pfc = some p ∧
        seen[i]? = some (some (s, d)) ∧ q.egress_link = some egress ∧
        laneOf kept.net (via d.id) egress d = some (lane, incoming) ∧
        settle p parent d lane incoming = some (u, p') ∧
        drained via kept seen i parent = some (lane, u, p') ∧
        draining via kept seen i parent = { leaving kept seen i with
          queues := [{ q with pfc := withPfc q.pfc p' }], order := dequeued kept.order lane } := by
  cases run : drained via kept seen i parent with
  | none =>
    refine .inl ⟨rfl, ?_⟩
    simp only [draining, run]
    split <;> simp_all
  | some out =>
    obtain ⟨lane, u, p'⟩ := out
    have run' := run
    unfold drained at run
    split at run
    swap
    · cases run
    rename_i q one
    obtain ⟨p, which, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨s, d⟩, here, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨egress, link, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨lane', incoming⟩, class', run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨u', p''⟩, settled, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    exact .inr ⟨q, p, d, s, egress, lane, incoming, u, p', one, which, Option.join_eq_some_iff.mp here, link, class',
      settled, rfl, by simp only [draining, one, run']⟩

/-- The monitors keep their channels. -/
theorem Monitored.draining {via : Paths} {kept : Kept} (watched : Monitored image net kept) (seen : List Seen) (i : Nat)
    (parent : event.Event) : Monitored image net (draining via kept seen i parent) := by
  rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
    ⟨q, p, d, s, egress, lane, incoming, u, p', one, which, _, link, _, settled, _, eq⟩ <;> rw [eq]
  · exact watched
  · intro q0 p0 egress0 l one' which' link' look m mem
    obtain rfl := List.singleton_inj.mp one'
    obtain rfl := Option.some.inj ((pfcOf_with _ _).symm.trans which')
    obtain ⟨m0, mem0, same, index⟩ := (settle_keeps settled).1 m mem
    have := watched q p egress0 l one which link' look m0 mem0
    unfold Claimed at this ⊢
    rw [same, index]; exact this

/-- **Each frame of a start is allowed.** -/
theorem resumes_allowed {via : Paths} {kept : Kept} {course : Course} {fits : SwitchArm.Facts → Prop}
    (controls : Controls image net course fits) (watched : Monitored image net kept) (onNet : kept.net = net)
    {n : NodeDescriptor} {seen : List Seen} {i : Nat} {a : Raw} {seq : U64} {f : Recorded}
    {d packet : RustTime.image.PacketDescriptor} {way : Option spray.DecodedPath}
    {link : RustTime.image.LinkDescriptor} {target : event.NodeId}
    (mem : n ∈ image.nodes) (owner : n.id = a.target.val)
    (path : wayOut way kept packet = some (link, target)) (source : link.source = a.target)
    (sent : resumes via kept seen i a seq = some (f, d)) : Allowed image course fits n a seq f d := by
  obtain ⟨⟨lane, u, p'⟩, out, sent⟩ := Option.bind_eq_some_iff.mp sent
  rcases draining_eq via kept seen i a with ⟨no, _⟩ |
    ⟨q, p, d', s, egress, lane', incoming, u', p'', one, which, _, link', _, settled, out', _⟩
  · rw [no] at out; cases out
  cases out.symm.trans out'
  rw [onNet] at sent
  refine frame_allowed controls mem owner (fun plan is => ?_) sent
  obtain ⟨m, mem', index, controlled⟩ := (settle_keeps settled).2 plan is
  obtain ⟨egress', look, _⟩ := way_link path
  have same : egress' = egress := by
    simp only [wayOut, one, link', Option.bind_some] at path
    exact (link_named look).symm.trans (link_named (HostArm.via_link path))
  subst same
  refine ⟨m, ?_, index, controlled⟩
  have := watched q p egress' link one which link' (onNet ▸ look) m mem'
  rwa [source, ← owner] at this

/-! ## Policies by kind of port -/

/-- `yes` at the ports that `test` selects, and `no` at the others. -/
def Policy.by (test : Kept → Bool) (yes no : Policy) : Policy where
  pick kept := if test kept then yes.pick kept else no.pick kept
  start kept := if test kept then yes.start kept else no.start kept
  sends kept := if test kept then yes.sends kept else no.sends kept
  owes kept := if test kept then yes.owes kept else no.owes kept

theorem Policy.by_yes {test : Kept → Bool} {yes no : Policy} {kept : Kept} (is : test kept = true) :
    (Policy.by test yes no).pick kept = yes.pick kept ∧ (Policy.by test yes no).start kept = yes.start kept ∧
      (Policy.by test yes no).sends kept = yes.sends kept := by simp [Policy.by, is]

theorem Policy.owes_yes {test : Kept → Bool} {yes no : Policy} {kept : Kept} (is : test kept = true) :
    (Policy.by test yes no).owes kept = yes.owes kept := by simp [Policy.by, is]

theorem Policy.owes_no {test : Kept → Bool} {yes no : Policy} {kept : Kept} (is : test kept = false) :
    (Policy.by test yes no).owes kept = no.owes kept := by simp [Policy.by, is]

theorem Policy.by_no {test : Kept → Bool} {yes no : Policy} {kept : Kept} (is : test kept = false) :
    (Policy.by test yes no).pick kept = no.pick kept ∧ (Policy.by test yes no).start kept = no.start kept ∧
      (Policy.by test yes no).sends kept = no.sends kept := by simp [Policy.by, is]

theorem Starts.by {test : Kept → Bool} {yes no : Policy} {good goodY goodN : Kept → Prop}
    (left : Starts yes goodY) (right : Starts no goodN)
    (toY : ∀ {k}, good k → test k = true → goodY k) (toN : ∀ {k}, good k → test k = false → goodN k)
    (ofY : ∀ {k}, goodY k → good k) (ofN : ∀ {k}, goodN k → good k) : Starts (.by test yes no) good where
  keeps {kept _ _ _} fine := by
    cases is : test kept with
    | true => rw [(Policy.by_yes is).2.1]; exact ofY (left.keeps (toY fine is))
    | false => rw [(Policy.by_no is).2.1]; exact ofN (right.keeps (toN fine is))
  clock {kept _ _ _} fine := by
    cases is : test kept with
    | true => rw [(Policy.by_yes is).2.1]; exact left.clock (toY fine is)
    | false => rw [(Policy.by_no is).2.1]; exact right.clock (toN fine is)
  order {kept _ _ _ _} fine := by
    cases is : test kept with
    | true => rw [(Policy.by_yes is).2.1, (Policy.by_yes is).1]; exact left.order (toY fine is)
    | false => rw [(Policy.by_no is).2.1, (Policy.by_no is).1]; exact right.order (toN fine is)
  mixed {kept _ _ _} fine := by
    cases is : test kept with
    | true => rw [(Policy.by_yes is).2.1]; exact left.mixed (toY fine is)
    | false => rw [(Policy.by_no is).2.1]; exact right.mixed (toN fine is)
  wires {kept _ _ _} fine := by
    cases is : test kept with
    | true => rw [(Policy.by_yes is).2.1]; exact left.wires (toY fine is)
    | false => rw [(Policy.by_no is).2.1]; exact right.wires (toN fine is)
  classes {kept _ _ _ _ _ _} fine := by
    cases is : test kept with
    | true => rw [(Policy.by_yes is).2.1, (Policy.by_yes is).1]; exact left.classes (toY fine is)
    | false => rw [(Policy.by_no is).2.1, (Policy.by_no is).1]; exact right.classes (toN fine is)

theorem Frames.by {course : Course} {fits : SwitchArm.Facts → Prop} {test : Kept → Bool} {yes no : Policy}
    {good goodY goodN : Kept → Prop} (left : Frames image net course fits yes goodY)
    (right : Frames image net course fits no goodN)
    (toY : ∀ {k}, good k → test k = true → goodY k) (toN : ∀ {k}, good k → test k = false → goodN k) :
    Frames image net course fits (.by test yes no) good := by
  intro n kept seen i a first f d packet way link target mem owner fine onNet path source sent
  cases is : test kept with
  | true => rw [(Policy.by_yes is).2.2] at sent; exact left mem owner (toY fine is) onNet path source sent
  | false => rw [(Policy.by_no is).2.2] at sent; exact right mem owner (toN fine is) onNet path source sent

/-! ## Ports that serve the head of an open class -/

/-- A port with PFC. Only a run with HPCC has telemetry beside it. -/
def Watched (HPCC : Bool) (control : Option RustTime.image.SwitchLinkControl) : Prop :=
  (∃ p, pfcOf control = some p) ∧ Telemetric HPCC control

/-- Link control keeps the link and stays at the port. -/
theorem draining_wires (via : Paths) (kept : Kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    HostArm.wiresOf (draining via kept seen i parent).queues = HostArm.wiresOf kept.queues := by
  rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
    ⟨q, p, d, s, egress, lane, incoming, u, p', one, which, _, _, _, _, _, eq⟩ <;> rw [eq]
  · rfl
  · rw [one]
    have stays : (withPfc q.pfc p').isSome = q.pfc.isSome := by
      rcases h : q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rw [h] at which <;> first | rfl | cases which
    simp only [HostArm.wiresOf, List.map_cons, List.map_nil, stays,
      tuningOf_withPfc (q' := { q with pfc := withPfc q.pfc p' }) which p']

theorem draining_mixed (via : Paths) {kept : Kept} (mix : Mixed kept) (seen : List Seen) (i : Nat) (parent : event.Event) :
    Mixed (draining via kept seen i parent) := by
  rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
    ⟨q, p, d, s, egress, lane, incoming, u, p', one, which, _, _, _, _, _, eq⟩ <;> rw [eq] <;> intro q' one'
  · exact mix q' one'
  · obtain rfl := List.singleton_inj.mp one'
    exact compatible_withPfc (mix q one) which p'

/-- A port with PFC has no high FIFO. -/
theorem low_watched {HPCC head : Bool} {kept : Kept} (port : ∀ q, kept.queues = [q] → Watched HPCC q.pfc ∧ servesHead q = head)
    (mix : Mixed kept) : headers kept = 0 := by
  unfold headers
  split
  · rename_i q one
    obtain ⟨⟨⟨p, which⟩, _⟩, _⟩ := port q one
    rw [high_pause (mix q one) which]; rfl
  · rfl

theorem Watched.draining {HPCC : Bool} {control : Option RustTime.image.SwitchLinkControl}
    (watched : Watched HPCC control) (p : RustTime.image.PfcQueueState) : Watched HPCC (withPfc control p) := by
  obtain ⟨⟨p0, which⟩, known⟩ := watched
  exact ⟨⟨p, pfcOf_with _ _⟩, fun off => (withPfc_int which p).1.trans (known off)⟩

/-- A PFC port that serves its head. -/
def Opens (HPCC : Bool) (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) : Prop :=
  (∀ q, kept.queues = [q] → Watched HPCC q.pfc ∧ servesHead q = true) ∧ Monitored image net kept

variable {HPCC : Bool}

/-- The pause state of a port plays no part in its discipline. -/
theorem draining_order (via : Paths) {kept : Kept} {seen : List Seen} {i : Nat} {parent : event.Event} {q' : RustTime.image.SwitchQueueState}
    (one' : (draining via kept seen i parent).queues = [q']) :
    ∃ q, kept.queues = [q] ∧ (q'.scheduler = q.scheduler ∨ Unsorted q'.scheduler) := by
  rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
    ⟨q, p, d, s, egress, lane, incoming, u, p', one, _, _, _, _, _, _, eq⟩ <;> rw [eq] at one'
  · exact ⟨q', one', .inl rfl⟩
  · obtain rfl := List.singleton_inj.mp one'
    exact ⟨q, one, .inl rfl⟩

theorem openHeads_starts (via : Paths) : Starts (openHeads via) (Opens HPCC image net) where
  keeps {kept seen i parent} good := by
    obtain ⟨port, watched⟩ := good
    refine ⟨fun q one => ?_, watched.draining seen i parent⟩
    · rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
        ⟨q0, p, d, s, egress, lane, incoming, u, p', one', which, _, link, _, settled, _, eq⟩
      · rw [show (openHeads via).start kept seen i parent = _ from eq] at one
        exact port q one
      · rw [show (openHeads via).start kept seen i parent = _ from eq] at one
        obtain rfl := List.singleton_inj.mp one
        exact ⟨(port q0 one').1.draining p', (port q0 one').2⟩
  clock {kept seen i parent} _ := by
    rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
      ⟨q, p, d, s, egress, lane, incoming, u, p', one, _, _, _, _, _, _, eq⟩ <;>
      rw [show (openHeads via).start kept seen i parent = _ from eq]
    · rfl
    · simp only [wfqOf, one]
  mixed good mix := draining_mixed via mix _ _ _
  order {kept queue seen i parent} good mix _ := by
    exact ⟨.turn fun _ => draining_order via, behind_low (low_watched good.1 mix) _ _ _⟩
  wires _ := draining_wires ..
  classes {kept queue seen i parent cursor later} good lines unique named picks short spent := by
    intro q0 p0 one0 which0
    rcases draining_eq via kept seen i parent with ⟨_, eq⟩ |
      ⟨q, p, d, s, egress, lane, incoming, u, p', one, which, here, _, class', _, _, eq⟩
    · rw [show (openHeads via).start kept seen i parent = _ from eq] at one0 ⊢
      refine ⟨fun d mem => ?_, fun _ no => by cases no⟩
      obtain ⟨_, _, rest⟩ := descriptors_named named
      exact (lines.classes q0 p0 one0 which0).flows d (List.mem_of_mem_eraseIdx (rest i ▸ mem))
    · rw [show (openHeads via).start kept seen i parent = _ from eq]
      have picks : (firstOpen kept.net p.paused_by_controller seen).map queue.idxOf = some i := by
        simpa only [openHeads, one, which, Option.bind_some] using picks
      refine lined_start (lines.classes q p one which) unique named picks short spent fun d' is => ?_
      rw [here] at is
      obtain rfl := Option.some.inj is
      exact lane_class class'

theorem openHeads_frames {via : Paths} {course : Course} {fits : SwitchArm.Facts → Prop}
    (controls : Controls image net course fits) : Frames image net course fits (openHeads via) (Opens HPCC image net) :=
  fun mem owner good onNet path source sent =>
    resumes_allowed controls good.2 onNet mem owner path source sent

variable {sentBits : SentBits}

/-- The counter of a port without a high FIFO has what `leaving` says. -/
theorem serving_counted {SPRAY : Bool} {x y : Rust} {slot : Nat} {s : RustTime.image.SwitchState}
    {q : RustTime.image.SwitchQueueState} {egress : event.LinkId} {policy : Policy} {parent : event.Event}
    {choice : Option Nat} {served : Option scalar.switch.ServedPacket}
    (effect : let R := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s
      Serving SPRAY x y slot s q egress choice (fun i u q' =>
        policy.start R.rest (seenIn x R.queue) i parent =
          { leaving R.rest (seenIn x R.queue) i with
            queues := [erase q'], order := orderAt y.switch_pfc_orders slot } ∧
        (∀ first, policy.sends R.rest (seenIn x R.queue) i parent first = frameOf x.image u.1 parent first) ∧
        policy.owes R.rest (seenIn x R.queue) i parent) served)
    (low : high q.pfc = []) (lone : s.queues.val = [q]) :
    let R := row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s
    Serving SPRAY x y slot s q egress choice (fun i u q' =>
      policy.start R.rest (seenIn x R.queue) i parent =
        { leaving R.rest (seenIn x R.queue) i with
          bytes := y.switch_queue_bytes.val[slot]?
          queues := [erase q'], order := orderAt y.switch_pfc_orders slot } ∧
      (∀ first, policy.sends R.rest (seenIn x R.queue) i parent first = frameOf x.image u.1 parent first) ∧
      policy.owes R.rest (seenIn x R.queue) i parent) served := by
  cases served with
  | none => exact effect
  | some v =>
    obtain ⟨i, q', payload, e, picks, ⟨start, rest⟩, packet, F⟩ := effect
    refine ⟨i, q', payload, e, picks, ⟨start.trans ?_, rest⟩, packet, F⟩
    rw [← leaving_bytes F low (kept := (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).rest)
      (seen := seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue) rfl (seen_first F lone)]
    rfl

/-- **The effect at a PFC port that serves its head.** -/
theorem open_took {SPRAY TRIM : Bool} {via : Paths} {x y : Rust} {node : RustTime.image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (real : Real (hostStorage sentBits) x) (ordinary : Routing.adaptive x.image = false)
    (switch : node.kind = .Switch)
    (fitted : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Fitted TRIM r.rest)
    (opens : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r → Opens HPCC image net r.rest)
    (single : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      r.queue.Nodup ∧ Named x r.queue)
    (lined : ∀ r, ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some r →
      Lines r.rest r.cursor (seenIn x r.queue) ∧ Chosen SPRAY via x r.queue)
    (ahead : Ahead sentBits SPRAY x node) (run : step HPCC SPRAY TRIM x node parent before = ok (.Ok (), y, out)) :
    ∃ R N, Took sentBits HPCC SPRAY TRIM (openHeads via) x y node parent before out node.state_slot.val R N := by
  refine serve_took real ordinary switch fitted single (fun r here q queues => by
    obtain ⟨⟨⟨p, is⟩, _⟩, _⟩ := (opens r here).1 _ queues
    rw [← creditOf_unrecorded]
    exact watched_free is) ?_ ahead run
  intro port s q served y at' lone home zero egress held run
  have old : ((hostStorage sentBits).rows x .switch)[node.state_slot.val]? = some (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s) := by
    rw [← home]; exact row_at at'
  have queues : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).rest.queues =
      [erase q] := by simp [row, lone]
  obtain ⟨⟨⟨p, is⟩, told⟩, head⟩ := (opens _ old).1 _ queues
  have which : pfcOf q.pfc = some p := (pfcOf_unrecorded q.pfc).symm.trans is
  have known : Telemetric HPCC q.pfc := telemetric_unrecorded.mp told
  have low : high q.pfc = [] := high_pause (compatible_unrecorded _ |>.mp ((fitted _ old).mix _ queues)) which
  have queueR : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue =
      q.queue.contents.map (·.val) := by simp [row, lone, Row.queue, portRow, waits_low low]
  obtain ⟨unique, named⟩ := held
  obtain ⟨lines, chose⟩ := lined _ old
  have seenEq : seenIn x (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image port.state_slot.val s).queue =
      seenOf x q.queue.contents := by rw [queueR]; simp only [seenIn, seenOf, List.map_map]; rfl
  have lined' := lines.classes _ p queues is
  erw [seenEq] at lined'
  have serves : scalar.scheduler_serves_head q.scheduler = ok true := by
    change servesHead (erase q) = true at head
    have : (erase q).scheduler = q.scheduler := rfl
    simp only [servesHead, this] at head
    cases h : q.scheduler <;> simp_all [scalar.scheduler_serves_head]
  have watches : RustTime.image.SwitchLinkControl.pfc_in HPCC q.pfc = ok (some p) := by rw [pfc_read known, which]
  rcases serve_split at' (q := q) (by rw [lone, zero]; rfl) (fun _ => low) run with ⟨_, run⟩ | ⟨_, _, _, more, _⟩
  swap
  · rw [low] at more; cases more
  simp only [serves, bind_ok, ite_true, watches, core.option.Option.is_some, Option.isSome_some] at run
  obtain ⟨free, effect⟩ := served_first real.store at' lone zero egress low which known (List.Nodup.of_map _ (queueR ▸ unique))
    (by rw [← seenEq, ← queueR]; exact named) lined' (queueR ▸ chose) run
  exact ⟨free, serving_counted (sentBits := sentBits) (policy := openHeads via) effect low lone⟩

end DispatchProof.SwitchReady
