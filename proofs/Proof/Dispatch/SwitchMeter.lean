import Proof.Dispatch.SwitchAdmit
import Proof.Dispatch.SwitchPauseRound
import Proof.Dispatch.SwitchLanes
import Proof.Dispatch.Ingress

/-! # The decision about an arrival at a PFC port

The monitor of the incoming link counts the packet before the policy of the queue decides.
A packet that does not fit into the buffer of its class is dropped without a decision. When
the class reaches its pause threshold, the port sends a pause frame to the LP on the other
end of the link. A packet that stays also joins the class order. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (forward positioned forward_of decodes)
open ControlFrame (result)

/-! ## The incoming link -/

/-- **The link over which a packet came to LP `node`**, which sends it on over `egress`. It is
    the link before `egress` on the flow's route, or on the path `via` that the packet was
    sprayed on. The other two cases walk the route. -/
def enteredOver (net : image.SimulationImage) (via : Option spray.DecodedPath) (node : event.NodeId)
    (egress : Option event.LinkId) (f : image.FlowDescriptor) (kind : image.PacketKind) : Option event.LinkId :=
  let route := match via with
    | some path => path.links.val.take path.len.val
    | none => if forward kind then f.route.val else f.reverse_route.val
  let terminal := if forward kind then f.target else f.source
  match egress with
  | none => ledOver net terminal node route
  | some link =>
    let i := route.idxOf link
    if i = 0 ∨ i = route.length then ledOver net terminal node route else route[i - 1]?

theorem entered {SPRAY : Bool} {x : Rust} {f : image.FlowDescriptor} {packet : image.PacketDescriptor} {node : event.NodeId}
    {egress incoming : Option event.LinkId}
    (run : scalar.TransitionState.packet_ingress SPRAY x f packet node egress = ok (.Ok incoming)) :
    ∃ via, decodes SPRAY x packet = ok via ∧ enteredOver x.image via node egress f packet.kind = incoming := by
  have whole : ∀ {path : alloc.vec.Vec event.LinkId} {route : Slice event.LinkId},
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice event.LinkId) path () = ok route →
      route.val = path.val := by
    intro path route read
    simp [alloc.vec.Vec.index] at read
    rw [← read]; rfl
  have unnamed : ∀ {route : Slice event.LinkId} {terminal : event.NodeId},
      (if Slice.len route = 0#usize then seek x route terminal node else seek x route terminal node) =
        ok (.Ok incoming) → ledOver x.image terminal node route.val = incoming := by
    intro route terminal run
    split at run <;> exact sought run
  have named : ∀ {route : Slice event.LinkId} {terminal : event.NodeId} {link : event.LinkId},
      (do
        let position ← scalar.link_position route link
        if position = 0#usize then seek x route terminal node
        else
          let i := Slice.len route
          if position = i then seek x route terminal node
          else
            let i1 := Slice.len route
            if position ≤ i1 then
              let i2 ← position - 1#usize
              let li ← Slice.index_usize route i2
              ok (core.result.Result.Ok (some li))
            else ok (core.result.Result.Ok none)) = ok (.Ok incoming) →
      (if route.val.idxOf link = 0 ∨ route.val.idxOf link = route.val.length then ledOver x.image terminal node route.val
        else route.val[route.val.idxOf link - 1]?) = incoming := by
    intro route terminal link run
    obtain ⟨j, found, run⟩ := bound run
    have place := positioned found
    have within : j.val ≤ route.val.length := place ▸ List.idxOf_le_length
    rw [← place]
    split at run
    · rename_i zero
      rw [ite_eq_left (.inl (by simp [zero]))]; exact sought run
    rename_i some'
    have some' : j.val ≠ 0 := fun h => some' (UScalar.eq_of_val_eq (by simpa using h))
    dsimp only at run
    split at run
    · rename_i last
      rw [ite_eq_left (.inr (by rw [last]; simp))]; exact sought run
    rename_i inside
    have inside : j.val ≠ route.val.length := fun h => inside (UScalar.eq_of_val_eq (by simpa using h))
    rw [ite_eq_right (by omega)]
    split at run
    · obtain ⟨k, sub, run⟩ := bound run
      obtain ⟨l, read, run⟩ := bound run
      cases same run
      have back : k.val = j.val - 1 := by
        obtain ⟨z, ran, val⟩ := Protocols.success (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
        cases same (sub.symm.trans ran); scalar_tac
      rw [← back]; exact DispatchProof.Route.slice_at read
    · rename_i over
      exact absurd (by simpa [UScalar.le_equiv] using within) over
  unfold scalar.TransitionState.packet_ingress at run
  cases SPRAY
  case' false =>
    simp only [Bool.false_eq_true, ite_false] at run
    refine ⟨none, by simp [decodes], ?_⟩
  case' true =>
    simp only [ite_true] at run
    obtain ⟨way, look, run⟩ := bound run
    refine ⟨way, by simpa only [decodes, ite_true] using look, ?_⟩
    rcases way with _ | path
    swap
    · obtain ⟨d, data, run⟩ := bound run
      unfold enteredOver
      rw [forward_of data]
      cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at run ⊢
      all_goals
        obtain ⟨n, cut', run⟩ := bound run
        cases same cut'
        obtain ⟨route, cut, run⟩ := bound run
        have cut := cut_links cut
        rw [← cut]
        cases egress with
        | none => exact unnamed run
        | some link => exact named run
  all_goals
  obtain ⟨d, data, run⟩ := bound run
  unfold enteredOver
  rw [forward_of data]
  cases d with
  | true =>
    simp only [ite_true] at run ⊢
    obtain ⟨route, read, run⟩ := bound run
    rw [← whole read]
    cases egress with
    | none => exact unnamed run
    | some link => exact named run
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run ⊢
    obtain ⟨route, read, run⟩ := bound run
    rw [← whole read]
    cases egress with
    | none => exact unnamed run
    | some link => exact named run

/-! ## The monitor -/

/-- The class of a packet of flow `f`. -/
def laneIn (f : image.FlowDescriptor) (kind : image.PacketKind) : Option Usize := result do
  let i ← image.FlowDescriptor.packet_priority f kind
  lift (core.convert.num.FromUsizeU8.from i)

theorem lane_value {f : image.FlowDescriptor} {kind : image.PacketKind} {lane : Usize} (run : laneIn f kind = some lane) :
    lane.val = PfcControl.Admission.packetClass f kind := by
  obtain ⟨c, prio, value, _⟩ := PfcControl.Admission.packet_priority_refines f kind
  simp only [laneIn, prio, bind_ok, lift, ControlFrame.result_ok, Option.some.injEq] at run
  rw [← run, ← value]
  exact U8.cast_Usize_val_eq c

/-- The answer of the queue's policy, as the monitor asks for it. -/
def answering (node : event.NodeId) : core.ops.function.FnOnce (Option QueueSpec.Action) Unit
    (core.result.Result scalar.QueueAdmissionAction scalar.ExecutionError) :=
  ⟨fun d _ => ok (QueueRole.verdict node d)⟩

/-- **The monitor of the incoming link when a packet arrives**: the shipped admission of its
    class, with the policy's answer `d`. It gives the choice, the frame and the monitors. -/
def gauge (p : image.PfcQueueState) (parent : event.Event) (packet : image.PacketDescriptor) (lane : Usize)
    (incoming : Option event.LinkId) (d : Option QueueSpec.Action) (tag : U64 := 0#u64) :
    Option (Option scalar.QueueAdmissionAction × Signals × image.PfcQueueState) :=
  (result do
    let (ports, back) ← lift (alloc.vec.Vec.deref_mut p.ingresses)
    let (watch, write) ← scalar.pfc.egress.monitor ports incoming
    let t ← scalar.pfc.egress.trigger parent tag packet lane
    let (r, watch') ← scalar.pfc.threshold.arrive (answering parent.target) watch t d
    match r with
    | .Ok (choice, signals) => ok (some (choice, signals, { p with ingresses := back (write watch') }))
    | .Err _ => ok none).join

/-- The class order after a packet of the class joined. -/
def queued (order : Option Order) (lane : Usize) : Option Order :=
  order.map fun o => match result (scalar.pfc.order.PfcClassOrder.push ringOps o lane) with
    | some o' => o'
    | none => o

/-- The class order takes the packet. -/
def Takes (order : Option Order) (lane : Usize) : Prop :=
  ∀ o, order = some o → ∃ o', scalar.pfc.order.PfcClassOrder.push ringOps o lane = ok o'

/-- The monitor only looks at the answer. -/
theorem answered {S T : Type} {f : core.ops.function.FnOnce S Unit
      (core.result.Result scalar.QueueAdmissionAction scalar.ExecutionError)}
    {g : core.ops.function.FnOnce T Unit (core.result.Result scalar.QueueAdmissionAction scalar.ExecutionError)}
    {s : S} {t : T} (agree : f.call_once s () = g.call_once t ()) (watch : Option image.PfcIngressState)
    (trigger : scalar.pfc.threshold.Trigger) :
    scalar.pfc.threshold.arrive f watch trigger s = scalar.pfc.threshold.arrive g watch trigger t := by
  unfold scalar.pfc.threshold.arrive
  simp only [agree]

theorem change_keeps {m m' : image.PfcIngressState} {t : scalar.pfc.threshold.Trigger}
    {action : mechanism_trace.PfcOccupancyAction} {depth : U64} {u : Signals}
    (change : scalar.pfc.threshold.change m t action depth = ok (u, m')) :
    Alike m m' ∧ ∀ plan, u.1 = some plan → plan.channel_index = m.control_channel_index ∧
      plan.header.controlled_link = m.controlled_link := by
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
  refine ⟨⟨rfl, rfl⟩, fun p is => ?_⟩
  have is : frame = some p := is
  subst is
  split at plan
  · cases same plan
  · obtain ⟨_, _, plan⟩ := bound plan
    obtain ⟨_, _, plan⟩ := bound plan
    cases same plan
    exact ⟨rfl, rfl⟩

/-- **What an admission does to one monitor.** Only a packet that stays changes it, and only
    such a packet makes a frame. The packet has a mark only if the policy says so. -/
theorem admission_keeps {node : event.NodeId} {m after : Option image.PfcIngressState} {t : scalar.pfc.threshold.Trigger}
    {d : Option QueueSpec.Action} {c : Option scalar.QueueAdmissionAction} {u : Signals}
    (run : scalar.pfc.threshold.arrive (answering node) m t d = ok (.Ok (c, u), after)) :
    (∀ m', after = some m' → ∃ m0, m = some m0 ∧ Alike m0 m') ∧
      (∀ plan, u.1 = some plan → (c = some .Enqueue ∨ c = some .Mark) ∧ ∃ m0, m = some m0 ∧
        plan.channel_index = m0.control_channel_index ∧ plan.header.controlled_link = m0.controlled_link) ∧
      ∀ answer, c = some answer → QueueRole.verdict node d = .Ok answer := by
  unfold scalar.pfc.threshold.arrive at run
  have asks : (answering node).call_once d () = ok (QueueRole.verdict node d) := rfl
  cases m with
  | none =>
    simp only [asks, bind_ok] at run
    replace run := passed run
    rcases run with ⟨answer, eq, run⟩ | ⟨_, eq, run⟩
    · cases same run
      exact ⟨fun _ no => (by cases no), fun _ no => (by cases no), fun _ is => by cases is; exact eq⟩
    · failed run
  | some m =>
  dsimp only at run
  obtain ⟨xoff, _, run⟩ := bound run
  have still : ∀ m', some m = some m' → ∃ m0, some m = some m0 ∧ Alike m0 m' :=
    fun _ is => (by cases is; exact ⟨m, rfl, rfl, rfl⟩)
  split at run
  · simp only [asks, bind_ok] at run
    replace run := passed run
    rcases run with ⟨answer, eq, run⟩ | ⟨_, eq, run⟩
    · cases same run
      exact ⟨still, fun _ no => (by cases no), fun _ is => by cases is; exact eq⟩
    · failed run
  obtain ⟨before, _, run⟩ := bound run
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | none => cases same run; exact ⟨still, fun _ no => (by cases no), fun _ no => (by cases no)⟩
  | some depth =>
  dsimp only at run
  obtain ⟨room, _, run⟩ := bound run
  split at run
  · cases same run; exact ⟨still, fun _ no => (by cases no), fun _ no => (by cases no)⟩
  simp only [asks, bind_ok] at run
  replace run := passed run
  rcases run with ⟨answer, eq, run⟩ | ⟨_, eq, run⟩
  swap
  · failed run
  cases answer with
  | High | Trim => cases d with
    | none => cases eq
    | some act => cases act <;> cases eq
  | Drop =>
    cases same run
    exact ⟨still, fun _ no => (by cases no), fun _ is => by cases is; exact eq⟩
  | Enqueue =>
    dsimp only at run
    obtain ⟨⟨u', m'⟩, change, run⟩ := bound run
    cases same run
    obtain ⟨alike, plans⟩ := change_keeps change
    exact ⟨fun _ is => (by cases is; exact ⟨m, rfl, alike⟩), fun plan is => ⟨.inl rfl, m, rfl, plans plan is⟩,
      fun _ is => by cases is; exact eq⟩
  | Mark =>
    dsimp only at run
    obtain ⟨⟨u', m'⟩, change, run⟩ := bound run
    cases same run
    obtain ⟨alike, plans⟩ := change_keeps change
    exact ⟨fun _ is => (by cases is; exact ⟨m, rfl, alike⟩), fun plan is => ⟨.inr rfl, m, rfl, plans plan is⟩,
      fun _ is => by cases is; exact eq⟩

/-- **The monitors keep their links and channels**, and a frame is that of one of them. -/
theorem gauge_keeps {p p' : image.PfcQueueState} {parent : event.Event} {packet : image.PacketDescriptor}
    {lane : Usize} {tag : U64} {incoming : Option event.LinkId} {d : Option QueueSpec.Action}
    {c : Option scalar.QueueAdmissionAction} {u : Signals}
    (run : gauge p parent packet lane incoming d tag = some (c, u, p')) :
    (∀ m' ∈ p'.ingresses.val, ∃ m ∈ p.ingresses.val, Alike m m') ∧
      (∀ plan, u.1 = some plan → (c = some .Enqueue ∨ c = some .Mark) ∧ ∃ m ∈ p.ingresses.val,
        plan.channel_index = m.control_channel_index ∧ plan.header.controlled_link = m.controlled_link) ∧
      ∀ answer, c = some answer → QueueRole.verdict parent.target d = .Ok answer := by
  unfold gauge at run
  replace run := of_result (Option.join_eq_some_iff.mp run)
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry] at run
  obtain ⟨⟨watch, write⟩, look, run⟩ := bound run
  obtain ⟨t, _, run⟩ := bound run
  obtain ⟨⟨r, watch'⟩, granted, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok u' =>
  obtain ⟨c', u'⟩ := u'
  cases same run
  obtain ⟨keeps, plans, answers⟩ := admission_keeps granted
  refine ⟨?_, ?_, answers⟩
  all_goals
    unfold scalar.pfc.egress.monitor at look
    obtain ⟨position, _, look⟩ := bound look
    cases position with
    | none => ?_
    | some j => ?_
  · cases same look
    exact fun m' mem => ⟨m', mem, rfl, rfl⟩
  · dsimp only at look
    obtain ⟨⟨m, back⟩, read, look⟩ := bound look
    cases same look
    obtain ⟨at', put⟩ := slice_taken read
    have mem : m ∈ p.ingresses.val := List.mem_of_getElem? at'
    intro m' mem'
    have mem' : m' ∈ (back _).val := mem'
    rw [put] at mem'
    rcases List.mem_or_eq_of_mem_set mem' with old | rfl
    · exact ⟨m', old, rfl, rfl⟩
    · cases watch' with
      | none => exact ⟨m, mem, rfl, rfl⟩
      | some m1 =>
        obtain ⟨_, is, alike⟩ := keeps m1 rfl
        cases is
        exact ⟨m, mem, alike⟩
  · cases same look
    intro plan is
    obtain ⟨_, _, no, _⟩ := plans plan is
    cases no
  · dsimp only at look
    obtain ⟨⟨m, back⟩, read, look⟩ := bound look
    cases same look
    obtain ⟨at', put⟩ := slice_taken read
    intro plan is
    obtain ⟨stays, _, eq, both⟩ := plans plan is
    cases eq
    exact ⟨stays, m, List.mem_of_getElem? at', both⟩

/-! ## The queue -/

/-- The packet stays in the queue. -/
def stays : Option scalar.QueueAdmissionAction → Bool
  | some .Enqueue | some .Mark => true
  | _ => false

/-- The packet gets the CE bit. -/
def marks : Option scalar.QueueAdmissionAction → Bool
  | some .Mark => true
  | _ => false

/-- **What the shipped arrival does to the queue of a PFC port.** -/
theorem arrival_metered {q q' : Library.Ids} {e : event.Event} {tag : U64} {packet : image.PacketDescriptor}
    {flow : image.FlowDescriptor} {pol : model.DropMarkPolicy} (adm : QueueRole.Admitted pol) {cap seed bytes : U64}
    {p : image.PfcQueueState} {ports : Slice image.PfcIngressState} {back} {order : Option Order}
    {b' : scalar.pfc.egress.Buffer Ring} {incoming link : Option event.LinkId} {busy : Option event.PayloadId}
    {pending pending' : Bool} {drops drops' : U64} {place : scalar.queue.Place} {o : scalar.pfc.egress.Admission}
    (open' : lift (alloc.vec.Vec.deref_mut p.ingresses) = ok (ports, back))
    (run : scalar.queue.arrive ringOps setOps lineOps e tag packet flow incoming pol cap seed ⟨ports, order, bytes⟩
      ⟨some p.paused_by_controller, link, busy⟩ pending drops q place none = ok (.Ok o, b', pending', drops', q')) :
    ∃ (count : U64) (lane : Usize), count.val = q.contents.length ∧ q.contents.length ≤ Usize.max ∧
      laneIn flow packet.kind = some lane ∧
      gauge p e packet lane incoming (QueueRole.decision pol cap count bytes packet seed e tag) tag =
        some (o.choice, o.update, { p with ingresses := back b'.ingresses }) ∧
      o.kept = stays o.choice ∧ o.mark = marks o.choice ∧
      if o.kept = true then
        let wakes := link.isSome && busy.isNone && !pending && openAt p.paused_by_controller lane.val
        U64.checked_add bytes packet.size_bytes = some b'.bytes ∧ b'.order = queued order lane ∧ Takes order lane ∧ drops' = drops ∧
          q'.contents = QueueRole.placed place q.contents e.payload ∧
          o.token = (if wakes = true then some e.payload else none) ∧ pending' = (pending || wakes)
      else b'.bytes = bytes ∧ b'.order = order ∧ U64.checked_add drops 1#u64 = some drops' ∧ o.token = none ∧
        pending' = pending ∧ q' = q := by
  unfold scalar.queue.arrive at run
  obtain ⟨count, shipped, run⟩ := bound run
  obtain ⟨short, size⟩ := counts shipped
  obtain ⟨⟨r, b, pend, dropped⟩, arrive, run⟩ := bound run
  cases r with
  | Err _ => cases same run
  | Ok o' =>
  simp only [uncurry] at run
  have ends : o' = o ∧ b = b' ∧ pend = pending' ∧ dropped = drops' ∧
      (if stays o'.choice = true then q'.contents = QueueRole.placed place q.contents e.payload else q' = q) := by
    obtain ⟨choice, keep, mark, token, update⟩ := o'
    rcases choice with _ | (_ | _ | _ | _ | _) <;>
      simp only [stays, ite_true, Bool.false_eq_true, ite_false] at run ⊢ <;>
      try (cases same run; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    all_goals
      cases place with
      | Tail =>
        obtain ⟨w, append, run⟩ := bound run
        cases same run
        cases same append
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | At i =>
        obtain ⟨w, put, run⟩ := bound run
        cases same run
        simp only [alloc.collections.vec_deque.VecDequePayloadIdGlobal.Insts.Days_executorScalarQueueWaiting.put,
          alloc.collections.vec_deque.VecDeque.insert] at put
        split at put
        · cases same put; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · simp at put
      | Ranked => cases same run; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl, joins⟩ := ends
  clear run
  unfold scalar.pfc.egress.arrive at arrive
  simp only [core.option.Option.is_some, Option.isSome_some, ite_true] at arrive
  obtain ⟨⟨packet1, lane⟩, class', arrive⟩ := bound arrive
  obtain ⟨i, prio, class'⟩ := bound class'
  obtain ⟨c, cast, class'⟩ := bound class'
  cases same class'
  have lanes : laneIn flow packet.kind = some lane := by
    simp only [laneIn, prio, bind_ok, cast, ControlFrame.result_ok]
  obtain ⟨⟨watch, write⟩, look, arrive⟩ := bound arrive
  obtain ⟨t, trig, arrive⟩ := bound arrive
  obtain ⟨⟨r, watch'⟩, granted, arrive⟩ := bound arrive
  replace arrive := passed arrive
  rcases arrive with ⟨⟨choice, update⟩, rfl, arrive⟩ | ⟨_, rfl, arrive⟩
  swap
  · failed arrive
  have call := QueueRole.decide_spec pol adm cap count bytes packet seed e tag
  have gauged : gauge p e packet lane incoming (QueueRole.decision pol cap count bytes packet seed e tag) tag =
      some (choice, update, { p with ingresses := back (write watch') }) := by
    have granted : scalar.pfc.threshold.arrive (answering e.target) watch t
        (QueueRole.decision pol cap count bytes packet seed e tag) = ok (.Ok (choice, update), watch') :=
      (answered (by exact call) watch t).symm.trans granted
    simp only [gauge, open', bind_ok, uncurry, look, trig, granted, ControlFrame.result_ok, Option.join_some]
  refine ⟨count, lane, size, short, lanes, ?_⟩
  have low : ∀ answer, choice = some answer → answer = .Enqueue ∨ answer = .Mark ∨ answer = .Drop := fun answer is => by
    have verdict := (gauge_keeps gauged).2.2 answer is
    cases d : QueueRole.decision pol cap count bytes packet seed e tag with
    | none => rw [d] at verdict; cases verdict
    | some act => rw [d] at verdict; cases act <;> cases verdict <;>
        first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  dsimp only at arrive
  obtain ⟨⟨choice1, keep, mark⟩, sorts, arrive⟩ := bound arrive
  have sorted : choice1 = choice ∧ keep = stays choice ∧ mark = marks choice := by
    cases choice with
    | none => cases same sorts; simp [stays, marks]
    | some answer => rcases low answer rfl with rfl | rfl | rfl <;> simp only [bind_ok, uncurry] at sorts <;> (cases same sorts; simp [stays, marks])
  obtain ⟨rfl, keeps, bit⟩ := sorted
  simp only [uncurry] at arrive
  replace joins : ∀ o2 : scalar.pfc.egress.Admission, o2 = o' → o2.choice = choice1 → if keep = true then
      q'.contents = QueueRole.placed place q.contents e.payload else q' = q := by
    rintro _ rfl is
    rw [keeps, ← is]; exact joins
  cases keep with
  | true =>
    obtain ⟨⟨parent1, pend1, token⟩, wake, arrive⟩ := bound arrive
    have woke : e = parent1 ∧ token = (if (link.isSome && busy.isNone && !pending && openAt p.paused_by_controller lane.val) = true
        then some e.payload else none) ∧
        pend1 = (pending || (link.isSome && busy.isNone && !pending && openAt p.paused_by_controller lane.val)) := by
      cases link with
      | none => cases same wake; simp
      | some _ =>
      cases busy with
      | some _ => cases same wake; simp
      | none =>
      simp only [Option.isSome_some, ite_true, core.option.Option.is_none, Option.isNone_none] at wake
      cases pending with
      | true => cases same wake; simp
      | false =>
      simp only [Bool.false_eq_true, ite_false] at wake
      obtain ⟨free, opens, wake⟩ := bound wake
      rw [DispatchProof.SwitchReady.gate opens] at wake
      cases is : openAt p.paused_by_controller lane.val <;>
        simp only [is, ite_true, Bool.false_eq_true, ite_false] at wake <;> (cases same wake; simp)
    obtain ⟨rfl, tokens, pends⟩ := woke
    -- The packet joins the data queue, so the port counts its bytes.
    have joined : choice1 = some .Enqueue ∨ choice1 = some .Mark := by
      cases choice1 with
      | none => cases keeps
      | some answer => rcases low answer rfl with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr rfl | cases keeps
    rcases joined with rfl | rfl
    all_goals
    simp only [lift, bind_ok, uncurry, Bool.false_eq_true, ite_false] at arrive
    cases charge : U64.checked_add bytes packet.size_bytes with
    | none => rw [charge] at arrive; stopped arrive
    | some total =>
    rw [charge] at arrive
    obtain ⟨_, yes, arrive⟩ := bound arrive
    cases same yes
    kept arrive
    cases order with
    | none =>
      cases same arrive
      replace joins := joins _ rfl rfl
      simp only [ite_true] at joins
      refine ⟨gauged, keeps, bit, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨rfl, rfl, fun _ no => (by cases no), rfl, joins, tokens, pends⟩
    | some ord =>
      dsimp only at arrive
      obtain ⟨ord', push, arrive⟩ := bound arrive
      cases same arrive
      replace joins := joins _ rfl rfl
      simp only [ite_true] at joins
      refine ⟨gauged, keeps, bit, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨rfl, by simp [queued, push], fun _ is => (by cases is; exact ⟨_, push⟩), rfl, joins, tokens, pends⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at arrive
    cases more : U64.checked_add drops 1#u64 with
    | none => rw [more] at arrive; obtain ⟨_, no, arrive⟩ := bound arrive; cases same no; stopped arrive
    | some total =>
    rw [more] at arrive
    obtain ⟨_, yes, arrive⟩ := bound arrive
    cases same yes
    kept arrive
    cases same arrive
    replace joins := joins _ rfl rfl
    simp only [Bool.false_eq_true, ite_false] at joins
    refine ⟨gauged, keeps, bit, ?_⟩
    rw [ite_eq_right (by simp)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, joins⟩

end DispatchProof.SwitchArrive
