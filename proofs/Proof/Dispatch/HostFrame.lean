import Proof.Dispatch.HostReady
import Proof.Dispatch.HostTimeout
import Proof.Dispatch.PairFrame
import Proof.Dispatch.ControlFrame
import Proof.Dispatch.TcpSend
import Proof.Dispatch.Reaction

/-! # The state of a host after its card took a sender

`host_frame` runs before the service of the packet. The sender builds its packet, the card sets the sender's place, and
the timers of the sender are the first children of the call. The packet enters the store with this time as its source time,
gets its path in a run with spraying, and is recorded. It is at the front of the queue then, and the service that follows
takes it from there. `FrameLeft` states this for the run, and `Placement` what the host reads and writes. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- What a sender reads of its host when it builds a packet. -/
def asking (net : image.SimulationImage) (count : U64) (node : event.NodeId) (a : Raw) (flow : event.FlowId) (class' : U8)
    (full : Bool) : scalar.host.pair.Context :=
  { full, node, node_count := count, stop_time_ns := net.stop_time_ns, parent := a, flow, «class» := class' }

/-- Only the sender and receiver rows are private to the host. -/
def Shipment.visible (o : Shipment) : Shipment := { o with ends := withoutBitmaps o.ends }

def Shipment.request (o : Shipment) (node : event.NodeId) (token : event.PayloadId) : Option scalar.SupersededTimer :=
  o.superseded.map fun t => ⟨node, token, t⟩

/-- The host after the step `o` of the sender at `place`, with the next origin sequence `cursor`, the queue `queue`, and
    `port` as the state of its link. -/
def shipped (s : image.HostState) (place : Usize) (o : Shipment) (port : Option image.HostPfcState) (cursor : U64)
    (queue : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) : image.HostState :=
  { s with
    queue := queue, generators := s.generators.set place o.new.generator, pfc := port, roce_selective := o.new.selective
    swift_receivers := o.ends
    next_origin_seq := cursor, next_payload_seq := o.next, sourced_packets := o.sourced }

/-- **What the host does when its card takes the sender at `place`**, up to the service of the packet. -/
structure Placement (net : image.SimulationImage) (s : image.HostState) (node : event.NodeId) (a : Raw) (place : Usize) (class' : U8)
    (before out : Children) (link : image.LinkDescriptor) (g : image.FlowGeneratorState) (count : U64) (token : event.PayloadId)
    (o : Shipment) (port : Option image.HostPfcState) (cursor : U64) : Prop where
  egress : linkOf net s.egress_link = some link
  sender : s.generators.val[place.val]? = some g
  counted : ControlFrame.nodes net = some count
  owned : scalar.card.token g = ok (some token)
  builds : ∃ full rows rows', scalar.host.pair.frame (asking net count node a g.flow class' full) g (s.roce_selective, s.swift_receivers)
    s.next_payload_seq s.sourced_packets link rows =
      ok (.Ok o.frame, o.new.generator, (o.new.selective, o.ends), o.next, o.sourced, rows')
  sits : ∃ seated, scalar.host.reseat node s.pfc class' place true o.new.generator = ok (.Ok (), seated) ∧
    scalar.card.served seated place = ok port
  timers : scalar.qp.timers node a token o.new.tick o.new.deadline s.next_origin_seq before = ok (.Ok (), cursor, out)

variable {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {place class' : Usize} {before out : Children}

private theorem borrowed_at {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α} {back : α → alloc.vec.Vec α}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (a, back)) :
    v.val[i.val]? = some a ∧ back = v.set i := by
  by_cases inside : i.val < v.val.length
  · refine ⟨?_, funext fun x => alloc.vec.Vec.ext _ _ (by rw [vec_write inside run]; simp)⟩
    rw [alloc.vec.Vec.index_mut_slice_index] at run
    obtain ⟨⟨y, other⟩, get, eq, _⟩ := Protocols.success (alloc.vec.Vec.index_mut_usize_spec v i inside)
    rw [get] at run
    rw [List.getElem?_eq_getElem inside, ← (Prod.mk.inj (same run)).1, eq]
  · rw [alloc.vec.Vec.index_mut_slice_index] at run
    simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize,
      List.getElem?_eq_none (Nat.le_of_not_lt inside)] at run

/-- A sender that waits at the card has a token. -/
theorem waits_token {g : image.FlowGeneratorState} (waits : scalar.card.waits g = ok true) :
    ∃ token, scalar.card.token g = ok (some token) := by
  unfold scalar.card.waits at waits
  unfold scalar.card.token
  cases kind : g.kind <;> simp only [kind] at waits ⊢ <;> first | exact ⟨_, rfl⟩ | (cases same waits; done)

/-- **`build_frame` on the shipped state.** -/
theorem placement (whole : x.local_node = none) {rows rows' : scalar.host.RoceRows} {d : image.PacketDescriptor}
    (waits : ∀ s g, (states x.hosts)[node.state_slot.val]? = some s → s.generators.val[place.val]? = some g →
      scalar.card.waits g = ok true)
    (run : scalar.host.pair.TransitionState.build_frame x node a place class' rows before = ok (.Ok d, y, rows', out)) :
    ∃ s link g count token o port cursor queue,
      Placement x.image s node.id a place (UScalar.cast .U8 class') before out link g count token o port cursor ∧ d = o.packet ∧
        queue.contents = o.packet.id :: s.queue.contents ∧ y.packets = x.packets ∧
        y.superseded_timers.val = x.superseded_timers.val ++ (o.request node.id token).toList ∧
        Framed x { y with superseded_timers := x.superseded_timers } (UScalar.cast .Usize node.state_slot) s
          (shipped s place o port cursor queue) := by
  unfold scalar.host.pair.TransitionState.build_frame at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨r, look, run⟩ := bound run
  unfold scalar.TransitionState.local_state_slot scalar.state_slot at look
  simp only [whole, lift, bind_ok] at look
  cases same look
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
  cases o with
  | none => obtain ⟨_, _, run⟩ := bound run; cases same run
  | some pair =>
  obtain ⟨s, i⟩ := pair
  dsimp only [uncurry] at run
  have E := entered enter
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok link =>
  simp only [bind_ok] at run
  obtain ⟨⟨g, put⟩, lent, run⟩ := bound run
  obtain ⟨sender, rfl⟩ := borrowed_at lent
  dsimp only [uncurry] at run
  simp only [lift, bind_ok] at run
  obtain ⟨r2, convert, run⟩ := bound run
  have waits := waits s g (by simpa using E.state) sender
  obtain ⟨token, owned⟩ := waits_token waits
  rw [owned, bind_ok] at run
  obtain ⟨⟨r3, g1, ⟨sel, ends⟩, next, sourced, rows1⟩, built, run⟩ := bound run
  dsimp only [uncurry] at run
  cases r3 with
  | Err e => simp at run
  | Ok f =>
  simp only [bind_ok] at run
  let o : Shipment := ⟨⟨g1, sel, f.tick_ns, f.timer_ns⟩, f.data, next, sourced, ends, f.superseded_ns⟩
  have link' : linkOf x.image s.egress_link = some link := by
    unfold scalar.host.image_link at look
    obtain ⟨o, look, eq⟩ := bound look
    cases o with
    | none => simp [core.option.Option.ok_or] at eq
    | some l =>
      simp only [core.option.Option.ok_or] at eq
      cases same eq
      simp only [linkOf]
      rw [show scalar.indexed_lookup scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool
        (alloc.vec.Vec.deref x.image.links) s.egress_link s.egress_link = _ from look, Result.match.ok]
  have count : ControlFrame.nodes x.image = some (core.result.Result.unwrap_or r2 core.num.U64.MAX) := by
    unfold ControlFrame.nodes
    rw [convert, bind_ok]; rfl
  -- What both cases of the seat do after it.
  have finish : ∀ {seated port}, scalar.host.reseat node.id s.pfc (UScalar.cast .U8 class') place true g1 = ok (.Ok (), seated) →
      scalar.card.served seated place = ok port → ∀ {cursor out'} {queue : alloc.collections.vec_deque.VecDeque _ _},
      queue.contents = f.data.id :: s.queue.contents →
      scalar.qp.timers node.id a token f.tick_ns f.timer_ns s.next_origin_seq before = ok (.Ok (), cursor, out') →
      ∀ {y1}, scalar.host.TransitionState.supersede { x with hosts := back (some (shipped s place o port cursor queue, i)) }
        node.id token f.superseded_ns = ok y1 →
      ok ((core.result.Result.Ok f.data : core.result.Result _ scalar.ExecutionError), y1, rows1, out') =
        ok (core.result.Result.Ok d, y, rows', out) →
      ∃ s link g count token o port cursor queue,
        Placement x.image s node.id a place (UScalar.cast .U8 class') before out link g count token o port cursor ∧ d = o.packet ∧
          queue.contents = o.packet.id :: s.queue.contents ∧ y.packets = x.packets ∧
          y.superseded_timers.val = x.superseded_timers.val ++ (o.request node.id token).toList ∧
        Framed x { y with superseded_timers := x.superseded_timers } (UScalar.cast .Usize node.state_slot) s
          (shipped s place o port cursor queue) := by
    intro seated port sits served cursor out' queue line timers y1 release run
    obtain ⟨ts, rfl, released⟩ := superseded release
    cases same run
    exact ⟨s, link, g, _, token, o, port, cursor, _,
      ⟨link', sender, count, owned, ⟨_, _, _, built⟩, ⟨_, sits, served⟩, timers⟩, rfl, line, rfl, released, borrowed enter _⟩
  obtain ⟨b, still, run⟩ := bound run
  cases b with
  | true =>
    simp only [ite_true] at run
    obtain ⟨port, served, run⟩ := bound run
    obtain ⟨vd, push, run⟩ := bound run
    cases same push
    obtain ⟨⟨r4, cursor, out'⟩, timers, run⟩ := bound run
    cases r4 with
    | Err e => simp at run
    | Ok _ =>
    dsimp only [uncurry] at run
    simp only [bind_ok] at run
    obtain ⟨y1, release, run⟩ := bound run
    exact finish (by unfold scalar.host.reseat; rw [still, bind_ok]; rfl) served (by rfl) timers release run
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r4, seated⟩, seat, run⟩ := bound run
    cases r4 with
    | Err e => simp at run
    | Ok _ =>
    dsimp only [uncurry] at run
    simp only [bind_ok] at run
    obtain ⟨port, served, run⟩ := bound run
    obtain ⟨vd, push, run⟩ := bound run
    cases same push
    obtain ⟨⟨r5, cursor, out'⟩, timers, run⟩ := bound run
    cases r5 with
    | Err e => simp at run
    | Ok _ =>
    dsimp only [uncurry] at run
    simp only [bind_ok] at run
    obtain ⟨y1, release, run⟩ := bound run
    exact finish (by unfold scalar.host.reseat; rw [still, bind_ok]; exact seat) served (by rfl) timers release run

/-- **What `host_frame` does to the run**, from the state `x` in which the host is `s`, to `y`, in which it is `t`. -/
structure FrameLeft (SPRAY : Bool) (x y : Rust) (slot : Usize) (s t : image.HostState) (packet : image.PacketDescriptor) (now : U64)
    (req : Option scalar.SupersededTimer) : Prop where
  read : (states x.hosts)[slot.val]? = some s
  states : states y.hosts = (states x.hosts).set slot.val t
  indices : layout y.hosts = layout x.hosts
  segments : y.tcp_sent_segments = x.tcp_sent_segments
  switches : y.switch_states = x.switch_states
  bytes : y.switch_queue_bytes = x.switch_queue_bytes
  orders : y.switch_pfc_orders = x.switch_pfc_orders
  timers : y.superseded_timers.val = x.superseded_timers.val ++ req.toList
  whole : y.local_node = x.local_node
  net : y.image = x.image
  calm : Calm x y
  absent : packets x packet.id.val = none
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  enters : packets y = (packets x).put packet.id.val ⟨packet, some now.val, ⟨0, false⟩⟩
  /-- The packet has its full length, and no other packet gets another length to remember. -/
  lengths : SwitchArm.saved y.packets = SwitchArm.saved x.packets
  draws : DrawsAll x y (drawing SPRAY [packet])
  wrote : Completion.Wrote [.sourced packet] x y

/-- **`host_frame` on the shipped state.** -/
theorem frame_left {SPRAY : Bool} (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (waits : ∀ s g, (states x.hosts)[node.state_slot.val]? = some s → s.generators.val[place.val]? = some g →
      scalar.card.waits g = ok true)
    (run : scalar.host.pair.TransitionState.host_frame SPRAY x node a place class' before = ok (.Ok (), y, out)) :
    ∃ s link g count token o port cursor queue,
      Placement x.image s node.id a place (UScalar.cast .U8 class') before out link g count token o port cursor ∧
        queue.contents = o.packet.id :: s.queue.contents ∧
        FrameLeft SPRAY x y (UScalar.cast .Usize node.state_slot) s (shipped s place o port cursor queue) o.packet a.key.time_ns
          (o.request node.id token) := by
  unfold scalar.host.pair.TransitionState.host_frame at run
  obtain ⟨⟨r, x1, rows, out1⟩, build, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok d =>
  dsimp only [uncurry] at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨s, link, g, count, token, o, port, cursor, queue, P, rfl, line, kept, released, F⟩ := placement whole waits build
  obtain ⟨x2, publish, run⟩ := bound run
  obtain ⟨transitions, rfl⟩ := published publish
  obtain ⟨⟨r, x3⟩, enter, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  have lengths := SourceTick.entered_saved (by change StoreProof.StoreInv _ x1.packets; rw [kept]; exact store) enter
  obtain ⟨absent, ⟨ps, rfl⟩, store', enters⟩ := SourceTick.entered (by change StoreProof.StoreInv _ x1.packets; rw [kept]; exact store) enter
  dsimp only [uncurry] at run
  simp only [bind_ok] at run
  obtain ⟨sprayer, draws, run⟩ := TcpSend.injecting run fun _ _ => by simp
  obtain ⟨⟨r, x5⟩, log, run⟩ := bound run
  cases same run
  have wrote := Completion.sourced_wrote log
  obtain ⟨_, _, _, _, rfl⟩ := SourceTick.recorded log
  have before : packets x1 = packets x := by simp only [packets, kept]
  refine ⟨s, link, g, count, token, o, port, cursor, queue, P, line, {
    read := F.read, states := F.states, indices := F.indices, segments := F.segments, switches := F.switches, bytes := F.bytes
    orders := F.orders, timers := released, whole := F.whole, net := F.net, calm := ⟨F.calm.1, F.calm.2, F.calm.3⟩
    absent := before ▸ absent, store := store', enters := ?_, lengths := by rw [kept] at lengths; exact lengths, draws := ?_, wrote := ?_ }⟩
  · rw [← before]; exact enters
  · exact (draws.before (x := x) F.net F.choices).after rfl rfl
  · exact wrote.frame F.silent rfl

end DispatchProof.HostArm
