import Proof.Dispatch.HostCase

/-! # The arrival of plain data, as a case of `host_remote_arrival`

Data of a source without a transport ends at its host. The host counts it, and nothing
else happens. A host that keeps a DCQCN receiver for the flow is another case. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The host keeps no DCQCN receiver for the flow. -/
def Unwatched (receivers : Option (Slice image.DcqcnReceiverState)) (flow : event.FlowId) : Prop :=
  ∀ rs, receivers = some rs →
    scalar.flow_position image.DcqcnReceiverState.Insts.Days_executorScalarOfFlow rs flow = ok none

/-- **What plain data does to its host**: the counter of received packets grows by one. -/
def plainReplies (image : SimulationImage (family (Role Kept))) (said : Nat → Option RustTime.image.PacketKind) :
    Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ (flow : event.FlowId) (count : U64), said a.payload.val = some .Data ∧
      flow.val = (image.packetIdentity a.payload.val).flow ∧
      Unwatched input.privateState.rest.state.dcqcn_receivers flow ∧
      count.val = input.privateState.rest.state.received_packets.val + 1 ∧
      plan = { rest := { input.privateState.rest with
                 state := { input.privateState.rest.state with received_packets := count } }
               wake := input.privateState.wake, waiting := input.privateState.waiting
               join := ⟨false, [], [], [], input.serviceQueue⟩, ops := [] } ∧
      timer = none

/-- The packet is data of a source without a transport. -/
def PlainData (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e s, packets x a.payload.val = some e ∧ e.descriptor.kind = .Data ∧
    (states x.hosts)[n.state_slot.val]? = some s ∧ Unwatched s.dcqcn_receivers e.descriptor.flow

private theorem slice_read {v : alloc.vec.Vec image.HostState} {slot : Usize} {s : image.HostState}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice image.HostState)
      (alloc.vec.Vec.deref v) slot = ok (some s)) : v.val[slot.val]? = some s := by
  simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
    alloc.vec.Vec.deref] using run

/-- `host_state` reads the row of the host. -/
private theorem state_read {x : Rust} {node : image.NodeDescriptor} {s : image.HostState} (whole : x.local_node = none)
    (run : scalar.TransitionState.host_state x node = ok (.Ok s)) :
    (states x.hosts)[node.state_slot.val]? = some s := by
  unfold scalar.TransitionState.host_state at run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨o, read, run⟩ := bound run
  cases o with
  | none => simp [core.option.Option.ok_or] at run
  | some t =>
  have : t = s := by simpa [core.option.Option.ok_or] using run
  subst this
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  have zero : ∀ {k : Usize}, k = 0#usize → k.val = 0 := fun h => by rw [h]; rfl
  rw [← at']
  unfold scalar.HostStore.state at read
  cases store : x.hosts with
  | Empty => rw [store] at read; simp at read
  | Local e =>
    rw [store] at read; dsimp only at read; split at read
    · rename_i h; cases same read; rw [zero h]; rfl
    · simp at read
  | Table t => rw [store] at read; exact slice_read read
  | LocalSwift e =>
    rw [store] at read; dsimp only at read; split at read
    · rename_i h; cases same read; rw [zero h]; rfl
    · simp at read
  | TableSwift t => rw [store] at read; exact slice_read read

/-- The end of `note_plain_packet`: the host counts a packet for which it is an endpoint. -/
def tally (x : Rust) (node : image.NodeDescriptor) (expected : event.NodeId) (flow : event.FlowId) :
    Result (core.result.Result scalar.ArrivalDisposition scalar.ExecutionError × Rust) := do
  let r1 ← scalar.host.endpoint node.id expected flow
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | .Continue _ =>
    let (r2, back) ← scalar.TransitionState.host_state_mut x node
    match r2 with
    | .Ok state =>
      let o ← lift (U64.checked_add state.received_packets 1#u64)
      let r3 ← core.option.Option.ok_or o (scalar.ExecutionError.CounterOverflow node.id)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | .Continue val1 =>
        let self2 := back (.Ok { state with received_packets := val1 })
        ok (.Ok scalar.ArrivalDisposition.Delivered, self2)
      | .Break residual =>
        let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          scalar.ArrivalDisposition (core.convert.FromSame scalar.ExecutionError) residual
        let self2 := back r2
        ok (r4, self2)
    | .Err error =>
      let self2 := back r2
      ok (.Err error, self2)
  | .Break residual =>
    let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      scalar.ArrivalDisposition (core.convert.FromSame scalar.ExecutionError) residual
    ok (r2, x)

/-- **The count of a received packet on the shipped code.** -/
theorem tallied {x y : Rust} {node : image.NodeDescriptor} {expected : event.NodeId} {flow : event.FlowId}
    {how : scalar.ArrivalDisposition} (whole : x.local_node = none)
    (run : tally x node expected flow = ok (.Ok how, y)) :
    how = .Delivered ∧ ∃ (s : image.HostState) (count : U64) (hs : scalar.HostStore),
      (states x.hosts)[node.state_slot.val]? = some s ∧ count.val = s.received_packets.val + 1 ∧
      y = { x with hosts := hs } ∧ indices hs = indices x.hosts ∧
      states hs = (states x.hosts).set node.state_slot.val { s with received_packets := count } := by
  unfold tally at run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r1, back⟩, lend, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok s =>
  simp only [uncurry, lift, bind_ok] at run
  cases sum : U64.checked_add s.received_packets 1#u64 with
  | none => rw [sum] at run; simp [core.option.Option.ok_or] at run
  | some count =>
  rw [sum] at run
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases same run
  unfold scalar.TransitionState.host_state_mut at lend
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at lend
  obtain ⟨⟨o, put⟩, read, lend⟩ := bound lend
  cases o with
  | none => simp at lend
  | some p =>
  obtain ⟨t, i⟩ := p
  cases same lend
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  refine ⟨rfl, s, count, put (some ({ s with received_packets := count }, i)), at' ▸ E.state, ?_,
    by simp only [whole], ?_, ?_⟩
  · have := (U64.checked_add_bv_spec s.received_packets 1#u64); rw [sum] at this; exact this.2.1
  · rw [E.indexed]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.index
    rw [← eq, List.set_getElem_self]
  · rw [E.stored, at']

private theorem counted {x y : Rust} {node : image.NodeDescriptor} {flow : image.FlowDescriptor}
    {packet : image.PacketDescriptor} (data : packet.kind = .Data) {how : scalar.ArrivalDisposition}
    (run : scalar.host.TransitionState.note_plain_packet x node flow packet = ok (.Ok how, y)) :
    tally x node flow.target flow.id = ok (.Ok how, y) := by
  unfold scalar.host.TransitionState.note_plain_packet at run
  rw [data] at run
  simp only [image.PacketKind.is_feedback, image.PacketKind.is_data, bind_ok, Bool.false_eq_true, ite_false, ite_true] at run
  exact run

/-- **`host_remote_arrival` counts plain data and delivers it.** -/
private theorem plain_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {s : image.HostState}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (data : e.descriptor.kind = .Data)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (free : Unwatched s.dcqcn_receivers e.descriptor.flow)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    out = blank ∧ ∃ flow how w, scalar.host.TransitionState.note_plain_packet x node flow e.descriptor = ok (.Ok how, w) ∧
      scalar.host.TransitionState.deliver SPRAY w node.id a e.descriptor how = ok (.Ok (), y) := by
  have unwatched : ∀ {r}, scalar.host.TransitionState.dcqcn_receiver x node e.descriptor.flow = ok (.Ok r) → r = none := by
    intro r read
    unfold scalar.host.TransitionState.dcqcn_receiver at read
    obtain ⟨t, read', read⟩ := bound read
    cases t with
    | Err e => simp at read
    | Ok t =>
    obtain rfl := Option.some.inj (host.symm.trans (state_read whole read'))
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at read
    split at read
    · simpa using read.symm
    · rename_i rs some
      rw [free rs some] at read
      simpa using read.symm
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [data] at selective
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
    obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, data] at run
    obtain ⟨r3, watch, run⟩ := bound run
    cases r3 with
    | Err e => simp at run
    | Ok r3 =>
    obtain rfl := unwatched watch
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r4, w⟩, count, run⟩ := bound run
    cases r4 with
    | Err e => simp at run
    | Ok how =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry,
      image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq, Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r6, z⟩, ends, run⟩ := bound run
    cases same run
    exact ⟨rfl, flow, how, w, count, ends⟩
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, data] at run
    obtain ⟨r3, watch, run⟩ := bound run
    cases r3 with
    | Err e => simp at run
    | Ok r3 =>
    obtain rfl := unwatched watch
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r4, w⟩, count, run⟩ := bound run
    cases r4 with
    | Err e => simp at run
    | Ok how =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry,
      image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq, Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r6, z⟩, ends, run⟩ := bound run
    cases same run
    exact ⟨rfl, flow, how, w, count, ends⟩

/-- **Plain data at a host** is the step `plainReplies`, on the shipped
    `host_remote_arrival`, in every run. -/
theorem plain_data {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    {said : Nat → Option RustTime.image.PacketKind}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity)
    (includes : ∀ {input a plan timer}, plainReplies image said .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image fix.marks sentBits said reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival PlainData := by
  intro x shown before n h a old children slot this case sync wf live mem owner role call read ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, s, stored, data, host, free⟩ := case
  obtain ⟨rfl, flow, how, w, count, ends⟩ := plain_routed real.whole real.store stored data host free ran
  obtain ⟨rfl, s0, total, hs, host', more, rfl, kept, state⟩ := tallied real.whole (counted data count)
  obtain rfl := Option.some.inj (host.symm.trans host')
  obtain ⟨settled, store, drop, paths⟩ := HostReply.delivered (x := { x with hosts := hs }) (.inl rfl) real.store ends
  obtain ⟨hosts1, image1, node1, ledger1, timers1, switches1⟩ : shown.hosts = hs ∧
      shown.image = x.image ∧ shown.local_node = x.local_node ∧ shown.tcp_sent_segments = x.tcp_sent_segments ∧
      shown.superseded_timers = x.superseded_timers ∧ (shown.switch_states = x.switch_states ∧
        shown.switch_queue_bytes = x.switch_queue_bytes ∧ shown.switch_pfc_orders = x.switch_pfc_orders) := by
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have calm : senders shown = senders x := senders_same host (hosts1.symm ▸ state :
    states shown.hosts = (states x.hosts).set n.state_slot.val { s with received_packets := total }) rfl
  refine alone (SPRAY := SPRAY) (ops := []) (rows := []) (req := none) (timer := none)
    owned ids distinct run given.filled given.marked buf held rest' sync wf live mem owner rfl role ran'
    (s := s) (s' := { s with received_packets := total }) ⟨host, hosts1 ▸ state, hosts1 ▸ kept, switches1,
      node1.trans real.whole, image1, ledger1, store, named ▸ drop, paths.around rfl rfl rfl rfl rfl, rfl, Nat.le_refl _,
      fun tcp net => ⟨(row sentBits (indices x.hosts) tcp net n.state_slot.val { s with received_packets := total }).rest,
        rfl⟩⟩ empty (.nil ..) rfl (by simp) (calm ▸ id) trivial (by rw [timers1]; simp) (fun silent _ => ?_) ?_
  · have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
      rw [listed.packet identity]; simp [factsOf, data, kindOf]
    unfold FeedbackTimerEffect
    dsimp only
    rw [if_neg (fun both => other both.2.2)]
    exact silent
  intro R
  refine includes ⟨e.descriptor.flow, total, data ▸ given.said there _ _ stored (.inl data), ?_, free, more, rfl, rfl⟩
  rw [listed.packet identity]; rfl

end DispatchProof.HostArm
