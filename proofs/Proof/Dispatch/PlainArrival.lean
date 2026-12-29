import Proof.Dispatch.HostCase
import Proof.Dispatch.HostRecords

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

/-- **Data without a branch of its own** in `host_remote_arrival`. A run without HPCC, or
    without Swift, sends data of these transports to the plain handler too. -/
def PlainKind (HPCC : Bool) : image.PacketKind → Prop
  | .Data | .SwiftData _ | .RoceTrimmed _ => True
  | .HpccData _ => HPCC = false
  | _ => False

theorem PlainKind.shape {HPCC : Bool} {kind : image.PacketKind} (plain : PlainKind HPCC kind) :
    kind = .Data ∨ (∃ header, kind = .SwiftData header) ∨ (∃ header, kind = .RoceTrimmed header) ∨
      ∃ header, kind = .HpccData header ∧ HPCC = false := by
  cases kind <;> simp_all [PlainKind]

theorem PlainKind.data {HPCC : Bool} {kind : image.PacketKind} (plain : PlainKind HPCC kind) : kindOf kind = .data := by
  rcases plain.shape with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> rfl

/-- **What plain data does to its host**: the counter of received packets grows by one. -/
def plainReplies (HPCC : Bool) (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ (packet : RustTime.image.PacketDescriptor) (count : U64), Brings sent a packet ∧ PlainKind HPCC packet.kind ∧
      (packet.kind = .Data → Unwatched input.privateState.rest.state.dcqcn_receivers packet.flow) ∧
      count.val = input.privateState.rest.state.received_packets.val + 1 ∧
      plan = { rest := { input.privateState.rest with
                 state := { input.privateState.rest.state with received_packets := count } }
               wake := input.privateState.wake, waiting := input.privateState.waiting
               join := ⟨false, [], [], [], input.serviceQueue⟩, ops := [], ends := some .Delivered } ∧
      timer = none

/-- The packet is data of a source without a transport. -/
def PlainData (HPCC : Bool) (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e s, packets x a.payload.val = some e ∧ PlainKind HPCC e.descriptor.kind ∧
    (states x.hosts)[n.state_slot.val]? = some s ∧ (e.descriptor.kind = .Data → Unwatched s.dcqcn_receivers e.descriptor.flow)

private theorem slice_read {v : alloc.vec.Vec image.HostState} {slot : Usize} {s : image.HostState}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice image.HostState)
      (alloc.vec.Vec.deref v) slot = ok (some s)) : v.val[slot.val]? = some s := by
  simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
    alloc.vec.Vec.deref] using run

/-- `host_state` reads the row of the host. -/
theorem state_read {x : Rust} {node : image.NodeDescriptor} {s : image.HostState} (whole : x.local_node = none)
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
      y = { x with hosts := hs } ∧ layout hs = layout x.hosts ∧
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
  · exact E.kept _
  · rw [E.stored, at']

private theorem counted {x y : Rust} {node : image.NodeDescriptor} {flow : image.FlowDescriptor}
    {packet : image.PacketDescriptor} (data : kindOf packet.kind = .data) {how : scalar.ArrivalDisposition}
    (run : scalar.host.TransitionState.note_plain_packet x node flow packet = ok (.Ok how, y)) :
    tally x node flow.target flow.id = ok (.Ok how, y) := by
  unfold scalar.host.TransitionState.note_plain_packet at run
  cases kind : packet.kind <;> rw [kind] at data run <;> first | cases data; done | skip
  all_goals
    simp only [image.PacketKind.is_feedback, image.PacketKind.is_data, bind_ok, Bool.false_eq_true, ite_false, ite_true] at run
    exact run

/-- **`host_remote_arrival` counts plain data and delivers it.** -/
private theorem plain_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {s : image.HostState}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (data : PlainKind HPCC e.descriptor.kind)
    (host : (states x.hosts)[node.state_slot.val]? = some s) 
    (free : e.descriptor.kind = .Data → Unwatched s.dcqcn_receivers e.descriptor.flow)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    out = blank ∧ ∃ flow how w, scalar.host.TransitionState.note_plain_packet x node flow e.descriptor = ok (.Ok how, w) ∧
      scalar.host.TransitionState.deliver SPRAY w node.id a e.descriptor how = ok (.Ok (), y) := by
  have unwatched : e.descriptor.kind = .Data → ∀ {r}, scalar.host.TransitionState.dcqcn_receiver x node e.descriptor.flow = ok (.Ok r) → r = none := by
    intro data r read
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
      rw [free data rs some] at read
      simpa using read.symm
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  rcases data.shape with found | ⟨header, found⟩ | ⟨header, found⟩ | ⟨header, found, rfl⟩ <;> split at run
  case' inl.isTrue | inr.inl.isTrue | inr.inr.inl.isTrue | inr.inr.inr.isTrue =>
    obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [found] at selective
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
  case' inl.isTrue | inl.isFalse =>
    obtain ⟨r2, flowed, run⟩ := bound run
    rcases r2 with flow | e
    swap
    · simp at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, found] at run
    obtain ⟨r3, watch, run⟩ := bound run
    rcases r3 with r3 | e
    swap
    · simp at run
    obtain rfl := unwatched found watch
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  case' inr.inl.isTrue | inr.inl.isFalse | inr.inr.inl.isTrue | inr.inr.inl.isFalse | inr.inr.inr.isTrue | inr.inr.inr.isFalse =>
    obtain ⟨r2, flowed, run⟩ := bound run
    rcases r2 with flow | e
    swap
    · simp at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, found, Bool.false_eq_true, ite_false] at run
  all_goals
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
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity)
    (includes : ∀ {input a plan timer}, plainReplies HPCC fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival (PlainData HPCC) := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, s, stored, data, host, free⟩ := case
  obtain ⟨rfl, flow, how, w, count, ends⟩ := plain_routed real.whole real.store stored data host free ran
  obtain ⟨rfl, s0, total, hs, host', more, rfl, kept, state⟩ := tallied real.whole (counted data.data count)
  obtain rfl := Option.some.inj (host.symm.trans host')
  obtain ⟨settled, store, drop, paths⟩ := HostReply.delivered (x := { x with hosts := hs }) (.inl rfl) real.store ends
  have wrote := (HostReply.delivered_wrote (x := { x with hosts := hs }) real.store (.inl rfl) ends).frame (x := x) rfl rfl
  obtain ⟨hosts1, image1, node1, ledger1, timers1, flag1, switches1⟩ : shown.hosts = hs ∧
      shown.image = x.image ∧ shown.local_node = x.local_node ∧ shown.tcp_sent_segments = x.tcp_sent_segments ∧
      shown.superseded_timers = x.superseded_timers ∧ shown.has_selective_roce = x.has_selective_roce ∧ (shown.switch_states = x.switch_states ∧
        shown.switch_queue_bytes = x.switch_queue_bytes ∧ shown.switch_pfc_orders = x.switch_pfc_orders) := by
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  refine alone (SPRAY := SPRAY) (mark := none) (ops := []) (rows := []) (req := none) (timer := none)
    owned ids distinct listed run given buf held rest' sync wf live mem owner rfl role ran'
    (s := s) (s' := { s with received_packets := total }) ⟨host, hosts1 ▸ state, hosts1 ▸ kept, switches1,
      node1.trans real.whole, image1, ledger1, flag1, store, named ▸ drop, paths.around rfl rfl rfl rfl rfl, rfl, Nat.le_refl _,
      rfl, rfl, rfl, fun tcp net => ⟨(row sentBits (indices x.hosts) tcp net n.state_slot.val { s with received_packets := total }).rest,
        rfl⟩⟩ empty (.nil ..) rfl (by simp) (Reception.renewed (net := x.image) (.same rfl rfl rfl)) trivial (by rw [timers1]; simp) (fun silent _ => ?_) ?_
    (ends := some .Delivered) (logged := ⟨e, stored, wrote⟩)
  · have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
      rw [listed.packet identity]; simp [factsOf, data.data]
    unfold FeedbackTimerEffect
    dsimp only
    rw [if_neg (fun both => other both.2.2)]
    exact silent
  intro R
  exact includes ⟨e.descriptor, total, (brought run there live.1 call stored).1, data, free, more, rfl, rfl⟩

end DispatchProof.HostArm
