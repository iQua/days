import Proof.Dispatch.AnswerFits
import Proof.Dcqcn.Np

/-! # Data at a DCQCN receiver, as a case of `host_remote_arrival`

The notification point of the flow counts the packet, and a marked packet may cause a CNP
(`dcqcn::notify`). The packet ends. The CNP then takes its place in the source order of
the queue, and it wakes the transmitter if that is idle. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **What data does to the host of a DCQCN receiver.** `out` is the CNP, if the
    notification point sends one, with the word whether it wakes the transmitter. -/
def dcqcnReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    let st := input.privateState.rest.state
    ∃ (packet : RustTime.image.PacketDescriptor) (rs : Slice RustTime.image.DcqcnReceiverState) (position : Usize)
      (receiver r' : RustTime.image.DcqcnReceiverState) (count : U64) (busy : Option event.PayloadId)
      (total next sourced : U64) (wake : Bool) (out : Option (RustTime.image.PacketDescriptor × Bool)),
      Brings sent a packet ∧ packet.kind = .Data ∧ st.dcqcn_receivers = some rs ∧
      scalar.flow_position image.DcqcnReceiverState.Insts.Days_executorScalarOfFlow rs packet.flow = ok (some position) ∧
      rs.val[position.val]? = some receiver ∧ count.val = input.privateState.rest.net.nodes.val.length ∧
      (busy.map (·.val)).toList = input.committedService ∧
      scalar.dcqcn.notify a.target count a packet receiver st.received_packets st.next_payload_seq st.sourced_packets
        busy input.privateState.wake = ok (.Ok out, r', total, next, sourced, wake) ∧
      plan = settles input a { st with
        dcqcn_receivers := some (rs.set position r'), received_packets := total, next_payload_seq := next
        sourced_packets := sourced } wake out (ends := some .Delivered) ∧ timer = none

/-- The packet is data, and this host has a DCQCN receiver for its flow. -/
def DcqcnData (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e s rs position, packets x a.payload.val = some e ∧ e.descriptor.kind = .Data ∧
    (states x.hosts)[n.state_slot.val]? = some s ∧ s.dcqcn_receivers = some rs ∧
    scalar.flow_position image.DcqcnReceiverState.Insts.Days_executorScalarOfFlow rs e.descriptor.flow =
      ok (some position)

/-- The state of a host, lent from any shape of the store. -/
theorem state_lent {x : Rust} {node : image.NodeDescriptor} {s : image.HostState}
    {back : core.result.Result image.HostState scalar.ExecutionError → Rust} (whole : x.local_node = none)
    (run : scalar.TransitionState.host_state_mut x node = ok (.Ok s, back)) :
    (states x.hosts)[node.state_slot.val]? = some s ∧ ∀ s', Rehomed x (back (.Ok s')) node.state_slot.val s' := by
  unfold scalar.TransitionState.host_state_mut at run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at run
  obtain ⟨⟨o, put⟩, read, run⟩ := bound run
  cases o with
  | none => simp at run
  | some p =>
  obtain ⟨t, i⟩ := p
  cases same run
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  exact ⟨at' ▸ E.state, fun s' => by have := rehomed E at' s'; simpa only [whole] using this⟩

/-- **`host_remote_arrival` gives the packet to its receiver**, which is at the flow's target. -/
theorem dcqcn_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {s : image.HostState}
    {rs : Slice image.DcqcnReceiverState} {position : Usize}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (data : e.descriptor.kind = .Data)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (has : s.dcqcn_receivers = some rs)
    (found : scalar.flow_position image.DcqcnReceiverState.Insts.Days_executorScalarOfFlow rs e.descriptor.flow =
      ok (some position))
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    (∃ f, flowOf x.image e.descriptor.flow = some f ∧ node.id = f.target) ∧
      scalar.host.TransitionState.host_dcqcn_data_arrival SPRAY x node a e.descriptor position blank =
        ok (.Ok (), y, out) := by
  have watched : ∀ {r}, scalar.host.TransitionState.dcqcn_receiver x node e.descriptor.flow = ok (.Ok r) →
      r = some position := by
    intro r read
    unfold scalar.host.TransitionState.dcqcn_receiver at read
    obtain ⟨t, read', read⟩ := bound read
    cases t with
    | Err e => simp at read
    | Ok t =>
    obtain rfl := Option.some.inj (host.symm.trans (state_read whole read'))
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, has, found] at read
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
    obtain ⟨r2, look, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, data] at run
    obtain ⟨r3, watch, run⟩ := bound run
    cases r3 with
    | Err e => simp at run
    | Ok r3 =>
    have eq := watched watch
    subst eq
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨r4, ends, run⟩ := bound run
    cases r4 with
    | Err e => simp at run
    | Ok r4 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨⟨flow, at_end look ends⟩, run⟩
  · obtain ⟨r2, look, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, data] at run
    obtain ⟨r3, watch, run⟩ := bound run
    cases r3 with
    | Err e => simp at run
    | Ok r3 =>
    have eq := watched watch
    subst eq
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨r4, ends, run⟩ := bound run
    cases r4 with
    | Err e => simp at run
    | Ok r4 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨⟨flow, at_end look ends⟩, run⟩

/-- **What the receiver leaves.** The packet ended in `w`. `s₁` is the host before the CNP. -/
theorem dcqcn_does {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {position : Usize} {blank children : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_dcqcn_data_arrival SPRAY x node a packet position blank =
      ok (.Ok (), y, children)) :
    ∃ s rs receiver r' count total next sourced wake out w,
      s.dcqcn_receivers = some rs ∧ rs.val[position.val]? = some receiver ∧ count.val = x.image.nodes.val.length ∧
      scalar.dcqcn.notify node.id count a packet receiver s.received_packets s.next_payload_seq s.sourced_packets
        s.in_service s.tx_ready_pending = ok (.Ok out, r', total, next, sourced, wake) ∧
      Taken x w node.state_slot.val packet s { s with
        tx_ready_pending := wake, dcqcn_receivers := some (rs.set position r'), next_payload_seq := next
        sourced_packets := sourced, received_packets := total } ∧
      Completion.Wrote [.arrived packet a.key .Delivered] x w ∧
      match out with
      | none => y = w ∧ children = blank
      | some (cnp, ready) => ∃ echoed,
          scalar.host.TransitionState.send_reply SPRAY w node a cnp echoed ready blank = ok (.Ok (), y, children) := by
  unfold scalar.host.TransitionState.host_dcqcn_data_arrival at run
  obtain ⟨echoed, _, run⟩ := bound run
  obtain ⟨r, convert, run⟩ := bound run
  obtain ⟨count, read, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, lend, run⟩ := bound run
  simp only [uncurry] at run
  cases r1 with
  | Err e => simp at run
  | Ok s =>
  obtain ⟨host, put⟩ := state_lent whole lend
  dsimp only at run
  cases has : s.dcqcn_receivers with
  | none => rw [has] at run; simp at run
  | some rs =>
  rw [has] at run
  dsimp only at run
  obtain ⟨⟨receiver, slot⟩, take, run⟩ := bound run
  obtain ⟨at', wrote⟩ := DispatchProof.SwitchReady.slice_taken take
  simp only [uncurry] at run
  obtain ⟨⟨r2, r', total, next, sourced, wake⟩, note, run⟩ := bound run
  simp only [uncurry] at run
  cases r2 with
  | Err e => simp at run
  | Ok out =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have set : slot r' = rs.set position r' := by
    rw [Slice.eq_iff, wrote]; simp
  rw [set] at run
  obtain ⟨⟨r3, w⟩, ends, run⟩ := bound run
  simp only [uncurry] at run
  cases r3 with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨hs, eq, kept, state⟩ := put { s with
    tx_ready_pending := wake, dcqcn_receivers := some (rs.set position r'), next_payload_seq := next
    sourced_packets := sourced, received_packets := total }
  rw [eq] at ends
  refine ⟨s, rs, receiver, r', count, total, next, sourced, wake, out, w, has, at', Arrival.node_count convert read, note,
    quiet store (.inl rfl) host ⟨hs, x.spray, x.mechanism_transitions, rfl⟩ kept state (.of rfl rfl) ends,
    quiet_wrote store (.inl rfl) ⟨hs, x.spray, x.mechanism_transitions, rfl⟩ ends, ?_⟩
  cases out with
  | none => cases same run; exact ⟨rfl, rfl⟩
  | some p => exact ⟨echoed, run⟩

/-- **A CNP is a new feedback packet of the flow**, and a call without one makes no id. The
    notification point keeps its flow and the size of its CNPs. -/
theorem notify_made {node : event.NodeId} {count received next sourced received' next' sourced' : U64} {a : Raw}
    {packet : image.PacketDescriptor} {r r' : image.DcqcnReceiverState} {busy : Option event.PayloadId}
    {pending wake : Bool} {out : Option (image.PacketDescriptor × Bool)} (data : packet.kind = .Data)
    (run : scalar.dcqcn.notify node count a packet r received next sourced busy pending =
      ok (.Ok out, r', received', next', sourced', wake)) :
    (r'.flow = r.flow ∧ r'.cnp_size_bytes = r.cnp_size_bytes) ∧ match out with
    | none => next' = next
    | some (cnp, _) => cnp.id.val = idOf count.val node.val next.val ∧ next'.val = next.val + 1 ∧
        cnp.ecn_marked = false ∧ cnp.kind = .DcqcnCnp ⟨packet.id⟩ ∧ cnp.flow = packet.flow := by
  obtain ⟨res, r1, received1, next1, sourced1, wake1, run', spec⟩ :=
    DcqcnProof.notify_refines node count a packet r received next sourced busy pending data
  rw [run] at run'
  simp only [ok.injEq, Prod.mk.injEq] at run'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run'
  obtain ⟨_, flow, size, counters, rest⟩ := spec
  refine ⟨⟨flow, size⟩, ?_⟩
  split at rest
  · rename_i sends
    obtain ⟨id, value, rfl, _⟩ := rest
    simp only [DcqcnHostSpec.Counters.arrive, sends, ite_true, DcqcnHostSpec.Counters.mk.injEq] at counters
    exact ⟨by rw [idOf, value, Nat.mul_comm, Nat.add_comm], counters.2.2, rfl, rfl, rfl⟩
  · rename_i sends
    obtain ⟨rfl, _⟩ := rest
    simp only [DcqcnHostSpec.Counters.arrive, sends, Bool.false_eq_true, ite_false, DcqcnHostSpec.Counters.mk.injEq] at counters
    exact UScalar.eq_of_val_eq (by simpa using counters.2.2)

section
variable {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

/-- **Data at a host with a DCQCN receiver** is the step `dcqcnReplies`, on the shipped
    `host_remote_arrival`, in every run. -/
theorem dcqcn_data
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (includes : ∀ {input a plan timer}, dcqcnReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival DcqcnData := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, s, rs, position, stored, data, host, has, found⟩ := case
  obtain ⟨⟨f, target, here⟩, ran⟩ := dcqcn_routed real.whole real.store stored data host has found ran
  obtain ⟨t, rs0, receiver, r', count, total, next, sourced, wake, out, w, has0, at', nodes, note, T, booked, tail⟩ :=
    dcqcn_does real.whole real.store ran
  obtain rfl : t = s := Option.some.inj (T.host.symm.trans host)
  obtain rfl : rs0 = rs := Option.some.inj (has0.symm.trans has)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; simp [factsOf, data, kindOf]
  obtain ⟨fixed, shape⟩ := notify_made data note
  rw [own] at note
  let s₁ : RustTime.image.HostState := { t with
    tx_ready_pending := wake, dcqcn_receivers := some (rs0.set position r'), next_payload_seq := next
    sourced_packets := sourced, received_packets := total }
  have hears : Reception net t s₁ := by
    refine ⟨rfl, rfl, id, ?_, rfl, ⟨rfl, fun _ => rfl⟩⟩
    simp only [Receivers.fixed, receiversOf, s₁, has, Option.map_some, Option.getD_some, Slice.set_val_eq]
    rw [set_view at' (fun r => (r.flow, r.cnp_size_bytes)) (by simp only [fixed])]
  -- The protocol, for any host state that differs from `s₁` in its queue and its event cursor.
  have does : ∀ s' : RustTime.image.HostState, s' = { s₁ with queue := s'.queue, next_origin_seq := s'.next_origin_seq } →
      let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val t)
      replies .host input a (settles input a (erase s') s'.tx_ready_pending out (ends := some .Delivered)) none := by
    intro s' eq input
    refine includes ⟨e.descriptor, rs0, position, receiver, r', count, t.in_service, total, next, sourced, wake, out,
      (brought run there live.1 call stored).1, data, has, found, at', nodes, rfl, note, ?_, rfl⟩
    rw [eq]; rfl
  cases out with
  | none =>
    obtain ⟨rfl, rfl⟩ := tail
    have shape : next = t.next_payload_seq := shape
    exact replying (SPRAY := SPRAY) (ends := some .Delivered) (hops := none) (out := none) owned ids distinct listed returns run given buf held rest' sync wf
      live mem owner rfl role ran' (T.silent real.whole named (by rw [shape]) ⟨rfl, rfl, rfl, rfl⟩) empty rfl other target
      (own ▸ here) ⟨hears.1, hears.2, hears.3, hears.4, hears.5, hears.6⟩ rfl T.timers (by simp) (by simp) (does s₁ rfl)
      (logged := by exact ⟨e, stored, booked⟩)
  | some p =>
    obtain ⟨cnp, ready⟩ := p
    obtain ⟨echoed, sent⟩ := tail
    obtain ⟨id, counter, mark, kind', flow⟩ := shape
    have M : Made x a e.descriptor t s₁ cnp :=
      ⟨by rw [id, nodes, own], counter, mark, by rw [kind']; rfl, flow⟩
    refine answered (SPRAY := SPRAY) (ends := some .Delivered) (hops := none) owned ids distinct listed returns run given buf held rest' sync wf live mem owner rfl
      role ran' own call real.whole T sent empty other target here named M ⟨rfl, rfl, rfl, rfl⟩ hears rfl ?_ does
      (logged := by exact ⟨e, stored, booked.trans (HostReply.replied_wrote (T.whole.trans real.whole) T.store sent)⟩)
    obtain ⟨r0, there', called⟩ := position_flow found
    obtain rfl : r0 = receiver := Option.some.inj (there'.symm.trans at')
    have called : r0.flow = e.descriptor.flow := Result.ok_injective called
    refine hears.answer_fits sized run there T.host stored (by rw [data]; rfl) M.kind flow (by simp [dated, kind']) ?_ (by simp [edgeOf, kind'])
    refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, .tail _ (.head _), List.mem_map.mpr ⟨r', ?_, ?_⟩⟩)
    · simp only [receiversOf, s₁, Option.map_some, Option.getD_some, Slice.set_val_eq]
      exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1)
    · rw [fixed.1, fixed.2, called, flow, Sizes.cnp note]

end

end DispatchProof.HostArm
