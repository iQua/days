import Proof.Dispatch.HeaderReplies
import Proof.Dispatch.SelectiveData

/-! # The header of a cut packet at a host

`header_arrival` is the whole arm for a packet that a switch has cut, from the shipped `host_remote_arrival` to the run. The handler is
`host_trimmed`: it asks the receiver for its answer (`trimmed_reply`), ends the header, and queues the NACK if there is one. The header is no
delivery, so no counter of received bytes changes and no stage starts. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The end of the header -/

/-- Recording the header touches only the observations. -/
private theorem header_noted {x y : Rust} {node : event.NodeId} {packet : image.PacketDescriptor} {key : event.EventKey}
    {status : core.result.Result Unit scalar.ExecutionError}
    (run : scalar.record.arrival sink x node packet key .Trimmed = ok (status, y)) : HostReply.Noted x y := by
  obtain ⟨w, ⟨_, _, _, _, rfl⟩, rfl | ⟨_, last⟩⟩ := Completion.arrival_recorded run
  · exact .of ⟨_, _, _, _, rfl⟩
  · unfold scalar.record.arrived at last
    obtain ⟨z, push, last⟩ := bound last
    simp only [scalar.TransitionState.Insts.Days_executorScalarRecordSink.arrived] at push
    obtain ⟨rows, _, push⟩ := bound push
    cases same push
    cases same last
    exact ⟨rows, _, _, _, _, rfl⟩

/-- **The header ends at its host** (`deliver`), after a call that changed one host. -/
theorem header_ends {SPRAY : Bool} {x w y : Rust} {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor} {slot : Nat}
    {s s' : image.HostState} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (host : (states x.hosts)[slot]? = some s)
    (moved : Rehomed x w slot s') (run : scalar.host.TransitionState.deliver SPRAY w node a packet .Trimmed = ok (.Ok (), y)) :
    Taken x y slot packet s s' ∧ Completion.Wrote [.arrived packet a.key .Trimmed] x y := by
  obtain ⟨hs, rfl, kept, state⟩ := moved
  unfold scalar.host.TransitionState.deliver at run
  obtain ⟨⟨r, z⟩, log, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  have wrote := arrival_wrote log
  obtain ⟨_, _, _, _, _, rfl⟩ := header_noted log
  have lengths := SwitchArrive.retired_lengths (by exact store) run
  obtain ⟨ps, sp, rfl, store', drop, keeps⟩ := SwitchArrive.retired_paths (by exact store) run
  exact ⟨⟨host, state, kept, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, store', drop,
    keeps.around (x := x) rfl rfl rfl rfl rfl, lengths⟩, wrote.frame rfl rfl⟩

/-! ## The answer of the receiver -/

/-- The lent receiver goes back as it was. -/
private theorem receiver_back {selective : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {receiver : roce_selective.RoceSelectiveReceiverState}
    {back : Option roce_selective.RoceSelectiveReceiverState → Option roce_selective.HostSelectiveRoceState}
    (run : scalar.selective.find_receiver_mut selective flow = ok (some receiver, back)) : back (some receiver) = selective := by
  obtain ⟨sel, position, rfl, ⟨_, at'⟩, put⟩ := selective_lent run
  rw [put]
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
  have : sel.receivers.set position receiver = sel.receivers := by
    rw [Slice.eq_iff, Slice.set_val_eq, ← eq]; exact List.set_getElem_self inside
  rw [this]

/-- The NACK `reply` that the receiver `r` sends for the header `packet`, with a new id. -/
def Refused (packet : image.PacketDescriptor) (node : event.NodeId) (count next seq : U64) (r : roce_selective.RoceSelectiveReceiverState) :
    Option (image.PacketDescriptor × Bool) → Prop
  | none => seq = next
  | some (reply, _) => ∃ nack, reply = { packet with
      id := reply.id, kind := .RoceSelectiveNack nack, size_bytes := r.ack_size_bytes, ecn_marked := false } ∧
        reply.id.val = idOf count.val node.val next.val ∧ seq.val = next.val + 1

/-- **What `trimmed_reply` does to its host.** It reads and writes only the parts of the host that `like` names, so it does the same
    to every host with these parts. -/
theorem trimmed_does {s t next : image.HostState} {node : event.NodeId} {count : U64} {packet : image.PacketDescriptor}
    {header : image.RoceTrimmedHeader} {out : Option (image.PacketDescriptor × Bool)}
    (like : t.roce_selective = s.roce_selective ∧ t.next_payload_seq = s.next_payload_seq ∧ t.sourced_packets = s.sourced_packets ∧
      t.in_service = s.in_service ∧ t.tx_ready_pending = s.tx_ready_pending)
    (run : scalar.selective.trimmed_reply s node count packet header = ok (.Ok out, next)) :
    ∃ sel position r seq sourced wake, s.roce_selective = some sel ∧ Selects sel packet.flow position r ∧
      next = { s with next_payload_seq := seq, sourced_packets := sourced, tx_ready_pending := wake } ∧
      scalar.selective.trimmed_reply t node count packet header =
        ok (.Ok out, { t with next_payload_seq := seq, sourced_packets := sourced, tx_ready_pending := wake }) ∧
      Refused packet node count s.next_payload_seq seq r out := by
  obtain ⟨own, number, total, busy, pending⟩ := like
  unfold scalar.selective.trimmed_reply at run ⊢
  rw [own, number, total, busy, pending]
  obtain ⟨⟨o, back⟩, look, run⟩ := bound run
  rw [look, bind_ok]
  cases o with
  | none => simp at run
  | some r =>
  obtain ⟨sel, position, has, chosen, _⟩ := selective_lent look
  have back := receiver_back look
  simp only [uncurry] at run ⊢
  obtain ⟨answer, ask, run⟩ := bound run
  rw [ask, bind_ok]
  cases answer with
  | Invalid => simp at run
  | Silent =>
    simp only [back] at run ⊢
    cases same run
    refine ⟨sel, position, r, s.next_payload_seq, s.sourced_packets, s.tx_ready_pending, has, chosen, rfl, ?_, rfl⟩
    rw [← own, ← number, ← total, ← pending]
  | Nack nack =>
    simp only at run ⊢
    obtain ⟨⟨status, seq, sourced⟩, alloc, run⟩ := bound run
    rw [alloc, bind_ok]
    cases status with
    | Err e => simp at run
    | Ok id =>
    have issued := allocated alloc
    refine ⟨sel, position, r, seq, sourced, s.tx_ready_pending || (s.in_service.isNone && !s.tx_ready_pending), has, chosen, ?_⟩
    cases idle : s.in_service <;> cases waits : s.tx_ready_pending <;>
      simp [core.option.Option.is_none, idle, waits, back] at run ⊢ <;>
      obtain ⟨rfl, rfl⟩ := run <;>
      simp [Refused, issued]

/-- **What the handler of a header does.** `next` is the host after the answer, and `out` the NACK. The header ends in `w`. -/
theorem header_does {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : image.RoceTrimmedHeader} {blank children : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_trimmed SPRAY x node a packet header blank = ok (.Ok (), y, children)) :
    ∃ f s next out count w, flowOf x.image packet.flow = some f ∧ node.id = f.target ∧ count.val = x.image.nodes.val.length ∧
      scalar.selective.trimmed_reply s node.id count packet header = ok (.Ok out, next) ∧
      Taken x w node.state_slot.val packet s next ∧ Completion.Wrote [.arrived packet a.key .Trimmed] x w ∧
      AnswerSent SPRAY x w y packet node a blank children out := by
  unfold scalar.host.TransitionState.host_trimmed at run
  arrival_read f look at run
  arrival_read u ends at run
  obtain ⟨echoed, echo, run⟩ := bound run
  obtain ⟨count, len, run⟩ := bound run
  have nodes : count.val = x.image.nodes.val.length := by
    rw [← same len, slot_back]; simp
  obtain ⟨⟨r, back⟩, lend, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok s =>
  obtain ⟨host, put⟩ := state_lent whole lend
  simp only [uncurry] at run
  obtain ⟨⟨r1, next⟩, answer, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok out =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r2, w⟩, delivers, run⟩ := bound run
  cases r2 with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨T, wrote⟩ := header_ends store host (put next) delivers
  refine ⟨f, s, next, out, count, w, ?_, ?_, nodes, answer, T, wrote, ?_⟩
  · unfold scalar.TransitionState.flow at look
    unfold flowOf; rw [look]; rfl
  · unfold scalar.host.endpoint at ends
    simp only [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, bind_ok] at ends
    split at ends
    · rename_i eq; simpa using eq
    · simp at ends
  cases out with
  | none => cases same run; exact ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨nack, ready⟩ := p
    simp only at run
    obtain ⟨⟨r3, z, all⟩, send, run⟩ := bound run
    cases r3 with
    | Err e => simp at run
    | Ok _ =>
    simp only [uncurry, bind_ok] at run
    cases same run
    exact ⟨echoed, fun _ => echo, send⟩

/-- **`host_remote_arrival` gives a header to `host_trimmed`**, in a run with selective RoCE. -/
theorem header_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank out : Children}
    {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceTrimmedHeader} (flag : x.has_selective_roce = true)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (stored : packets x a.payload.val = some e)
    (cut : e.descriptor.kind = .RoceTrimmed header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_trimmed SPRAY x node a e.descriptor header blank = ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  arrival_read packet read at run
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  obtain hit | ⟨w, mid, tested, more⟩ := probe run
  all_goals try have hit := hit.2
  · unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at hit
    rw [cut] at hit
    dsimp only at hit
    obtain ⟨⟨r, x1, out1⟩, call, hit⟩ := bound hit
    cases r with
    | Err e => simp at hit
    | Ok _ =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hit
    cases same hit; exact call
  · exfalso
    rcases tested with ⟨off, _⟩ | ⟨_, hit⟩
    · rw [flag] at off; cases off
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at hit
    rw [cut] at hit
    dsimp only at hit
    obtain ⟨⟨r, x1, out1⟩, call, hit⟩ := bound hit
    cases r with
    | Err e => simp at hit
    | Ok _ =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hit
    cases same hit

/-! ## From the handler to the run -/

/-- **The arm for the header of a cut packet.** `pairs` is a check of the validator: an image whose ports trim has a pair with selective
    recovery (`TrimRefusal::NoSelectivePair`). So the run asks the selective receivers before it takes a packet as plain. -/
theorem header_arrival {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (pairs : image.trimming ≠ none → net.host_states.val.any (·.roce_selective.isSome) = true)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (includes : ∀ {input a plan timer}, headerReplies fix.content .host input a plan timer → replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Header := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have still := run.still there
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, stored, cut⟩ := case
  have marked : kindOf e.descriptor.kind = .roceTrimmed := by rw [cut]; rfl
  -- A run with a header trims, so it has a selective pair.
  have flag : x.has_selective_roce = true := by
    rw [still.flag]
    refine pairs fun off => ?_
    have cuts := run.cuts there ⟨wf, sync.valid.1, live, mem, owner, role, ran'⟩
    refine (cuts.state.active a.payload.val ⟨e, stored, marked⟩).1 ?_
    unfold SimulationImage.cut; rw [off]; rfl
  obtain ⟨f, s, next, out, count, w, target, here, nodes, answers, T, booked, sent⟩ :=
    header_does real.whole real.store (header_routed flag real.store stored cut ran)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  -- The header has the identity of the packet that was cut.
  let u := (factsOf e.descriptor).original net
  have data : u.kind = .data := by rw [Facts.original_kind]; exact ite_eq_left marked
  have identity : fix.identity a.payload.val = some u := run.known there _ _ (identity_of stored)
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]
    change u.kind ≠ _
    rw [data]; decide
  -- The host of the model has the parts that the receiver reads.
  let t : RustTime.image.HostState := { erase s with in_service := s.in_service, tx_ready_pending := s.tx_ready_pending }
  obtain ⟨sel, position, r, seq, sourced, wake, has, chosen, rfl, alike, refused⟩ :=
    trimmed_does (s := s) (t := t) ⟨rfl, rfl, rfl, rfl, rfl⟩ answers
  let s₁ : RustTime.image.HostState := { s with next_payload_seq := seq, sourced_packets := sourced, tx_ready_pending := wake }
  have hears : Reception net s s₁ := .same rfl rfl rfl
  have made : ∀ q ∈ out, Made x a e.descriptor s s₁ q.1 := by
    intro q is
    cases is
    obtain ⟨nack, eq, id, counter⟩ := refused
    exact ⟨by rw [id, nodes, own], counter, by rw [eq]; rfl, by rw [eq]; rfl, by rw [eq]⟩
  have fitting : ∀ q ∈ out, fits (factsOf q.1) := by
    intro q is
    cases is
    obtain ⟨nack, eq, _⟩ := refused
    have others' : (others x)[n.state_slot.val]? = some ⟨s.roce_selective,
        (indices x.hosts)[n.state_slot.val]?.map fun i => i.index.generators_by_flow, receiversOf s, s.stages.val,
        (indices x.hosts)[n.state_slot.val]?.map fun i => i.index.stage_views,
        (indices x.hosts)[n.state_slot.val]?.map fun i => i.index.receivers_by_flow, s.next_payload_seq.val,
        waitingOf s.pfc, turnsOf s.generators.val.length s.pfc, scores s.tcp_receivers⟩ := by
      unfold others; rw [List.getElem?_mapIdx, T.host]; rfl
    have cause := (run.fits there a.payload.val u (identity_of stored)).imp_right (sized _).1
    have noEdge : ∀ k, edgeOf q.1 = some k → False := by intro k is; rw [eq] at is; cases is
    refine (sized _).2 (Edges.fits_forward_reply (base := q.1.size_bytes) still others' cause data (by rw [eq]; rfl)
      (by rw [Facts.original_flow, eq]; rfl) (fun is => by rw [eq] at is; cases is) ?_ (.base _) (fun k is => (noEdge k is).elim) fun k is => (noEdge k is).elim)
    refine List.mem_append_right _ ?_
    obtain ⟨r0, there', called⟩ := position_flow chosen.1
    obtain rfl : r0 = r := Option.some.inj (there'.symm.trans chosen.2)
    have called : r0.flow = e.descriptor.flow := Result.ok_injective called
    simp only [has, recorded, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨r0, List.mem_of_getElem? chosen.2, Prod.ext (by rw [eq]; exact called) (by rw [eq])⟩
  obtain ⟨s', row', F, sends, timers⟩ : ∃ s', s' = { s₁ with queue := s'.queue, next_origin_seq := s'.next_origin_seq } ∧
      Answering x shown n.state_slot.val a s s' (out.map (·.1)) (wakes a out) ∧
      Sends a s.next_origin_seq s'.next_origin_seq blank children out ∧ shown.superseded_timers = x.superseded_timers := by
    cases out with
    | none =>
      obtain ⟨rfl, rfl⟩ := sent
      exact ⟨s₁, rfl, T.silent real.whole named (by change _ ≤ seq.val; rw [show seq = _ from refused]) ⟨rfl, rfl, rfl, rfl⟩, rfl, T.timers⟩
    | some q =>
      obtain ⟨reply, ready⟩ := q
      obtain ⟨echoed, read, sent⟩ := sent
      exact sent_answer returns still.image.symm sync live.1 mem owner kindN own call real.whole T sent named (made _ rfl)
        (echoed_back still.choosing read named (fun _ => ⟨e, stored, rfl, by rw [cut]; rfl⟩) (made _ rfl).flow) ⟨rfl, rfl, rfl, rfl⟩
  refine replying (SPRAY := SPRAY) (ends := some .Trimmed) (hops := none) (blocks := none) (echoes := false) owned ids distinct listed returns
    run given buf held rest' sync wf live mem owner rfl role ran' F empty sends other target (own ▸ here)
    (by rw [row']; exact .same rfl rfl rfl) (by rw [row']; rfl) (by rw [row']; rfl) timers
    (fun q is => ⟨(made q is).id, by rw [row']; exact (made q is).counter, (made q is).mark, (made q is).kind, (made q is).flow⟩)
    (sent.steered listed run begin'.sprayer there live.1 call real.whole T
      (fun _ => ⟨e, stored, rfl, by rw [cut]; rfl⟩) F named (fun q is => ⟨(made q is).flow, (made q is).kind⟩) (.inl rfl))
    fitting ?_ (views := by rw [row']; exact .still rfl rfl) (trimmed := fun e' stored' => by
      obtain rfl := Option.some.inj (stored.symm.trans stored')
      exact ⟨fun _ => marked, fun _ => rfl⟩)
    (logged := by
      have := sent.logged (ends := some .Trimmed) (T.whole.trans real.whole) T.store ⟨e, stored, booked⟩
      exact this)
  intro input
  refine includes ⟨e.descriptor, header, count, s.in_service, out, _, (brought run there live.1 call stored).1, cut, nodes, rfl,
    by rw [own] at alike; exact alike, ?_, rfl⟩
  rw [row']; rfl

end DispatchProof.HostArm
