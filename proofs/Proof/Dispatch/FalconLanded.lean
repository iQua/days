import Proof.Dispatch.FalconReceive
import Proof.Dispatch.StageReceive

/-! # A Falcon packet advances the stages of its receiving host -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open Sizes

private theorem falcon_parts {x : Rust} {node : image.NodeDescriptor} {v : scalar.HostView} {index : stage_index.HostStageIndex}
    {back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (run : scalar.TransitionState.host_parts_mut x node = ok (.Ok (v, index), back)) :
    ∃ s i, (states x.hosts)[node.state_slot.val]? = some s ∧ (indices x.hosts)[node.state_slot.val]? = some i ∧
      index = i.index ∧ v.generators = lentSenders s.generators ∧ v.stages = lentStages s.stages ∧
      v.swift_receivers = s.swift_receivers ∧ v.received_packets = s.received_packets ∧
      v.next_payload_seq = s.next_payload_seq ∧ v.sourced_packets = s.sourced_packets ∧
      v.in_service = s.in_service ∧ v.tx_ready_pending = s.tx_ready_pending ∧
      ∀ stages index' wake next sourced total ends, ∃ hs, back (.Ok ({ v with
          generators := lentSenders s.generators, stages := stages
          tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced
          received_packets := total, swift_receivers := ends }, index')) = { x with hosts := hs } ∧
        layout hs = relaid x.hosts node.state_slot.val (some { i with index := index' }) ∧
        states hs = (states x.hosts).set node.state_slot.val { s with
            tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced
            received_packets := total, swift_receivers := ends, stages := keptStages stages } := by
  unfold scalar.TransitionState.host_parts_mut at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  obtain ⟨put, lend, puts⟩ := rows_lent s.tcp_receivers
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry, lend] at run
  cases same run
  exact ⟨s, i, at' ▸ E.state, at' ▸ E.index, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ _ _ _ _ _ => ⟨_, rfl, Prod.ext (at' ▸ E.indexed _ _) (E.formed _ _), (at' ▸ E.stored _ _).trans (by simp only [puts, rerowed_self]; rfl)⟩⟩

variable {S : Bool} {x u w : Rust} {n : image.NodeDescriptor} {a : Raw} {p : image.PacketDescriptor}
  {h : falcon.FalconDataHeader} {label : Option U32} {ack : Option Ack} {causes : scalar.PendingCauses}

theorem falcon_landed (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (step : scalar.host.falcon.TransitionState.falcon_receive x n a p h label noCauses = ok (.Ok ack, u, causes))
    (end' : scalar.host.TransitionState.deliver S u n.id a p .Delivered = ok (.Ok (), w)) :
    ∃ (t : image.HostState), ∃ i r arrival r' ends, ∃ (counted : U64), ∃ start size stages index next sourced wake,
      (indices x.hosts)[n.state_slot.val]? = some i ∧
      falcon.on_data r a.key.time_ns p.size_bytes h (label.getD 0#u32) = ok (.Ok arrival, r') ∧
      PutRx p.flow r r' t.swift_receivers ends ∧ counted.val = t.received_packets.val + 1 ∧
      MovedBy r r' h start size ∧
      scalar.record_inbound_progress (lentSenders t.generators) (lentStages t.stages) i.index p.flow
        (.Segment start p.size_bytes size) n.id noCauses = ok (.Ok (), lentSenders t.generators, stages, index, causes) ∧
      IssuesAck n.id x.image.nodes.val.length p.flow t.in_service.isSome t.tx_ready_pending
        t.next_payload_seq t.sourced_packets (label.getD 0#u32) arrival.reply next sourced wake ack ∧
      Taken x w n.state_slot.val p t { t with
        stages := keptStages stages, swift_receivers := ends,
        received_packets := counted, next_payload_seq := next, sourced_packets := sourced, tx_ready_pending := wake }
        (some { i with index := index }) ∧ Completion.Wrote [.arrived p a.key .Delivered] x w := by
  obtain ⟨hv, old, back, r, arrived, r', ends, total, start, size, gs, ss, idx, next, sourced, wake,
    look, receive, put, counted, moved, counts, issue, rfl⟩ := falcon_received step
  obtain ⟨t, i, host, slot, rfl, gens, stages, rs, packets, seq, source, busy, pending, write⟩ := falcon_parts whole look
  rw [rs] at put
  rw [packets] at counted
  rw [busy, pending, seq, source] at issue
  rw [gens, stages] at counts
  obtain ⟨rfl, -, -, -⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) counts
  obtain ⟨hs, eq, layout, state⟩ := write ss idx wake next sourced total ends
  rw [eq] at end'
  refine ⟨t, i, r, arrived, r', ends, total, start, size, ss, idx, next, sourced, wake, slot, receive, put,
    counted, moved, counts, issue, ?_, ?_⟩
  · exact quiet store (.inl rfl) host ⟨hs, x.spray, x.mechanism_transitions, rfl⟩ layout state (.of rfl rfl) end'
  · exact (HostReply.delivered_wrote (x := { x with hosts := hs }) store (.inl rfl) end').frame rfl rfl

end DispatchProof.HostArm
