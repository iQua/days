import Proof.Dispatch.SwiftComplete

/-! # What the callbacks of the validator read from the image

Some extracted checks take a closure of their caller in `validate.rs`. The closures are not extracted. Each
definition here says what one of them reads. A definition has no more than the closure's lookup, and it is
reviewed against the Rust that its comment names. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (imagePath Image Packet)

/-- A closure that reads and never writes. -/
def reads {T A : Type} (f : T → A) : core.ops.function.Fn Unit T A :=
  ⟨⟨⟨fun _ q => ok (f q)⟩, fun s q => ok (f q, s)⟩, fun _ q => ok (f q)⟩

/-- The same closure, for a check that asks for one that may write. -/
def reads' {T A : Type} (f : T → A) : core.ops.function.FnMut Unit T A := (reads f).FnMutInst

/-- `HostState::stage`: the senders of a host, each with its stage. -/
def staged (h : image.HostState) : List (image.FlowGeneratorState × Option image.CollectiveStage) :=
  h.generators.val.mapIdx fun i g => (g, (h.stages.val[i]?).join)

/-- `FlowIndex::generator_for_flow`. -/
def senderOf (im : Image) (flow : event.FlowId) : Option (image.FlowGeneratorState × Option image.CollectiveStage) :=
  (im.host_states.val.flatMap staged).find? fun p => decide (p.1.flow = flow)

/-- `is_compute_generator`. -/
def computes (p : image.FlowGeneratorState × Option image.CollectiveStage) : Bool :=
  p.2.any fun r => match r.role with | .Compute _ => true | .Collective _ => false

/-- `is_notify_generator`. -/
def notifies (p : image.FlowGeneratorState × Option image.CollectiveStage) : Bool :=
  (match p.1.kind with | .Constant _ => true | _ => false) &&
    p.2.any fun r => match r.role with | .Compute _ => false | .Collective _ => true

/-- `compute` in `validate_packets_and_derive_delays`: a compute stage owns the packet. -/
def token (im : Image) (q : Packet) : Bool := (senderOf im q.flow).any computes

/-- `carrier` in `validate_flows`. -/
def carrier (im : Image) (f : image.FlowDescriptor) : validate.flows.Carrier :=
  if (senderOf im f.id).any computes then .Timer else if (senderOf im f.id).any notifies then .Lane else .Routes

/-- `is_notify_flow`: the flow has a lane of its own. -/
def marked (im : Image) (f : image.FlowDescriptor) : Bool := (senderOf im f.id).any notifies

/-- `owned` in `validate_packets_and_derive_delays`: the packet is the token of its queue pair or receiver. -/
def ownToken (im : Image) (x : Packet × image.FlowDescriptor) : Bool :=
  let sender : Option image.FlowGeneratorKind := (senderOf im x.2.id).map (·.1.kind)
  match x.1.kind with
  | .RocePacingTimer => match sender with | some (.Roce r) => decide (r.pacing_timer_payload = x.1.id) | _ => false
  | .SwiftPacingTimer => match sender with | some (.Swift r) => decide (r.pacing_timer_payload = x.1.id) | _ => false
  | .HpccPacingTimer => match sender with | some (.Hpcc r) => decide (r.pacing_timer_payload = x.1.id) | _ => false
  | .SwiftDrainTimer => (im.host_states.val.flatMap fun h => (HostArm.receiversOf h).swift).any fun r =>
      decide (r.flow = x.2.id) && decide (r.drain_timer_payload = x.1.id)
  | _ => false

/-- `initial_live_payloads`: an event or a queue names the packet. -/
def held (im : Image) (p : event.PayloadId) : Bool :=
  (im.initial_events.val.any fun e => decide (e.kind ≠ .RetransmissionTimeout) && decide (e.payload = p)) ||
  (im.host_states.val.any fun h => decide (p ∈ h.queue.contents) || decide (h.in_service = some p)) ||
  im.switch_states.val.any fun s => s.queues.val.any fun q => decide (p ∈ q.queue.contents) || decide (q.in_service = some p)

/-- `live_sprayed_data_path`. -/
def sprayedPath (im : Image) (q : Packet) : Option spray.DecodedPath := imagePath im q.id

/-- `roce_feedback_max_bytes`: the size of the replies of the receiver of a flow. -/
def replyBytes (im : Image) (f : image.FlowDescriptor) : U64 :=
  let all := im.host_states.val
  let rows := (all.flatMap fun h => (HostArm.receiversOf h).roce.map fun r => (r.flow, r.ack_size_bytes)) ++
    (all.flatMap fun h => ((HostArm.recorded h.roce_selective).map (·.2)).getD []) ++
    all.flatMap fun h => (HostArm.receiversOf h).swift.map fun r => (r.flow, r.ack_size_bytes)
  ((rows.find? fun r => decide (r.1 = f.id)).map (·.2)).getD 0#u64

/-- `resident_data`: the image has data of the flow. -/
def hasData (im : Image) (flow : event.FlowId) : Bool :=
  im.initial_packets.val.any fun q => decide (q.flow = flow) && HostArm.forward q.kind

theorem staged_generators (h : image.HostState) : (staged h).map (·.1) = h.generators.val := by
  simp [staged, List.mapIdx_eq_zipIdx_map, List.map_map, Function.comp_def]

/-- The flow of a found sender. -/
theorem sender_found {im : Image} {flow : event.FlowId} {p : image.FlowGeneratorState × Option image.CollectiveStage}
    (is : senderOf im flow = some p) : ∃ h ∈ im.host_states.val, ∃ g ∈ h.generators.val, g = p.1 ∧ g.flow = flow := by
  obtain ⟨h, host, mem⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some is)
  exact ⟨h, host, p.1, staged_generators h ▸ List.mem_map_of_mem mem, rfl, by simpa using List.find?_some is⟩

theorem token_sent {im : Image} {q : Packet} (is : token im q = true) :
    ∃ t ∈ im.host_states.val, ∃ g ∈ t.generators.val, g.flow = q.flow := by
  obtain ⟨p, found, _⟩ := Option.any_eq_true _ _ |>.mp is
  obtain ⟨h, host, g, mem, _, flow⟩ := sender_found found
  exact ⟨h, host, g, mem, flow⟩

/-- `for_each_forward_hop`: each link that data of the flow can take, with the LP that it leads to. A sprayed flow can
    take each path of its pair in the fabric. -/
def forwardHops (im : Image) (f : image.FlowDescriptor) : List (event.LinkId × event.NodeId) :=
  let next (hop : event.LinkId × Option event.LinkId) := (hop.1, (hop.2.bind fun id => im.links.val[id.val]?).elim f.target (·.source))
  let sprayed := do
    let plan ← im.spray
    let entry ← Start.entryOf plan f.id
    if entry.routed then
      match (spray.collect_pair_forward_hops plan.fabric (UScalar.cast .Usize entry.src_slot) (UScalar.cast .Usize entry.dst_slot)
          (alloc.vec.Vec.new _)).match with
      | .ok (true, hops) => some hops.val
      | _ => none
    else none
  (sprayed.getD (f.route.val.mapIdx fun i l => (l, f.route.val[i + 1]?))).map next

end DispatchProof.Accept
