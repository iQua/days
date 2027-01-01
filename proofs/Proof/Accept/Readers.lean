import Proof.Dispatch.SprayPaths
import Proof.Dispatch.Start
import Proof.Falcon.Ends

/-! # What the callbacks of the validator read from the image

Some extracted checks take a closure of their caller in `validate.rs`. The closures are not extracted. Each
definition here says what one of them reads. A definition has no more than the closure's lookup, and it is
reviewed against the Rust that its comment names. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (settledPath Image Packet)

/-- A closure that reads and never writes. -/
def reads {T A : Type} (f : T → A) : core.ops.function.Fn Unit T A :=
  ⟨⟨⟨fun _ q => ok (f q)⟩, fun s q => ok (f q, s)⟩, fun _ q => ok (f q)⟩

/-- A closure that reads and can fail. -/
def reader {T A : Type} (f : T → Result A) : core.ops.function.Fn Unit T A :=
  ⟨⟨⟨fun _ q => f q⟩, fun s q => do let a ← f q; ok (a, s)⟩, fun _ q => f q⟩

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

/-- `falcon_receiver` follows the target descriptor to its host and reads the table by flow number. -/
def falconReceiver (im : Image) (f : image.FlowDescriptor) : Option falcon.FalconReceiver := do
  let d ← im.nodes.val[f.target.val]?
  let s ← im.host_states.val[d.state_slot.val]?
  FalconProof.receiverAt s.swift_receivers f.id

/-- `owned` in `validate_packets_and_derive_delays`: the packet is the token of its queue pair or receiver. -/
def ownToken (im : Image) (x : Packet × image.FlowDescriptor) : Bool :=
  let sender : Option image.FlowGeneratorKind := (senderOf im x.2.id).map (·.1.kind)
  match x.1.kind with
  | .RocePacingTimer => match sender with | some (.Roce r) => decide (r.pacing_timer_payload = x.1.id) | _ => false
  | .SwiftPacingTimer => match sender with | some (.Swift r) => decide (r.pacing_timer_payload = x.1.id) | _ => false
  | .HpccPacingTimer => match sender with | some (.Hpcc r) => decide (r.pacing_timer_payload = x.1.id) | _ => false
  | .FalconPacingTimer => match sender with | some (.Falcon h) => decide (h.pacing_timer_payload = x.1.id) | _ => false
  | .FalconAckTimer => (falconReceiver im x.2).any fun r => decide (r.ack_timer_payload = x.1.id)
  | .SwiftDrainTimer => (im.host_states.val.flatMap fun h => (HostArm.receiversOf h).swift).any fun r =>
      decide (r.flow = x.2.id) && decide (r.drain_timer_payload = x.1.id)
  | .TcpPacingTimer => match (im.bbr_sender x.2.id).match with | .ok (some r) => decide (r.token = x.1.id) | _ => false
  | _ => false

/-- The owner of a token of departure events is the BBR row of its flow. -/
theorem ownToken_bbr {im : Image} {q : Packet} {f : image.FlowDescriptor} (kind : q.kind = .TcpPacingTimer) (owns : ownToken im (q, f) = true) :
    ∃ row, im.bbr_sender f.id = ok (some row) ∧ row.token = q.id := by
  unfold ownToken at owns
  simp only [kind] at owns
  cases run : im.bbr_sender f.id with
  | ret o =>
    simp only [run, Result.match.ok] at owns
    cases o with
    | none => cases owns
    | some row => exact ⟨row, rfl, of_decide_eq_true owns⟩
  | div => simp [run] at owns
  | vis e k => simp [run] at owns

/-- `way` in `validate_packets_and_derive_delays`: a sprayed packet takes the path of its choice, and any path of its flow
    before it has one. `hops` is the closure for the hops of a flow. -/
def wayOf {P : Type} (im : Image) (hops : core.ops.function.Fn P (image.FlowDescriptor × Bool) (alloc.vec.Vec (event.LinkId × event.NodeId))) (p : P) :
    core.ops.function.Fn Unit (Packet × image.FlowDescriptor) validate.packets.Way :=
  reader fun x => match settledPath im x.1.id with
    | some path => ok (.Chosen path)
    | none => if HostArm.sprays im x.1 then do let all ← hops.call p (x.2, !HostArm.forward x.1.kind); ok (.Any all) else ok .Fixed

/-- `roce_feedback_max_bytes`: the size of the replies of the receiver of a flow. -/
def replyBytes (im : Image) (f : image.FlowDescriptor) : U64 :=
  let all := im.host_states.val
  let rows := (all.flatMap fun h => (HostArm.receiversOf h).roce.map fun r => (r.flow, r.ack_size_bytes)) ++
    (all.flatMap fun h => ((HostArm.recorded h.roce_selective).map (·.2)).getD []) ++
    all.flatMap fun h => (HostArm.receiversOf h).swift.map fun r => (r.flow, r.ack_size_bytes)
  ((rows.find? fun r => decide (r.1 = f.id)).map (·.2)).getD
    (if (falconReceiver im f).isSome then 134#u64 else 0#u64)

/-- The last test passed to `packets::senders` includes an ACK still owed by a receiver. -/
def hasData (im : Image) (flow : event.FlowId) : Bool :=
  (im.initial_packets.val.any fun q => decide (q.flow = flow) && HostArm.forward q.kind) ||
    ((HostArm.flowOf im flow).bind (falconReceiver im)).any (·.ack_due_ns.isSome)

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

end DispatchProof.Accept
