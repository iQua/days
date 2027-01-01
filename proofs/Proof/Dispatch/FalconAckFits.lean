import Proof.Dispatch.FalconAckOps

/-! # Why the reverse route applies to a coalesced ACK

An ACK can answer data from before the first image. In particular the
sender might have finished, with no data still in transit at the cut. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

def AckSource (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  (∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val,
    g.flow = flow ∧ Edges.Answerable net g ∧ (fixedOf g).2.isFalcon = true) ∨
  ∃ p ∈ net.initial_packets.val, p.flow = flow ∧ forward p.kind = true ∧ falconPacket p.kind = true

def AckOrigin (net : image.SimulationImage) (id : Nat) (flow : event.FlowId) (r : falcon.FalconReceiver) : Prop :=
  (∃ f, flowOf net flow = some f ∧ f.target.val = id) ∧
  (∀ d ∈ r.ack_due_ns, d.val ≤ net.stop_time_ns.val → AckSource net flow)

def AckSupport (model : SimulationImage (family (Role Kept))) (net : image.SimulationImage)
    (before : MachineState (family (Role Kept))) : Prop :=
  ∀ (id slot : Nat), let n : NodeDescriptor := ⟨id, .host, slot⟩
    n ∈ model.nodes → ∀ f r, FalconProof.receiverAt (before.localState n).privateState.rest.state.swift_receivers f = some r →
      AckOrigin net id f r

theorem ReverseAck.plain {d : image.PacketDescriptor} (ack : ReverseAck d.kind) :
    dated d.kind = false ∧ edgeOf d = none ∧ nsccAck true d.kind = false := by
  rcases ack with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> rw [show edgeOf d = none by simp [edgeOf, k], k] <;> exact ⟨rfl, rfl, rfl⟩

variable {x : Rust} {net : image.SimulationImage} {h : image.HostState} {slot : Nat} {flow : event.FlowId}
  {r r' : falcon.FalconReceiver} {ends : Option image.SwiftHostReceivers}
  {node : event.NodeId} {nodes : Nat} {next next' : U64} {ready : Bool} {q : Ack}

theorem PutRx.size {bytes : U64} (put : PutRx flow r r' h.swift_receivers ends) (size : (flow, bytes) ∈ falconReplies flow) :
    (flow, bytes) ∈ Edges.replies (receiversOf h) h.roce_selective := by
  obtain ⟨l, t, before, _⟩ := put.place
  refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), ?_⟩)
  exact List.mem_flatMap.mpr ⟨(flow, r), by change (flow, r) ∈ falconReceivers _; rw [before]; simp, size⟩

theorem AckFields.fits (f : AckFields node nodes flow next next' ready q)
    (still : Still net x) (host : (states x.hosts)[slot]? = some h)
    (put : PutRx flow r r' h.swift_receivers ends) (cause : AckSource net flow) :
    Edges.Fits net (factsOf q.packet) := by
  have others' : (others x)[slot]? = some ⟨h.roce_selective, (indices x.hosts)[slot]?.map fun i => i.index.generators_by_flow,
      receiversOf h, h.stages.val, (indices x.hosts)[slot]?.map fun i => i.index.stage_views,
      (indices x.hosts)[slot]?.map fun i => i.index.receivers_by_flow, h.next_payload_seq.val,
      waitingOf h.pfc, turnsOf h.generators.val.length h.pfc, scores h.tcp_receivers⟩ := by
    unfold others; rw [List.getElem?_mapIdx, host]; rfl
  obtain ⟨s, mem, row⟩ := Edges.receiver still others' (put.size f.size)
  obtain ⟨dated', edge, nscc⟩ := f.replies.plain
  obtain ⟨kind, tag, _⟩ := f.replies.fields
  simp only [Edges.Fits, Edges.FitsBy, factsOf, kind, dated', f.sent, edge, nscc, tag]
  exact ⟨by simp, nofun, cause, ⟨s, mem, _, row, .base _⟩, by simp, nofun⟩

theorem held_deadline {now : U64} {b : falcon.FalconReply}
    (step : falcon.on_ack_timer r now = ok (some b, r')) : ∃ d ∈ r.ack_due_ns, d.val ≤ now.val := by
  unfold falcon.on_ack_timer at step
  cases has : r.ack_due_ns with
  | none => rw [has] at step; cases same step
  | some d =>
    rw [has] at step
    try dsimp only at step
    split at step
    · exact ⟨d, rfl, ‹d ≤ now›⟩
    · cases same step

theorem IssuesAck.cause {label : U32} {reply : Option falcon.FalconReply} {src src' : U64} {busy pending wake : Bool}
    {ack : Option Ack} {now : U64} (issued : IssuesAck node nodes flow busy pending next src label reply next' src' wake ack)
    (step : falcon.on_ack_timer r now = ok (reply, r')) (time : now.val ≤ net.stop_time_ns.val)
    (origin : AckOrigin net node.val flow r) (some' : q ∈ ack) : AckSource net flow := by
  cases reply with
  | none =>
    obtain ⟨_, _, _, rfl⟩ := issued
    cases some'
  | some b =>
    obtain ⟨d, due, le⟩ := held_deadline step
    exact origin.2 _ due (le.trans time)

end DispatchProof.HostArm
