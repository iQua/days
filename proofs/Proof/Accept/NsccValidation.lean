import Proof.Accept.Checked
import Proof.Accept.NsccStart
import Proof.Accept.NsccPackets
import Proof.Dispatch.OnSpec.NsccHear

/-! # An NSCC sender and its receiver in an accepted image

Identify the sender by its host and generator index. The validator supplies
the remaining rows, the configuration and the bounds for the whole run.
For an unsent pair it also supplies the starting state of both endpoints. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime RustTime.roce_selective DaysExecutor DispatchSpec
open Start (Image Packet)
open HostArm (recordFor controlFor receivedFor selectiveOn)
open OnSpec.Nscc (Pair Book CanStart Sender Peer Watched)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

/-- An actual generator with NSCC. The caller need not provide the receiver
    or either of the sender's records. -/
structure NsccSource (im : Image) where
  node : image.NodeDescriptor
  host : image.HostState
  index : Nat
  generator : image.FlowGeneratorState
  roce : image.RoceGenerator
  member : node ∈ im.nodes.val
  role : node.kind = .Host
  slot : im.host_states.val[node.state_slot.val]? = some host
  atIndex : host.generators.val[index]? = some generator
  kind : generator.kind = .Roce roce
  mode : roce.congestion_control = .Nscc

namespace NsccSource

variable {e : NsccSource im} {s : RoceSelectiveSenderState} {n : nscc.NsccSender}

/-- The protocol parameters and the position used at each cut. -/
def pair (e : NsccSource im) (s : RoceSelectiveSenderState) (n : nscc.NsccSender) : Pair :=
  ⟨DispatchProof.descriptor e.node, e.index, e.generator.flow, conf e.roce s, configOf n.config⟩

/-- The first record is empty, including for a stage that starts later. -/
def first (e : NsccSource im) (s : RoceSelectiveSenderState) (n : nscc.NsccSender) : Book :=
  if gated (stageAt e.host.stages.val e.index) then .sleeping
  else .active [] 0 0 (OnSpec.Nscc.firstSender e.generator e.roce s n)

theorem first_empty : (e.first s n).copies = [] := by unfold first; split <;> rfl

/-- These are the actual rows of the flow in the source host. -/
structure Found (e : NsccSource im) (s : RoceSelectiveSenderState) (n : nscc.NsccSender) : Prop where
  record : recordFor e.host.roce_selective e.generator.flow = some s
  control : controlFor e.host.roce_selective e.generator.flow = some n

theorem Found.enabled (rows : e.Found s n) : selectiveOn im = true := by
  refine List.any_eq_true.mpr ⟨e.host, List.mem_of_getElem? e.slot, ?_⟩
  have read := rows.control
  cases has : e.host.roce_selective with
  | none => rw [has] at read; cases read
  | some => rfl

/-- The peer used by validation is also the one that the receiving host
    finds by binary search. Both indices belong to the same ordered table. -/
theorem peer_once (a : Accepted HPCC SPRAY SWIFT TRIM im last)
    {h k : image.HostState} (mh : h ∈ im.host_states.val) (mk : k ∈ im.host_states.val)
    {f : event.FlowId} {p q : RoceSelectiveReceiverState} (peer : ReceiverAt h f p)
    {table : HostSelectiveRoceState} (has : k.roce_selective = some table) {j : Usize}
    (sel : HostArm.Selects table f j q) : h = k ∧ p = q := by
  obtain ⟨t, at', mem, flow⟩ := peer
  obtain ⟨i, here⟩ := List.getElem?_of_mem mem
  let rows (t : HostSelectiveRoceState) := (validate.senders.GeneratorTransport.Roce, t.receivers.val.map fun r => (r.flow, r.ack_size_bytes))
  have read {h : image.HostState} {t} (eq : h.roce_selective = some t) : (answering h)[1]? = some (rows t) := by
    simp [answering, HostArm.recorded, eq, rows]
  have first : (rows t).2[i]? = some (p.flow, p.ack_size_bytes) := by simp [rows, here]
  have second : (rows table).2[j.val]? = some (q.flow, q.ack_size_bytes) := by simp [rows, sel.2]
  obtain ⟨rfl, rfl⟩ := a.hears.location a.hosts a.nodup mh mk (read at') (read has) first second
    (flow.trans (OnSpec.Nscc.selected_flow sel).symm)
  cases at'.symm.trans has
  exact ⟨rfl, Option.some.inj (here.symm.trans sel.2)⟩

/-- The initial facts before the first call, in a run starting with no sends of this pair. -/
structure Fresh (e : NsccSource im) (s : RoceSelectiveSenderState) (n : nscc.NsccSender) : Prop where
  sender : ∀ m, Sender (e.pair s n) im.stop_time_ns.val m (e.first s n) e.host.roce_selective e.host.generators.val e.host.stages.val
  peer : ∀ h ∈ im.host_states.val, Peer (e.pair s n) [] h.roce_selective
  quiet : ∀ q ∈ im.initial_packets.val, q.flow = e.generator.flow → ¬ Watched q.kind

end NsccSource

end DispatchProof.Accept
