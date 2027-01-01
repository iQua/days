import Proof.Dispatch.OnSpec.PfcDirect
import Proof.Dispatch.OnSpec.PfcRoute
import Proof.Dispatch.OnSpec.PfcServed
import Proof.Dispatch.OnSpec.PfcComplete

/-! # The inputs and outputs of the switch specification

Each constructor fixes both sides of the step from the corresponding
call. Data uses the live incoming prefix and the actual decision, even
when it drops. Only the two service children carry a separate ECN bit.
The optional control prefix, including its descriptor, is unchanged. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Site Input Output State)
open RailSpec (Node)

variable {H M A Y : Type}

/-- The decision is made in the state before the gate. It determines
    the destination, the outgoing cable and the incoming monitor. -/
def Routed (r : Setting H M A Y) (plan : spray.SprayImage) (x y : Rust)
    (node : image.NodeDescriptor) (a : Raw) (q : image.SwitchQueueState)
    (d : image.PacketDescriptor) (dst : AdaptiveSpec.Target) (n : Node) : Prop :=
  ∃ w f rt st leaf old value u z k l,
    scalar.adaptive.TransitionState.adaptive_choice x node a.payload = ok (.Ok (), w) ∧
    memories y = memories w ∧ Start.entryOf plan d.flow = some f ∧ usesPaths f = true ∧
    q.egress_link = some l ∧
    let pick := arrival x node plan rt st d f leaf
    dst = target pick ∧ Delivery r.net pick w d old value u z k l n

/-- The handler supplies the queue's answer, including the insertion
    position, or a choice among the unpaused physical copies. -/
inductive Firing (r : Setting H M A Y) (plan : spray.SprayImage) (x y : Rust)
    (node : image.NodeDescriptor) (a : Raw) (s : View) (seq : U64)
    (res : TransitionResult Rows .switch) (j : Nat) (q : image.SwitchQueueState) :
    Input → Output → Prop
  | data {d f link time dst src n b act wake sent}
      (remote : a.kind = .RemoteArrival)
      (copy : r.values.content a.payload.val a.target.val = some (time, d))
      (data : d.kind.is_control_frame = ok false)
      (route : Routed r plan x y node a q d dst n)
      (ingress : Ingress (HostArm.pathsOf r.values.chosen) (localAt s j) a q d f link)
      (source : (siteOf r plan a.target.val node.state_slot.val).into src = link.val)
      (call : Received r s a seq res j b)
      (keep : b.place.isSome = QueueSpec.kept act)
      (marked : b.mark = decide (act = .mark))
      (prefixSent : Emitted r.net a seq res.children sent) :
      Firing r plan x y node a s seq res j q
        (.arrival (project r.c.marks a) src dst (arrivalPacket q d) d.flow.val
          (PfcControl.Admission.packetClass f d.kind)
          (draw (siteOf r plan a.target.val node.state_slot.val) s a) (b.place.getD 0))
        ⟨n, some (.arrived n act wake), sent, res.children⟩
  | control {header b n}
      (remote : a.kind = .RemoteArrival)
      (command : headerOf (r.values.content a.payload.val a.target.val) = some header)
      (call : Received r s a seq res j b)
      (untouched : memories y = memories x) :
      Firing r plan x y node a s seq res j q
        (.control (frameAt a header)) ⟨n, none, none, res.children⟩
  | complete {n token raise}
      (done : a.kind = .TxComplete)
      (call : Finished (localAt s j) (localAt res.nextState j) a seq res.children token raise) :
      Firing r plan x y node a s seq res j q
        (.complete (project r.c.marks a) n) ⟨n, some (.completed n raise), none, res.children⟩
  | idle {n}
      (ready : a.kind = .TxReady)
      (call : Spent (HostArm.pathsOf r.values.chosen) (localAt s j) (localAt res.nextState j) res.children) :
      Firing r plan x y node a s seq res j q
        (.ready (project r.c.marks a) n none) ⟨n, some (.started n none), none, res.children⟩
  | serve {n b sent es}
      (ready : a.kind = .TxReady)
      (call : Launched r s.privateState.rest.queues j (localAt s j) (localAt res.nextState j)
        a seq res.children b)
      (marks : carry b.service.marked sent es = res.children)
      (prefixSent : Emitted r.net a seq res.children sent) :
      Firing r plan x y node a s seq res j q
        (.ready (project r.c.marks a) n (some (b.item (HostArm.pathsOf r.values.chosen) (localAt s j) q)))
        ⟨n, some (.started n (some (b.base (localAt s j) q))), sent, es⟩

end DispatchProof.OnSpec.Adaptive.Pause
