import Proof.Adaptive.PathSpec
import Proof.PacketStore.Store

/-! # The queue that a switch sees at the instant of a comparison -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result RustTime
open StoreProof (StoreInv payloadOf storeMap)
open RailSpec (Node)

abbrev State := scalar.TransitionState
abbrev Queues := alloc.vec.Vec image.SwitchQueueState

def Serving (qs : Queues) (id : event.PayloadId) : Prop :=
  ∃ q ∈ qs.val, q.in_service = some id

/-- A pending transmission begun before a cut and possibly one begun after
it. The latter leaves the switch that shortened the packet. A packet
cannot visit a node twice. The list of senders is a history witness, not
the output of the search for an occupied queue. -/
structure Overlap (link : image.LinkDescriptor) (r : scalar.ResidentPacket)
    (qs : Queues) (id : event.PayloadId) (bytes : Nat) (up cut : event.NodeId)
    (more : List event.NodeId) : Prop where
  distinct : up ≠ cut
  count : r.transmitters.val = 1 + more.length
  sends : more = [] ∨ more = [cut]
  target : Serving qs id ↔ link.target ∈ up :: more
  position :
    (link.source = up ∧ link.target = cut ∧ bytes = r.before_trim.val) ∨
    (link.source = cut ∧ more = [cut] ∧ link.target ≠ up ∧ link.target ≠ cut ∧
      bytes = r.descriptor.size_bytes.val)

/-- Size from the start of this service. The downstream tables are only
needed when an old descriptor is still pending in a shared packet store. -/
def Launched (x : State) (l : event.LinkId) (id : event.PayloadId) (bytes : Nat) : Prop :=
  ∃ r, storeMap payloadOf x.packets id.val = some r ∧
    ((r.before_trim = 0#u32 ∧ bytes = r.descriptor.size_bytes.val) ∨
      (r.before_trim ≠ 0#u32 ∧
        ∃ link node ss up cut more,
          x.image.links.val[(UScalar.cast .Usize l).val]? = some link ∧
          x.image.nodes.val[(UScalar.cast .Usize link.target).val]? = some node ∧
          x.switch_states.val[node.state_slot.val]? = some ss ∧
          Overlap link r ss.queues id bytes up cut more))

def SentClaim : Prop :=
  ∀ {x : State} {l id bytes}, StoreInv payloadOf x.packets → Launched x l id bytes →
    ∃ n, scalar.adaptive.TransitionState.sent_bytes x (some l) id = ok (.Ok n) ∧ n.val = bytes

/-- A physical queue may contain several scheduling classes. This relation
keeps each payload and its actual resident size, independent of order. -/
def Waiting (x : State) (ids : List event.PayloadId) (ps : List QueueSpec.Packet) : Prop :=
  List.Forall₂ (fun id p => p.payload = id.val ∧
    ∃ r, storeMap payloadOf x.packets id.val = some r ∧ p.bytes = r.descriptor.size_bytes.val) ids ps

def highQueue (q : image.SwitchQueueState) : Option trim.TrimQueueState :=
  match q.pfc with
  | some (.Trim port) => some port
  | some (.Sack port) => port.trim
  | _ => none

def High (x : State) (q : image.SwitchQueueState) (ps : List QueueSpec.Packet) : Prop :=
  match highQueue q with
  | none => ps = []
  | some t => Waiting x t.high.contents ps ∧ t.high_bytes.val = (ps.map (·.bytes)).sum

def Busy (x : State) (l : event.LinkId) (q : image.SwitchQueueState) (v : QueueSpec.Port) : Prop :=
  match q.in_service, v.busy with
  | none, none => True
  | some id, some p => p.payload = id.val ∧ Launched x l id p.bytes
  | _, _ => False

/-- Each cached depth accounts for its own waiting packets only. No order
between the high queue and the scheduler's queue is presumed. -/
structure Accounted (x : State) (l : event.LinkId) (q : image.SwitchQueueState)
    (cached : U64) (v : QueueSpec.Port) : Prop where
  depth : ∃ main high, Waiting x q.queue.contents main ∧ High x q high ∧
    v.waiting.Perm (main ++ high) ∧ cached.val = (main.map (·.bytes)).sum
  busy : Busy x l q v
  fits : v.depth + (v.busy.map (·.bytes)).getD 0 ≤ U64.max

def AtPort (x : State) (slot : Usize) (l : event.LinkId) (v : QueueSpec.Port) : Prop :=
  ∃ (ss : image.SwitchState) (i : Usize) (q : image.SwitchQueueState) (row : alloc.vec.Vec U64) (cached : U64),
    x.switch_states.val[slot.val]? = some ss ∧ ss.queues.val[i.val]? = some q ∧
    q.egress_link = some l ∧
    (∀ (j : Nat) q', ss.queues.val[j]? = some q' → q'.egress_link = some l → j = i.val) ∧
    x.switch_queue_bytes.val[slot.val]? = some row ∧ row.val[i.val]? = some cached ∧
    Accounted x l q cached v

def LoadClaim : Prop :=
  ∀ {x : State} {f ep} {a : scalar.adaptive.Chooser} {p d : U32} {node : event.NodeId}
    {sw : AdaptiveSpec.Switch},
    Wiring f ep → StoreInv payloadOf x.packets → 1 < (candidates f a.switch d).length →
    p.val ∈ candidates f a.switch d →
    (∀ l, ep l = (.switch a.switch.val, .switch p.val) → AtPort x a.slot l (sw.port (.switch p.val))) →
    ∃ n, scalar.adaptive.TransitionState.uplink_load x f a p node = ok (.Ok n) ∧ n.val = sw.load p.val

end AdaptiveProof
