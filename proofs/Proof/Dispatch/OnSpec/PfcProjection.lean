import Proof.Dispatch.OnSpec.PfcScan
import Proof.Dispatch.OnSpec.PfcTraffic
import Proof.Adaptive.Route

/-! # One pre-event state for the comparison, admission and PFC rules

There is no separate monitor table for a sample. The port at an index
of the physical queue array supplies all the fields read at its name.
A singleton has an implicit layout and uses the same rule at index zero. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open FelProof.Live Aeneas Aeneas.Std RustTime
open Model Completion SwitchArm Assembly
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

def localAt (v : View) (j : Nat) : View :=
  match v.privateState.layout with
  | none => v
  | some ps => (ps[j]?.map fun p => localView v ps j p).getD v

def readAt {α : Type} (site : Site) (v : View) (f : image.SwitchQueueState → View → α)
    (empty : α) (n : Node) : α :=
  let j := site.ports.idxOf n
  ((v.privateState.rest.queues[j]?).map fun q => f q (localAt v j)).getD empty

def policies (site : Site) (v : View) : Node → QueueSpec.Policy :=
  readAt site v (fun q _ => QueueRole.policyOf q.drop_mark q.queue_capacity_packets) (.tailDrop 0)

def draw (site : Site) (v : View) (a : Raw) (n : Node) : Nat :=
  QueueSpec.variate v.privateState.rest.net.seed.val a.target.val (site.ports.idxOf n) a.payload.val

def current (site : Site) (via : HostArm.Paths) (slot : U32) (engine : adaptive.AdaptiveState)
    (v : View) : State where
  base := AdaptiveProof.asSwitch slot (readAt site v queue AdaptiveSpec.emptyPort) engine
  waiting := readAt site v (waiting via) []
  held := readAt site v (fun q _ => held q) (fun _ => [])
  monitor := readAt site v (fun q _ => monitor q) (fun _ _ => none)
  cursor := v.privateState.cursor

structure Reads (st : State) (via : HostArm.Paths) (n : Node) (q : image.SwitchQueueState)
    (v : View) : Prop where
  port : st.base.port n = queue q v
  traffic : st.waiting n = waiting via q v
  controllers : st.held n = held q
  cells : st.monitor n = monitor q

variable {site : Site} {n : Node} {v : View} {j : Nat} {q : image.SwitchQueueState}
    {slot : U32} {engine : adaptive.AdaptiveState} {via : HostArm.Paths}

theorem index (unique : site.ports.Nodup) (port : site.ports[j]? = some n) :
    site.ports.idxOf n = j := by
  obtain ⟨fit, rfl⟩ := List.getElem?_eq_some_iff.mp port
  exact unique.idxOf_getElem _ fit

theorem read_here {α : Type} (unique : site.ports.Nodup)
    (port : site.ports[j]? = some n) (at' : v.privateState.rest.queues[j]? = some q)
    (f : image.SwitchQueueState → View → α) (empty : α) :
    readAt site v f empty n = f q (localAt v j) := by
  simp only [readAt, index unique port, at', Option.map_some, Option.getD_some]

theorem reads (unique : site.ports.Nodup)
    (port : site.ports[j]? = some n) (at' : v.privateState.rest.queues[j]? = some q) :
    Reads (current site via slot engine v) via n q (localAt v j) :=
  ⟨read_here unique port at' queue _, read_here unique port at' (waiting via) _,
    read_here unique port at' (fun q _ => held q) _, read_here unique port at' (fun q _ => monitor q) _⟩

theorem scan (unique : site.ports.Nodup) (length : v.privateState.rest.queues.length = site.ports.length) :
    Scan (current site via slot engine v) site v.privateState.rest.queues :=
  ⟨unique, length, fun _ _ _ at' port =>
    (reads (via := via) (slot := slot) (engine := engine) unique port at').cells⟩

theorem local_one (one : v.privateState.layout = none) : localAt v j = v := by
  simp only [localAt, one]

theorem local_many {ps : List PortRow} {p : PortRow} (layout : v.privateState.layout = some ps)
    (found : ps[j]? = some p) : localAt v j = localView v ps j p := by
  simp only [localAt, layout, found, Option.map_some, Option.getD_some]

theorem read_policy (unique : site.ports.Nodup) (port : site.ports[j]? = some n)
    (at' : v.privateState.rest.queues[j]? = some q) :
    policies site v n = QueueRole.policyOf q.drop_mark q.queue_capacity_packets :=
  read_here unique port at' (fun q _ => QueueRole.policyOf q.drop_mark q.queue_capacity_packets) _

end DispatchProof.OnSpec.Adaptive.Pause
