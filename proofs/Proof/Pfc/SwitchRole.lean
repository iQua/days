import Proof.Pfc.Threshold
import Proof.Pfc.Host

/-!
# A priority-controlled switch egress

[IEEE Std 802.1Qbb-2011](https://standards.ieee.org/ieee/802.1Qbb/4361/),
§§8.6.8, 36.1.3 and 36.2.1, gives the inhibition rule at transmission
selection and the peer's priority request. Annex O discusses the
in-flight traffic for which the receiver needs space.

## Differences from the standard

* Days counts waiting bytes at the downstream egress by incoming link
  and class. Service removes those bytes at selection. A disabled or
  absent monitor does no accounting. Crossing XOFF or XON sends one
  edge-triggered assignment over a dedicated reverse lane. There are
  no quanta, refreshes or expiry timers.
* Each controller holds a separate bit. An assignment is a 64-byte
  descriptor for one priority and one upstream port. A ready event
  reserves a new selection under the then-current mask. It need not
  name the packet that wins service. Service is nonpreemptive.
* Ready tokens, observation modes, the finite origin cursor and lazy
  FIFO index are simulator conventions. The index must give the same
  answer as a physical scan even when all eight rings wrap separately.

## Days sources

* days-gpu `evidence/P10c/pfc-design.md`, “F4 service semantics” and
  “Threshold and occupancy transitions”, defines the mask, admission
  veto and edge conditions. `evidence/P16/pfcperf/report.md` §2 gives
  the indexed FIFO invariant and the eligible order of other queues.
* `docs/content/docs/configuration/l2.mdx`, “Days PFC”, and
  `docs/content/docs/components/packet.mdx`, “Time and order”, define
  priorities and service. The traffic classifier is LeanGuard's
  `TailDropLog.derivePfcPriority`. The class of an ACK, NACK or CNP
  can differ from that of the data on its flow.
* `DaysExecutor.Transition`, `PfcTrigger`, `OutOfBandChildValid` and
  `resumeServicePair`, ties each edge to a physical packet. Control
  precedes its ordinary children in the handler's output vector.
  `LeanGuard.Days.LinkReplay` and `PfcLog.checkThreshold` identify the
  fields of the threshold observation. Only Full retains the row.

The ordinary route lookup supplies the packet's predecessor at this
egress. Queue policy answers a non-vetoed admission. A round-robin
discipline chooses a rank in the eligible list. Service supplies the
ordinary departure and delivery times and target. These interfaces
carry no decision about which priority is paused or which edge to send.
-/

namespace PfcControl.SwitchRole

open DaysExecutor LeanGuard.Days.Semantics

/-- The packet whose waiting bytes change. -/
structure Traffic where
  payload : PayloadId
  flow : FlowId
  bytes : Nat
  priority : Nat
  incoming : Option LinkId
  deriving DecidableEq, Repr

def Traffic.waiter (x : Traffic) : Waiting := ⟨x.payload, x.priority⟩

/-- The ingress table has unique controlled links. Only the indicated
link can account for this packet, in its actual priority. -/
def controlled (incoming : Option LinkId) (links : List LinkId) : Option Nat :=
  links.findIdx? fun link => incoming == some link

def Traffic.trigger (x : Traffic) (parent : Event) : Threshold.Trigger :=
  ⟨parent.key, parent.target, x.incoming.getD 0, x.priority, x.flow, x.bytes⟩

/-- A monitor's bytes count every occurrence, regardless of discipline. -/
def waitingBytes (q : List Traffic) (link : LinkId) (priority : Nat) : Nat :=
  ((q.filter fun x => x.incoming == some link && x.priority == priority).map Traffic.bytes).sum

/-- Physical positions survive eligibility filtering. A head-serving
discipline takes rank zero. DRR and WRR receive the entire list. -/
def contenders (mask : Pfc.PauseMask) (q : List Traffic) : List (Traffic × Nat) :=
  q.zipIdx.filter fun (x, _) => Pfc.eligible mask x.priority

/-- A ready event spends the reservation even when every packet is
paused. While busy, no second selection is permitted. -/
def service (p : Port) (choice : Option (Traffic × Nat)) : Port :=
  let spent := { p with ready := false }
  match p.busy, choice with
  | none, some (x, i) => { spent with busy := some x.payload, waiting := p.waiting.eraseIdx i }
  | _, _ => spent

/-- First PAUSE and reconstruction of an imported paused FIFO use the
same queue order. Sequence numbers are private to one live index. -/
def indexed (fifo present paused : Bool) : Bool :=
  present || (fifo && paused)

/-- A veto and a policy drop both leave the waiting queue unchanged.
Only the latter is a policy observation. -/
def admitted (a : Threshold.Arrival) : Bool :=
  match a.policy with
  | none | some .drop => false
  | _ => true

def arrival (p : Port) (attached : Bool) (x : Traffic) (a : Threshold.Arrival) :
    Option PayloadId :=
  if admitted a && attached && p.busy.isNone && !p.ready && Pfc.eligible p.mask x.priority
  then some x.payload else none

/-- At completion, any eligible waiter can enable the next selection.
The ready token is always the first of them in physical order. -/
def completion (p : Port) : Option PayloadId :=
  if p.ready then none else (Host.eligible p.mask p.waiting).map Waiting.payload

/-- Other mechanisms may append their own records after this projection. -/
def rows (full : Bool) (u : Threshold.Update) : List Threshold.Record :=
  if full then u.record.toList else []

/-- The suffix is empty or a ready token on arrival and completion.
A service start has a completion and a routed arrival, in that order. -/
inductive Suffix where
  | wake (token : Option PayloadId)
  | serve (selected : PayloadId) (departure delivery : Nat) (target : NodeId)
  deriving DecidableEq, Repr

def Suffix.events (s : Suffix) (parent : Event) (seq : Nat) : List Event :=
  let make := fun (kind : EventKind) (time target id offset : Nat) =>
    (⟨⟨time, eventPhase kind, parent.target, seq + offset⟩, target, kind, id, false⟩ : Event)
  match s with
  | .wake token => token.toList.map fun id => make .txReady parent.key.timeNs parent.target id 0
  | .serve id departure delivery target =>
    [make .txComplete departure parent.target id 0, make .remoteArrival delivery target id 1]

/-- Install the fresh descriptor before the first child. An absent
request spends no number. The cursor advances in production order. -/
def children (parent : Event) (seq : Nat) (control : Option Threshold.Delivery)
    (suffix : Suffix) : List Event :=
  (control.toList.map fun d => d.frame.event) ++ suffix.events parent (seq + control.toList.length)

end PfcControl.SwitchRole
