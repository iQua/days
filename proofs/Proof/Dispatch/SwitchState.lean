import Proof.Dispatch.PortInventory
import Proof.Dispatch.Draws
import Proof.Dispatch.Recording
import Proof.Dispatch.RecordedMark
import Proof.Dispatch.Sound
import Proof.Dispatch.SavedLength

/-! # The production storage of the switches

`storage` decodes the extracted `TransitionState`. `Real` is the invariant of
the Rust state, and `Effect` is what one completion does to it. The names stay
in the namespace of the arm, `SwitchArm.lean`. -/

namespace DispatchProof.HostArm

open RustTime DaysExecutor

/-- The model's kind of a packet. A credit return is a control frame of its link, and
    each timer token has the pinned kind. Header fields that a transmission may
    stamp are left out. -/
def kindOf : image.PacketKind → PacketKind
  | .Data | .TcpData _ | .RoceData _ | .SwiftData _ | .HpccData _ | .FalconData _ => .data
  | .RoceTrimmed _ => .roceTrimmed
  | .Pfc h => .pfc ⟨h.controlled_link.val, h.priority.val, h.pause⟩
  | .CreditReturn h => .pfc ⟨h.controlled_link.val, 0, false⟩
  | .RocePacingTimer | .SwiftPacingTimer | .SwiftDrainTimer | .HpccPacingTimer
  | .FalconPacingTimer | .FalconAckTimer | .TcpPacingTimer => .rocePacingTimer
  | .StageNotify => .stageNotify
  | .Feedback | .TcpAck _ | .RoceAck _ | .RoceNack _ | .RoceSelectiveAck _
  | .RoceSelectiveNack _ | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ | .HpccAck _
  | .HpccNack _ | .RoceNsccAck _ | .TcpSackAck _
  | .FalconAck _ | .FalconExtendedAck _ | .FalconNack _ => .feedback

end DispatchProof.HostArm

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion

/-! ## HPCC telemetry and SACK options

Scalar writes the record of a departing packet into the matching table of
the next LP during the sender's call. The CPU engine sends it as a message. A
row shows only the records of the packets in its own queue, so no call changes
another row. While a packet is in flight its record is in no row;
`InRun.flying` says where it is. -/

abbrev Hops := alloc.vec.Vec hpcc.HpccIntHop

abbrev ReplyTable := alloc.collections.btree.map.BTreeMap event.PayloadId image.SackReply alloc.alloc.Global

/-- The lookups of a packet at one LP. At a port both reply lookups read
the same table. A host has distinct TCP and Falcon tables. -/
@[ext] structure SideRecords where
  hops : Option Hops
  sack : Option image.SackReply
  bitmap : Option image.SackReply

def SideRecords.read (r : SideRecords) (bitmap : Bool) : Option image.SackReply :=
  if bitmap then r.bitmap else r.sack

def SideRecords.port (hops : Option Hops) (row : Option image.SackReply) : SideRecords :=
  ⟨hops, row, row⟩

@[simp] theorem SideRecords.read_port (hops : Option Hops) (row : Option image.SackReply) (b : Bool) :
    (port hops row).read b = row := by cases b <;> rfl

def SideRecords.empty : SideRecords := ⟨none, none, none⟩

def replyIn (table : ReplyTable) (p : Nat) : Option image.SackReply :=
  (table.entries.find? fun row => row.1.val = p).map Prod.snd

def visible (queue : List Nat) (table : ReplyTable) : Nat → Option image.SackReply :=
  fun p => if p ∈ queue then replyIn table p else none

def optionsOf : Option image.SwitchLinkControl → ReplyTable
  | some (.Sack port) => port.live
  | _ => ⟨[]⟩

/-- The record of packet `p` in one `live_int` table. -/
def recordIn (table : List hpcc.HpccPacketInt) (p : Nat) : Option Hops :=
  (table.find? fun r => r.payload.val = p).map (·.hops)

/-- The records of the packets in `queue`. -/
def shown (queue : List Nat) (table : List hpcc.HpccPacketInt) : Nat → Option Hops :=
  fun p => if p ∈ queue then recordIn table p else none

/-- The records of one switch queue. A queue without telemetry has none. -/
def recordsOf : Option image.SwitchLinkControl → List hpcc.HpccPacketInt
  | some (.Int int) => int.live_int.val
  | some (.PfcInt both) => both.int.live_int.val
  | some (.CreditInt both) => both.int.live_int.val
  | some (.Sack port) => (port.int.map fun t => t.live_int.val).getD []
  | _ => []

/-- Keep the split between the high FIFO and the data FIFO, ignoring the wrap point. -/
def highView (port : trim.TrimQueueState) : trim.TrimQueueState :=
  { port with high := ⟨port.high.contents, 0⟩ }

/-- The control of a queue without its records. -/
def unrecorded : Option image.SwitchLinkControl → Option image.SwitchLinkControl
  | some (.Int int) => some (.Int { int with live_int := alloc.vec.Vec.new _ })
  | some (.PfcInt both) => some (.PfcInt { both with int := { both.int with live_int := alloc.vec.Vec.new _ } })
  | some (.CreditInt both) =>
    some (.CreditInt { both with int := { both.int with live_int := alloc.vec.Vec.new _ } })
  | some (.Trim port) => some (.Trim (highView port))
  | some (.Sack port) => some (.Sack { port with
      live := ⟨[]⟩
      int := port.int.map (fun t => { t with live_int := alloc.vec.Vec.new _ })
      trim := port.trim.map highView })
  | control => control

/-- A queue without its packets and their records: what its policies keep. -/
def erase (q : image.SwitchQueueState) : image.SwitchQueueState :=
  { q with queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false, pfc := unrecorded q.pfc }

/-- The pause monitor and the credits do not depend on the records. -/
@[simp] theorem pfcOf_unrecorded (control : Option image.SwitchLinkControl) :
    pfcOf (unrecorded control) = pfcOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

@[simp] theorem unrecorded_isSome (control : Option image.SwitchLinkControl) :
    (unrecorded control).isSome = control.isSome := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

@[simp] theorem creditOf_unrecorded (control : Option image.SwitchLinkControl) :
    creditOf (unrecorded control) = creditOf control := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

/-- The part of a port that trims. -/
def trimOf : Option image.SwitchLinkControl → Option trim.TrimQueueState
  | some (.Trim port) => some port
  | some (.Sack port) => port.trim
  | _ => none

/-- The policy of a port that marks a packet when its transmission starts. -/
def atDeparture : model.DropMarkPolicy → Option model.EcnRampPolicy
  | .EcnRampAtDeparture policy => some policy
  | _ => none

/-- What a port can do besides its discipline, its pauses and its credits. No call changes it. -/
structure Tuning where
  /-- It marks at departure. -/
  departs : Bool
  /-- It cuts packets, and serves the headers first. -/
  trims : Bool
  /-- Its acknowledgments carry SACK options. -/
  sacks : Bool
  /-- The most bytes of a packet that it cuts. -/
  cut : Option U64
  /-- It can mark a packet as it joins this queue. -/
  arrives : Bool
  /-- Presence of PFC and of credits, separately. Neither changes during a run. -/
  controlled : Bool × Bool

def tuningOf (q : image.SwitchQueueState) : Tuning :=
  ⟨(atDeparture q.drop_mark).isSome, (trimOf q.pfc).isSome, match q.pfc with | some (.Sack _) => true | _ => false,
    (trimOf q.pfc).map (·.config.size_bytes), (match q.drop_mark with | .EcnRamp _ => true | _ => false),
    ((pfcOf q.pfc).isSome, (creditOf q.pfc).isSome)⟩

@[simp] theorem tuningOf_erase (q : image.SwitchQueueState) : tuningOf (erase q) = tuningOf q := by
  unfold tuningOf erase
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> rfl

abbrev Order := scalar.pfc.order.PfcClassOrder (alloc.collections.vec_deque.VecDeque U64 alloc.alloc.Global)

/-- The entry of an LP's queue in the map that all switches share. -/
def orderAt (orders : Option scalar.PfcClassOrders) (slot : Nat) (port : Nat := 0) : Option Order :=
  orders.bind fun map => (map.entries.find? fun e => e.1.1.val = slot ∧ e.1.2.val = port).map (·.2)

theorem orderAt_zero (orders : Option scalar.PfcClassOrders) (slot : Nat) :
    orderAt orders slot 0 =
      (orders.bind fun map => (map.entries.find? fun e => e.1.1.val = slot ∧ e.1.2.val = 0).map (·.2)) := rfl

/-- Queue-local tables not kept by the scheduler. -/
structure PortInfo where
  order : Option Order
  records : Nat → Option Hops
  options : Nat → Option image.SackReply

/-- A switch has one table of reply options, stored with queue zero.
    Each queue sees the entries for the packets waiting there. -/
def replies (s : image.SwitchState) : ReplyTable :=
  optionsOf (s.queues.val.head?.bind (·.pfc))

def portInfo (orders : Option scalar.PfcClassOrders) (slot : Nat) (table : ReplyTable)
    (i : Nat) (q : image.SwitchQueueState) : PortInfo :=
  let ids := (waitingPackets q).map (·.val)
  ⟨orderAt orders slot i, shown ids (recordsOf q.pfc), visible ids table⟩

def portRow (sentBits : SentBits) (slot : Nat) (q : image.SwitchQueueState) : PortRow :=
  let busy := q.in_service.map (·.val)
  ⟨(waitingPackets q).map (·.val), busy, busy.any (sentBits .switch slot), q.tx_ready_pending⟩

/-- Everything of a switch LP that no `Row` field names. -/
structure Kept where
  physical : U64
  queues : List image.SwitchQueueState
  arrived : U64
  dropped : U64
  bytes : Option (alloc.vec.Vec U64)
  /-- The class order of the LP's queue, if a class was ever paused. -/
  order : Option Order
  /-- The image, which never changes. -/
  net : image.SimulationImage
  /-- The HPCC records of the queued packets. -/
  records : Nat → Option Hops
  /-- SACK blocks of queued acknowledgments. -/
  options : Nat → Option image.SackReply

  /-- Remaining ports, in queue order. The first uses the fields above. -/
  more : List PortInfo := []

/-- One switch LP. In the adaptive layout each queue has its own port. -/
def row (sentBits : SentBits) (bytes : Slice (alloc.vec.Vec U64)) (orders : Option scalar.PfcClassOrders)
    (net : image.SimulationImage) (slot : Nat) (s : image.SwitchState) : Row Kept where
  ports := s.queues.val.map (portRow sentBits slot)
  departed := s.departed_packets.val
  cursor := s.next_origin_seq.val
  rest := ⟨s.physical_switch, s.queues.val.map erase, s.arrived_packets, s.dropped_packets,
    bytes.val[slot]?, orderAt orders slot, net,
    shown ((s.queues.val.head?.map fun q => (waitingPackets q).map (·.val)).getD [])
      (recordsOf (s.queues.val.head?.bind (·.pfc))),
    visible ((s.queues.val.head?.map fun q => (waitingPackets q).map (·.val)).getD [])
      (optionsOf (s.queues.val.head?.bind (·.pfc))),
    s.queues.val.tail.mapIdx (fun i => portInfo orders slot (replies s) (i + 1))⟩

theorem row_one (sentBits : SentBits) (bytes : Slice (alloc.vec.Vec U64)) (orders : Option scalar.PfcClassOrders)
    (net : image.SimulationImage) (slot : Nat) {s : image.SwitchState} {q : image.SwitchQueueState}
    (one : s.queues.val = [q]) :
    row sentBits bytes orders net slot s =
      Row.one ((waitingPackets q).map (·.val)) (q.in_service.map (·.val))
        ((q.in_service.map (·.val)).any (sentBits .switch slot)) q.tx_ready_pending
        s.departed_packets.val s.next_origin_seq.val
        ⟨s.physical_switch, [erase q], s.arrived_packets, s.dropped_packets, bytes.val[slot]?,
          orderAt orders slot 0, net, shown ((waitingPackets q).map (·.val)) (recordsOf q.pfc),
          visible ((waitingPackets q).map (·.val)) (optionsOf q.pfc), []⟩ := by
  unfold row
  rw [one]
  rfl

variable {H : Type}

/-- The private rest of either role. `H` is the host's. -/
def Role (H : Type) : NodeKind → Type
  | .host => H
  | .switch => Kept

/-- What the decoding keeps of a stored packet. -/
def resident (e : StoreSpec.Entry image.PacketDescriptor) : Model.Resident :=
  ⟨e.descriptor.ecn_marked, e.sourceTime, { e.descriptor with ecn_marked := false }⟩

abbrev packets (x : Rust) := StoreProof.specOf StoreProof.storeView x.packets

/-- The active transmission still sees the original frame after a same-time
downstream cut. `sent` is the projection proved for Rust's `finish` call. -/
def transmitted (x : Rust) (p : Nat) (d : image.PacketDescriptor) : image.PacketDescriptor :=
  StoreProof.sent (StoreProof.storeView x.packets p) d

def active (x : Rust) (p : Nat) (e : StoreSpec.Entry image.PacketDescriptor) :
    Option Nat × image.PacketDescriptor :=
  (resident { e with descriptor := transmitted x p e.descriptor }).seen

theorem transmitted_id (x : Rust) (p : Nat) (d : image.PacketDescriptor) :
    (transmitted x p d).id = d.id := by
  unfold transmitted StoreProof.sent
  split
  · split <;> rfl
  · rfl

theorem transmitted_mark (x : Rust) (p : Nat) (d : image.PacketDescriptor) :
    (transmitted x p d).ecn_marked = d.ecn_marked := by
  unfold transmitted StoreProof.sent
  split
  · split <;> rfl
  · rfl

/-- **The state `x` has recorded what the model has.** Rust copies the CE bit of a packet from its
    one packet table into each record. The model records the bit with which the packet left
    its queue. The two differ when the next switch marks the packet before its completion
    runs; that switch has then recorded the bit. -/
structure Reports {S : StateFamily} (x : Rust) (s : MachineState S) : Prop where
  same : Ledger.Sees HostArm.kindOf (ledger x) (observe s)
  /-- A packet with the CE bit that was recorded has the bit in its record. -/
  marks : ∀ p e, packets x p = some e → e.descriptor.ecn_marked = true →
    Trace.lookup p s.observedPackets ≠ none → Trace.Marked s.observedPackets p
  /-- A packet in service has the CE bit with which it left the queue, or its record has the bit. -/
  serves : ∀ b ∈ s.pending, b.kind = .txComplete → ∀ e, packets x b.payload = some e →
    e.descriptor.ecn_marked = b.ecnMarked ∨ Trace.Marked s.observedPackets b.payload

/-- **What a call does to the CE bits**, with the packets `new` that its event records. A stored
    packet has its bit in the old records or in the new ones, or keeps the bit that it had, or it
    is new and has none. -/
def KeepsMarks {S : StateFamily} (x y : Rust) (s : MachineState S) (new : List PacketDescriptor) : Prop :=
  ∀ p e, packets y p = some e → Trace.Marked s.observedPackets p ∨ (∃ q ∈ new, q.id = p ∧ q.ecnMarked = true) ∨
    (e.descriptor.ecn_marked = true → ∀ q ∈ new, q.id ≠ p) ∧
      ((∃ old, packets x p = some old ∧ old.descriptor.ecn_marked = e.descriptor.ecn_marked) ∨
        e.descriptor.ecn_marked = false ∧ ∀ b ∈ s.pending, b.kind = .txComplete → b.payload ≠ p)

/-- **What an arm proves of its records.** `starts`: a completion that the call plans has the CE
    bit of its packet (`InRun.begun`). -/
theorem Reports.step {S : StateFamily} {image : SimulationImage S} {n : NodeDescriptor} {e : Event}
    {t : TransitionResult S n.kind} {before : MachineState S} {x y : Rust} {es : List Ledger.Entry}
    (reports : Reports x before) (wf : MachineWellFormed image before)
    (booked : Ledger.Booked HostArm.kindOf before.observedPackets es t.notes) (wrote : Wrote es x y)
    (marks : KeepsMarks x y before t.observedPackets)
    (starts : ∀ c ∈ t.children, c.kind = .txComplete → ∀ e, packets y c.payload = some e →
      e.descriptor.ecn_marked = c.ecnMarked) :
    Reports y (materializeScalarResult image n e t before) := by
  have sorted : Trace.Sorted before.observedPackets := ((observedListCoherent_iff ..).mp wf.2.2.2.2.2.2).1
  have keeps : ∀ {p}, Trace.Marked before.observedPackets p →
      Trace.Marked (materializeScalarResult image n e t before).observedPackets p := fun h => h.fold _ sorted
  have joins : ∀ {p}, (∃ q ∈ t.observedPackets, q.id = p ∧ q.ecnMarked = true) →
      Trace.Marked (materializeScalarResult image n e t before).observedPackets p := fun h => .among _ sorted h
  refine ⟨booked.after wrote wf reports.same, fun p e' stored mark known => ?_, fun b mem done e' stored => ?_⟩
  · rcases marks p e' stored with old | new | ⟨apart, ⟨old, was, bit⟩ | ⟨bare, _⟩⟩
    · exact keeps old
    · exact joins new
    · rcases Trace.recorded_fold _ sorted known with known | ⟨q, mem, is⟩
      · exact keeps (reports.marks p old was (bit.trans mark) known)
      · exact absurd is (apart mark q mem)
    · rw [mark] at bare; cases bare
  · rcases pending_after wf.1 b mem with new | ⟨old, _⟩
    · exact .inl (starts b new done e' stored)
    · rcases marks _ e' stored with marked | new | ⟨_, ⟨before', was, bit⟩ | ⟨_, unused⟩⟩
      · exact .inr (keeps marked)
      · exact .inr (joins new)
      · exact (reports.serves b old done before' was).imp (bit.symm.trans ·) keeps
      · exact absurd rfl (unused b old done)

/-! ## The packets that a call injects -/

/-- The node `id` is a switch LP. -/
def atSwitch (net : image.SimulationImage) (id : Nat) : Bool :=
  net.nodes.val.any fun n => decide (n.id.val = id) && match n.kind with | .Switch => true | .Host => false

theorem atSwitch_host {net : image.SimulationImage} {id : Nat}
    (host : ∀ n ∈ net.nodes.val, n.id.val = id → n.kind = .Host) : atSwitch net id = false := by
  refine List.any_eq_false.mpr fun n mem yes => ?_
  rw [Bool.and_eq_true, decide_eq_true_eq] at yes
  rw [host n mem yes.1] at yes
  exact nomatch yes.2

theorem atSwitch_here {net : image.SimulationImage} {n : image.NodeDescriptor} (mem : n ∈ net.nodes.val)
    (switch : n.kind = .Switch) : atSwitch net n.id.val = true :=
  List.any_eq_true.mpr ⟨n, mem, by simp [switch]⟩

/-- **The packets that a call sends for the first time**, among the packets `seen` that the model records for its event `e`: the data packets,
    in this order. A reply is not one of them, and neither is the packet that the event brings from a link or takes to one. A switch sends no
    packet for the first time: what it records when it starts a transmission is a packet that it had. -/
def firstSent (net : image.SimulationImage) (e : Event) (seen : List PacketDescriptor) : List PacketDescriptor :=
  seen.filter fun q => q.kind = .data ∧ ¬(q.id = e.payload ∧ (e.kind = .remoteArrival ∨ e.kind = .txComplete)) ∧
    ¬(e.kind = .txReady ∧ atSwitch net e.target = true)

/-- The packet of the event itself is not one of them. -/
theorem firstSent_own {net : image.SimulationImage} {e : Event} {seen : List PacketDescriptor} (own : ∀ q ∈ seen, q.id = e.payload)
    (kind : e.kind = .remoteArrival ∨ e.kind = .txComplete) : firstSent net e seen = [] :=
  List.filter_eq_nil_iff.mpr fun q mem => by simp [own q mem, kind]

/-- The start of a transmission at a switch sends no packet for the first time. -/
theorem firstSent_ready {net : image.SimulationImage} {e : Event} {seen : List PacketDescriptor} (ready : e.kind = .txReady)
    (here : atSwitch net e.target = true) : firstSent net e seen = [] :=
  List.filter_eq_nil_iff.mpr fun q _ => by simp [ready, here]

/-- Falcon's receiver can retain the last label until the ACK timer rings.
    Only a PLB flow can put that label on a reply. -/
def SavedLabel (x : Rust) (k : image.PacketKind) (r : image.PacketDescriptor) : Prop :=
  (k = .FalconAckTimer ∨ ∃ h, k = .FalconData h) ∧
  ((∃ h, r.kind = .FalconAck h) ∨ (∃ h, r.kind = .FalconExtendedAck h) ∨ (∃ h, r.kind = .FalconNack h)) ∧
  scalar.TransitionState.has_label x r.flow = ok true

/-- A choice can only go to an answer of the same flow, from the incoming
    packet, rank zero for an adaptive reply, or the Falcon receiver. -/
def Echoes (x : Rust) (p : U64) (r : RustTime.image.PacketDescriptor) : Prop :=
  ∃ e, packets x p.val = some e ∧ r.flow = e.descriptor.flow ∧ ((drawnFor x p ≠ none ∨ Routing.adaptive x.image = true) ∨ SavedLabel x e.descriptor.kind r)

/-- **A call injects the packets that it sends for the first time, each once and in the order of the model's record** (`DrawsEach`), and it draws no
    other choice. Before the first injection, from `x` to `w`, no flow counts a draw, and only a reply can get a choice. Its source
    is recorded by `Echoes`. The packets have different numbers, and none of them has a choice yet. A run without spraying owes nothing. -/
def Drew (x y : Rust) (e : Event) (seen : List PacketDescriptor) : Prop :=
  x.spray.isSome = true → Choosing x → ∃ w ds, Undrawing x w ∧ Choosing w ∧
    (∀ p, drawnFor w p ≠ none → drawnFor x p ≠ none ∨ ∃ q ∈ seen, q.id = p.val ∧ q.kind = .feedback ∧
      ∃ id : U64, id.val = e.payload ∧ ∃ r, q = Trace.descriptor HostArm.kindOf r ∧ Echoes x id r) ∧
    (∀ d ∈ ds, drawnFor w d.id = none) ∧ (ds.map (·.id.val)).Nodup ∧ DrawsEach w y ds ∧ ds.map (Trace.descriptor HostArm.kindOf) = firstSent x.image e seen

theorem Drew.after {x y z : Rust} {e : Event} {seen : List PacketDescriptor} (drew : Drew x y e seen) (net : z.image = y.image)
    (spray : z.spray = y.spray) : Drew x z e seen := fun live before =>
  have ⟨w, ds, one, two, three, bare, distinct, all, same⟩ := drew live before
  ⟨w, ds, one, two, three, bare, distinct, all.after net spray, same⟩

/-- A call that sends no packet for the first time injects none. -/
theorem Drew.none {x y : Rust} {e : Event} {seen : List PacketDescriptor} (keeps : KeepsPaths x y) (idle : firstSent x.image e seen = []) :
    Drew x y e seen := fun _ before =>
  ⟨y, [], keeps.counts before, keeps.choosing before, fun p now => (keeps.noted before p now).imp_right False.elim, nofun, .nil, ⟨rfl, rfl⟩, idle.symm⟩

/-- **What an arm proves of a call that queues the packets `ds`**: first come the replies, and the call injects the other packets, all of
    them data, in this order. Before the first injection, from `x` to `w`, no flow counts a draw, and only a reply to the packet `a` can get a choice (`Echoes`). -/
def Drives (SPRAY : Bool) (x y : Rust) (a : U64) (ds : List RustTime.image.PacketDescriptor) : Prop :=
  Choosing x → ∃ rs qs w, ds = rs ++ qs ∧ (∀ r ∈ rs, HostArm.kindOf r.kind = .feedback) ∧ (∀ q ∈ qs, HostArm.kindOf q.kind = .data) ∧
    Undrawing x w ∧ Choosing w ∧ (∀ p, drawnFor w p ≠ none → drawnFor x p ≠ none ∨ ∃ r ∈ rs, p = r.id ∧ Echoes x a r) ∧
    (∀ d ∈ qs, drawnFor w d.id = none) ∧ (qs.map (·.id.val)).Nodup ∧ DrawsEach w y (drawing SPRAY qs)

/-- A call without a reply that injects from the start. -/
theorem Drives.all {SPRAY : Bool} {x y : Rust} {a : U64} {ds : List RustTime.image.PacketDescriptor} (draws : DrawsAll x y (drawing SPRAY ds))
    (data : ∀ q ∈ ds, HostArm.kindOf q.kind = .data) (bare : ∀ d ∈ ds, drawnFor x d.id = none) (distinct : (ds.map (·.id.val)).Nodup) :
    Drives SPRAY x y a ds := fun before =>
  ⟨[], ds, x, rfl, nofun, data, .of rfl rfl, before, fun _ now => .inl now, bare, distinct, draws.each⟩

/-- A call that injects nothing. Only the replies may get a choice. -/
theorem Drives.none {SPRAY : Bool} {x y : Rust} {a : U64} {rs : List RustTime.image.PacketDescriptor} {answers : U64 → Prop} (keeps : KeepsPaths x y answers)
    (who : ∀ id, answers id → ∃ r ∈ rs, id = r.id ∧ Echoes x a r) (replies : ∀ r ∈ rs, HostArm.kindOf r.kind = .feedback) : Drives SPRAY x y a rs := fun before =>
  ⟨rs, [], y, (List.append_nil _).symm, replies, nofun, keeps.counts before, keeps.choosing before,
    fun p now => (keeps.noted before p now).imp_right (who p), nofun, .nil, by rw [drawing_nil]; exact ⟨rfl, rfl⟩⟩

/-- **`Drives` is what the run records**, if the driver sprays when the sprayer is there. The records are `front`, which is the packet that the
    event brings from a link, and then the packets `ds`. -/
theorem Drives.drew {SPRAY : Bool} {x y : Rust} {a : U64} {ds : List RustTime.image.PacketDescriptor} {e : Event} {front : List PacketDescriptor}
    (drives : Drives SPRAY x y a ds) (own' : a.val = e.payload) (on : x.spray.isSome = true → SPRAY = true)
    (own : ∀ q ∈ front, q.id = e.payload ∧ (e.kind = .remoteArrival ∨ e.kind = .txComplete))
    (new : (e.kind = .remoteArrival ∨ e.kind = .txComplete) → ∀ d ∈ ds, d.id.val ≠ e.payload)
    (host : e.kind = .txReady → atSwitch x.image e.target = false) :
    Drew x y e (front ++ ds.map (Trace.descriptor HostArm.kindOf)) := by
  intro live before
  obtain rfl := on live
  obtain ⟨rs, qs, w, rfl, replies, data, counts, choosing, noted, bare, distinct, draws⟩ := drives before
  refine ⟨w, qs, counts, choosing, fun p now => (noted p now).imp_right fun ⟨r, is, eq, echo⟩ => ?_, bare, distinct, draws, ?_⟩
  rotate_left
  · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ is)), congrArg UScalar.val eq.symm, replies r is, a, own', r, rfl, echo⟩
  · have one : firstSent x.image e front = [] := List.filter_eq_nil_iff.mpr fun q mem => by simp [own q mem]
    have two : firstSent x.image e (rs.map (Trace.descriptor HostArm.kindOf)) = [] := List.filter_eq_nil_iff.mpr fun q mem => by
      obtain ⟨r, is, rfl⟩ := List.mem_map.mp mem
      have : (Trace.descriptor HostArm.kindOf r).kind = .feedback := replies r is
      simp [this]
    have three : firstSent x.image e (qs.map (Trace.descriptor HostArm.kindOf)) = qs.map (Trace.descriptor HostArm.kindOf) := List.filter_eq_self.mpr fun q mem => by
      obtain ⟨r, is, rfl⟩ := List.mem_map.mp mem
      have kind : (Trace.descriptor HostArm.kindOf r).kind = .data := data r is
      have other : ¬((Trace.descriptor HostArm.kindOf r).id = e.payload ∧ (e.kind = .remoteArrival ∨ e.kind = .txComplete)) :=
        fun h => new h.2 r (List.mem_append_right _ is) h.1
      have here : ¬(e.kind = .txReady ∧ atSwitch x.image e.target = true) := fun h => by rw [host h.1] at h; exact nomatch h.2
      simp only [kind, other, here, not_false_eq_true, and_self, decide_true]
    unfold firstSent at one two three ⊢
    rw [List.map_append, List.filter_append, List.filter_append, one, two, three]; rfl

/-- The production storage. `hosts` decodes the host table. -/
def storage (sentBits : SentBits) (hosts : Rust → List (Row H)) : Storage Rust (Role H) where
  rows x k := match k with
    | .host => hosts x
    | .switch => x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)
  table x := {
    current := fun p => (packets x p).map resident
    serving := fun p => (packets x p).map (active x p) }
  timers x := x.superseded_timers.val
  sees := Reports
  tells := Drew

/-- Count each occupied port, even when several belong to one LP. -/
def transmissions {T : Type} (rs : List (Row T)) (p : Nat) : Nat :=
  (rs.flatMap Row.committed).count p

theorem transmissions_cons {T : Type} (r : Row T) (rs : List (Row T)) (p : Nat) :
    transmissions (r :: rs) p = r.committed.count p + transmissions rs p := by
  simp [transmissions]

theorem transmissions_one {T : Type} {rs : List (Row T)} (one : ∀ r ∈ rs, r.layout = none) (p : Nat) :
    transmissions rs p = rs.countP (·.busy = some p) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have first := r.committed_one (one r List.mem_cons_self)
    rw [transmissions_cons, first, ih (fun a ha => one a (List.mem_cons_of_mem _ ha)), List.countP_cons]
    cases busy : r.busy with
    | none => simp
    | some a => by_cases same : a = p <;> simp [same, Nat.add_comm]

def serving (S : Storage Rust (Role H)) (x : Rust) (p : Nat) : Nat :=
  transmissions (S.rows x .host) p + transmissions (S.rows x .switch) p

theorem serving_one {S : Storage Rust (Role H)} {x : Rust}
    (one : ∀ k, ∀ r ∈ S.rows x k, r.layout = none) (p : Nat) :
    serving S x p =
      (S.rows x .host).countP (·.busy = some p) + (S.rows x .switch).countP (·.busy = some p) := by
  rw [serving, transmissions_one (one .host), transmissions_one (one .switch)]

/-- **What `TransitionState::new` establishes and every arm keeps.** All LPs
    share one packet table, and a completion may drop a terminal packet from
    it. `idle` says that no other LP still decodes that packet, and `leaves` that a
    terminal packet stays only as long as an LP transmits it. -/
structure Real (S : Storage Rust (Role H)) (x : Rust) : Prop where
  whole : x.local_node = none
  single : Routing.Inventory x.image x.switch_states.val
  store : StoreProof.StoreInv StoreProof.payloadOf x.packets
  counted : ∀ p e, packets x p = some e → serving S x p = e.resident.transmitters
  idle : ∀ p e, packets x p = some e → e.resident.terminal = true →
    ∀ k, ∀ r ∈ S.rows x k, p ∉ r.queue
  leaves : ∀ p e, packets x p = some e → e.resident.terminal = true → 0 < e.resident.transmitters

theorem Real.one {S : Storage Rust (Role H)} {x : Rust} (real : Real S x)
    (ordinary : Routing.adaptive x.image = false) : ∀ s ∈ x.switch_states.val, s.queues.val.length = 1 :=
  (Routing.Inventory.one ordinary).mp real.single

/-- `index_mut` reads one slot and writes back that slot. -/
theorem taken {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α} {back : α → alloc.vec.Vec α}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (a, back)) :
    v.val[i.val]? = some a ∧ ∀ b, (back b).val = v.val.set i.val b := by
  by_cases h : i.val < v.val.length
  · rw [StoreProof.vindex_mut v i h] at run
    cases same run
    exact ⟨List.getElem?_eq_getElem h, fun b => by simp⟩
  · simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
      alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
      List.getElem?_eq_none (Nat.not_lt.mp h)] at run

/-- Finishing changes at most the completed packet's entry, and drops it
    only if it is terminal and this was its last transmission. -/
theorem finished {x y : Rust} {node : event.NodeId} {payload : event.PayloadId}
    {packet : image.PacketDescriptor} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.TransitionState.finish_transmission x node payload = ok (.Ok packet, y)) :
    ∃ e, packets x payload.val = some e ∧ packet = StoreProof.sent (StoreProof.storeView x.packets payload.val) e.descriptor ∧
      0 < e.resident.transmitters ∧
      (∃ ps, y = { x with packets := ps }) ∧
      StoreProof.StoreInv StoreProof.payloadOf y.packets ∧
      packets y = fun p => if p = payload.val then
        (if e.resident.transmitters = 1 ∧ e.resident.terminal = true then none
         else some { e with resident := { e.resident with
           transmitters := e.resident.transmitters - 1 } })
        else packets x p := by
  unfold scalar.TransitionState.finish_transmission at run
  obtain ⟨⟨r, ps⟩, step, run⟩ := bound run
  cases same run
  have spec := StoreProof.shipped_finish x.packets store node payload false
  simp only [whole, core.option.Option.is_some, Option.isSome_none] at step
  unfold StoreSpec.finish at spec
  cases entry : packets x payload.val with
  | none =>
    simp only [packets] at entry
    rw [entry] at spec
    obtain ⟨_, ran, _⟩ := spec
    cases same (step.symm.trans ran)
  | some e =>
    have entry' := entry
    simp only [packets] at entry'
    rw [entry'] at spec
    by_cases idle : e.resident.transmitters = 0
    · simp only [QueueSpec.Resident.finish, idle, ite_true] at spec
      obtain ⟨_, ran, _⟩ := spec
      cases same (step.symm.trans ran)
    · simp only [QueueSpec.Resident.finish, idle, ite_false] at spec
      obtain ⟨t, ran, inv, view⟩ := spec
      cases same (step.symm.trans ran)
      refine ⟨e, rfl, rfl, Nat.pos_of_ne_zero idle, ⟨_, rfl⟩, inv, ?_⟩
      funext p
      simp only [packets, view, StoreSpec.settle, QueueSpec.Resident.released]
      have one : e.resident.transmitters - 1 = 0 ↔ e.resident.transmitters = 1 := by omega
      by_cases last : e.resident.transmitters = 1 <;> by_cases gone : e.resident.terminal = true <;>
        by_cases here : p = payload.val <;>
        simp [StoreSpec.Map.erase, StoreSpec.Map.put, one, last, gone, here]

variable {sentBits : SentBits} {hosts : Rust → List (Row H)} {x y : Rust}

theorem row_at {slot : Nat} {s : image.SwitchState} (here : x.switch_states.val[slot]? = some s) :
    ((storage sentBits hosts).rows x .switch)[slot]? =
      some (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s) := by
  have at' : (x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image))[slot]? =
      some (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s) := by
    rw [List.getElem?_mapIdx, here]; rfl
  exact at'

/-- One queue: the list view of a single-queue LP. -/
theorem lone {s : image.SwitchState} (single : s.queues.val.length = 1)
    {i : Nat} {q : image.SwitchQueueState} (here : s.queues.val[i]? = some q) :
    i = 0 ∧ s.queues.val = [q] := by
  obtain ⟨a, shape⟩ := List.length_eq_one_iff.mp single
  rw [shape] at here ⊢
  cases i <;> simp_all

/-- **What one completion does to the real state.** The selected queue of the LP
    at `slot` held the parent’s packet. No other queue is written. -/
structure Effect (x y : Rust) (node : image.NodeDescriptor) (parent : event.Event)
    (before out : alloc.vec.Vec event.Event) (slot port : Nat) (s s' : image.SwitchState)
    (q q' : image.SwitchQueueState) (next : Option event.PayloadId)
    (e : StoreSpec.Entry image.PacketDescriptor) (rate : U64) : Prop where
  read : x.switch_states.val[slot]? = some s
  found : s.queues.val[port]? = some q
  busy : q.in_service = some parent.payload
  step : Advanced q (StoreProof.sent (StoreProof.storeView x.packets parent.payload.val) e.descriptor)
    parent.key.time_ns rate node.id q'
  queues : s'.queues.val = s.queues.val.set port (freed q' next)
  physical : s'.physical_switch = s.physical_switch
  arrived : s'.arrived_packets = s.arrived_packets
  dropped : s'.dropped_packets = s.dropped_packets
  departed : s'.departed_packets.val = s.departed_packets.val + 1
  states : y.switch_states.val = x.switch_states.val.set slot s'
  send : scalar.pfc.egress.Suffix.emit (.Wake (if q'.tx_ready_pending then none else next)) parent
    s.next_origin_seq before = ok (.Ok (), s'.next_origin_seq, out)
  stored : packets x parent.payload.val = some e
  raw : FinishedAt x.packets y.packets parent.payload.val
  sending : 0 < e.resident.transmitters
  table : packets y = fun p => if p = parent.payload.val then
    (if e.resident.transmitters = 1 ∧ e.resident.terminal = true then none
      else some { e with resident := { e.resident with
        transmitters := e.resident.transmitters - 1 } }) else packets x p
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  whole : y.local_node = x.local_node
  hosts : y.hosts = x.hosts
  segments : y.tcp_sent_segments = x.tcp_sent_segments
  flag : y.has_selective_roce = x.has_selective_roce
  timers : y.superseded_timers = x.superseded_timers
  bytes : y.switch_queue_bytes = x.switch_queue_bytes
  orders : y.switch_pfc_orders = x.switch_pfc_orders
  net : y.image = x.image
  paths : KeepsPaths x y
  wrote : Completion.Wrote [.departed (StoreProof.sent (StoreProof.storeView x.packets parent.payload.val)
    e.descriptor) parent.key] x y

theorem effect {SPRAY : Bool} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : alloc.vec.Vec event.Event} (real : Real (storage sentBits hosts) x)
    (run : scalar.switch.TransitionState.switch_tx_complete SPRAY x node parent before =
      ok (.Ok (), y, out)) :
    ∃ c x', scalar.switch.TransitionState.switch_completion x' node parent.payload = ok (.Ok c) ∧
      (∃ choices, x' = { x with packets := y.packets, spray := choices }) ∧ ∃ s s' q q' e,
        Effect x y node parent before out c.state_slot.val c.queue_slot.val s s' q q' c.next e c.rate_bps := by
  obtain ⟨packet, x', c, state, putState, queue, putQueue, queue', finish, decide, readState,
    readQueue, step, tail⟩ := arm_split run
  obtain ⟨x1, ended, chosen, choices, rfl⟩ := finish_mode finish
  have raw := finish_transmission_raw real.whole real.store ended
  obtain ⟨e, stored, rfl, left, ⟨ps, rfl⟩, inv, view⟩ := finished real.whole real.store ended
  obtain ⟨atState, writeState⟩ := taken readState
  obtain ⟨atQueue, writeQueue⟩ := taken readQueue
  obtain ⟨busy, count, last, z, held, put, counted, record, reread, send, rfl⟩ := rest_effect tail
  have wrote := departure_wrote record
  obtain ⟨a, b, d, m, rfl⟩ := departure record
  obtain ⟨atHeld, writeHeld⟩ := taken reread
  have fits := (List.getElem?_eq_some_iff.mp atState).1
  simp only [writeState, List.getElem?_set_self fits, Option.some.injEq] at atHeld
  subst atHeld
  have serve : queue.in_service = some parent.payload := by
    unfold Advanced at step
    split at step
    · obtain ⟨_, _, rfl⟩ := step; exact busy
    · subst step; exact busy
  exact ⟨c, _, decide, ⟨choices, rfl⟩, state,
    { state with queues := putQueue (freed queue' c.next), departed_packets := count,
                 next_origin_seq := last }, queue, queue', e,
    { read := atState, found := atQueue, busy := serve, step := step
      queues := writeQueue _, physical := rfl, arrived := rfl, dropped := rfl
      departed := counted, states := by simp [writeHeld, writeState], send := send
      raw := raw
      stored := stored, sending := left, table := view, store := inv, whole := rfl, hosts := rfl
      segments := rfl, flag := rfl, timers := rfl, bytes := rfl, orders := rfl, net := rfl
      paths := (chosen inv).around rfl rfl rfl rfl rfl, wrote := wrote }⟩

section Counting

variable {α : Type} {P : α → Bool} {l : List α} {i j : Nat} {a b : α}

theorem countP_replaced (at' : l[i]? = some a) :
    (l.set i b).countP P + (if P a then 1 else 0) = l.countP P + (if P b then 1 else 0) := by
  induction l generalizing i with
  | nil => simp at at'
  | cons c l ih =>
    cases i with
    | zero => simp at at'; subst at'; simp [List.countP_cons]; omega
    | succ i => simp at at'; simp [List.countP_cons]; have := ih at'; omega

theorem countP_two (at' : l[i]? = some a) (at'' : l[j]? = some b) (ne : i ≠ j)
    (pa : P a = true) (pb : P b = true) : 2 ≤ l.countP P := by
  induction l generalizing i j with
  | nil => simp at at'
  | cons c l ih =>
    cases i <;> cases j <;> simp at at' at'' <;> try omega
    · subst at'
      have := List.countP_pos_iff.mpr ⟨b, List.mem_of_getElem? at'', pb⟩
      rw [List.countP_cons_of_pos pa]; omega
    · subst at''
      have := List.countP_pos_iff.mpr ⟨a, List.mem_of_getElem? at', pa⟩
      rw [List.countP_cons_of_pos pb]; omega
    · have := ih at' at'' (by omega); simp [List.countP_cons]; omega

theorem countP_one (at' : l[i]? = some a) (pa : P a = true) : 1 ≤ l.countP P :=
  List.countP_pos_iff.mpr ⟨a, List.mem_of_getElem? at', pa⟩

variable {T : Type} {rs : List (Row T)} {r u : Row T} {p : Nat}

theorem transmissions_replaced (at' : rs[i]? = some r) :
    transmissions (rs.set i u) p + r.committed.count p = transmissions rs p + u.committed.count p := by
  obtain ⟨xs, ys, _, read, written⟩ := PortRow.focus at'
  rw [written, read]
  simp only [transmissions, List.flatMap_append, List.flatMap_cons, List.count_append]
  omega

theorem transmission_pos (at' : rs[i]? = some r) (held : p ∈ r.committed) :
    1 ≤ transmissions rs p :=
  List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨r, List.mem_of_getElem? at', held⟩)

theorem transmissions_two (at' : rs[i]? = some r) (at'' : rs[j]? = some u) (ne : i ≠ j)
    (first : p ∈ r.committed) (second : p ∈ u.committed) : 2 ≤ transmissions rs p := by
  induction rs generalizing i j with
  | nil => simp at at'
  | cons c rs ih =>
    rw [transmissions_cons]
    cases i <;> cases j <;> simp at at' at'' <;> try omega
    · subst at'
      have := transmission_pos at'' second
      have := List.count_pos_iff.mpr first
      omega
    · subst at''
      have := transmission_pos at' first
      have := List.count_pos_iff.mpr second
      omega
    · have := ih at' at'' (by omega); omega

end Counting

section Frame

variable {node : image.NodeDescriptor} {parent : event.Event} {before out : alloc.vec.Vec event.Event}
  {slot port : Nat} {s s' : image.SwitchState} {q q' : image.SwitchQueueState}
  {next : Option event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor} {rate : U64}

/-- The written row. -/
abbrev Effect.new (_ : Effect x y node parent before out slot port s s' q q' next e rate) : Row Kept :=
  row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s'

theorem advanced_keeps {q q' : image.SwitchQueueState} {packet : image.PacketDescriptor}
    {now rate : U64} {node : event.NodeId} (step : Advanced q packet now rate node q') :
    q'.queue = q.queue ∧ q'.tx_ready_pending = q.tx_ready_pending ∧ q'.in_service = q.in_service ∧
      q'.pfc = q.pfc := by
  unfold Advanced at step
  split at step
  · obtain ⟨_, _, rfl⟩ := step; exact ⟨rfl, rfl, rfl, rfl⟩
  · subst step; exact ⟨rfl, rfl, rfl, rfl⟩

theorem advanced_link {q q' : image.SwitchQueueState} {packet : image.PacketDescriptor}
    {now rate : U64} {node : event.NodeId} (step : Advanced q packet now rate node q') :
    q'.egress_link = q.egress_link := by
  unfold Advanced at step
  split at step
  · obtain ⟨_, _, rfl⟩ := step; rfl
  · subst step; rfl

theorem advanced_tuning {q q' : image.SwitchQueueState} {packet : image.PacketDescriptor}
    {now rate : U64} {node : event.NodeId} (step : Advanced q packet now rate node q') :
    tuningOf q' = tuningOf q := by
  unfold Advanced at step
  split at step
  · obtain ⟨_, _, rfl⟩ := step; rfl
  · subst step; rfl

variable (E : Effect x y node parent before out slot port s s' q q' next e rate)
include E

theorem Effect.rows : (storage sentBits hosts).rows y .switch =
    ((storage sentBits hosts).rows x .switch).set slot
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s') := by
  have eq : y.switch_states.val.mapIdx (row sentBits y.switch_queue_bytes y.switch_pfc_orders y.image) =
      (x.switch_states.val.mapIdx (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)).set slot
        (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s') := by
    rw [E.states, E.bytes, E.orders, E.net]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    by_cases here : slot = i
    · subst here
      by_cases fits : slot < x.switch_states.val.length <;> simp [fits]
    · simp [here]
  exact eq

theorem Effect.old : ((storage sentBits hosts).rows x .switch)[slot]? =
    some (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s) := row_at E.read

theorem Effect.one (one : s.queues.val.length = 1) :
    port = 0 ∧ s.queues.val = [q] ∧ s'.queues.val = [freed q' next] := by
  obtain ⟨zero, shape⟩ := lone one E.found
  exact ⟨zero, shape, by simp [E.queues, shape, zero]⟩

theorem Effect.assigned (assigned : Routing.Inventory x.image x.switch_states.val) :
    Routing.Inventory y.image y.switch_states.val := by
  rw [E.net, E.states]
  exact assigned.write E.read E.found E.queues (advanced_link (q' := q') E.step)

theorem Effect.portAt :
    (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).ports[port]? =
      some (portRow sentBits slot q) := by
  rw [row, List.getElem?_map, E.found]; rfl

theorem Effect.busy' :
    parent.payload.val ∈ (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).committed := by
  rw [Row.committed_eq]
  exact PortRow.committed_iff.mpr
    ⟨_, List.mem_of_getElem? E.portAt, by simp [portRow, E.busy]⟩

theorem Effect.ports :
    (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s').ports =
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).ports.set port
        ((portRow sentBits slot q).finish next.isSome) := by
  obtain ⟨kept, wake, _, ctl⟩ := advanced_keeps E.step
  simp [row, E.queues, List.map_set, portRow, PortRow.finish, freed, kept, wake, waitingPackets, ctl]

theorem Effect.free
    (unique : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).committed.Nodup) :
    (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s').committed =
      (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).committed.erase parent.payload.val := by
  rw [Row.committed_eq] at unique
  rw [Row.committed_eq, Row.committed_eq, E.ports]
  exact PortRow.finish_service E.portAt (by simp [portRow, E.busy]) _ unique

theorem Effect.queue : (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s').queue =
    (row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image slot s).queue := by
  unfold Row.queue
  rw [E.ports]
  exact PortRow.finish_waiting E.portAt _

end Frame

end DispatchProof.SwitchArm
