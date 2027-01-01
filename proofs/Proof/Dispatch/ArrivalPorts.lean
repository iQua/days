import Proof.Dispatch.PortInvariant
import Proof.Dispatch.SwitchLands
import Proof.Dispatch.SwitchReadyBase
import Proof.Dispatch.PacketEnd
import Proof.Dispatch.HostJoin
import Proof.Dispatch.CutStore

/-! # The state of the ports before and after a switch arrival

`lands_handles` holds for every protocol. A protocol supplies its `Landings` and what
the shipped call does to the run (`Touched`), for an arriving packet about which the
run says `Facing`. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open HostArm (linkOf Paths Wired Listed pathsOf kindOf decodes)
open scoped HostArm

/-- The records of a port after the packet `p` joined with the record `r`. -/
def brought {T : Type} (records : Nat → Option T) (p : Nat) (r : Option T) : Nat → Option T :=
  fun k => if k = p then r else records k

/-- **A packet that joins a queue brings its record and its SACK blocks with it.** The LP before this one has
    left them at the port. -/
def _root_.DispatchProof.Model.Landing.bring (l : Landing Kept) (p : Nat) (r : SideRecords) : Landing Kept :=
  match l.place with
  | some _ => { l with rest := { l.rest with records := brought l.rest.records p r.1, options := brought l.rest.options p r.2 } }
  | none => l

/-- **What the call records of the arriving packet `d`**: its arrival, with the mark that the
    switch gave it. A packet that the switch cuts is recorded whole, with the size that is left. A pause frame and a
    credit return leave no record. -/
def _root_.DispatchProof.Model.Landing.notes {T : Type} (l : Landing T) (a : Raw) (d : RustTime.image.PacketDescriptor) :
    List Ledger.Entry :=
  match kindOf d.kind with
  | .pfc _ => []
  | _ => match l.shortened with
    | some size => [.cut d a.key size]
    | none => [.arrived { d with ecn_marked := d.ecn_marked || l.mark } a.key l.ends]

/-- **What the arriving packet `d` becomes in the queue**: it has one bit more at most, or the switch cuts it to the
    header size of the run. -/
def _root_.DispatchProof.Model.Landing.Becomes {S : StateFamily} {T : Type} (image : SimulationImage S) (net : RustTime.image.SimulationImage) (l : Landing T)
    (d d' : RustTime.image.PacketDescriptor) : Prop :=
  match l.shortened with
  | none => d' = { d with ecn_marked := d.ecn_marked || l.mark }
  | some size => Shortened net d d' size ∧ ∃ t, image.trimming = some t ∧ size.val = min t.sizeBytes d.size_bytes.val

/-- **What the run says before an arrival.** The switch at `slot` has row `R`, and the
    event `a` brings the packet with the entry `e`. -/
structure AtQueue (net : RustTime.image.SimulationImage)
    (fix : Fixed Facts SideRecords (Option spray.DecodedPath)) (x : Rust) (a : Raw) (slot : Nat) (R : Row Kept)
    (e : StoreSpec.Entry RustTime.image.PacketDescriptor) : Prop where
  old : ((hostStorage fix.sent).rows x .switch)[slot]? = some R
  unique : R.wire.Nodup
  absent : a.payload.val ∉ R.wire
  kind : a.kind = .RemoteArrival
  phase : a.key.phase.val = 0
  stored : packets x a.payload.val = some e
  id : e.descriptor.id = a.payload
  alive : e.resident.terminal = false
  /-- The packet is as it was sent, and the event has its CE bit. -/
  sent : fix.content a.payload.val a.target.val = some (e.sourceTime, e.descriptor)
  bit : fix.marks a = e.descriptor.ecn_marked
  known : fix.identity a.payload.val = some ((factsOf e.descriptor).original net)
  /-- The record of the packet is here already. -/
  record : HostArm.held x ⟨a.target.val, .switch, slot⟩ a.payload.val = fix.carried a.payload.val a.target.val

structure BeforeArrival (SPRAY : Bool) (net : RustTime.image.SimulationImage)
    (fix : Fixed Facts SideRecords (Option spray.DecodedPath)) (x : Rust) (a : Raw) (slot : Nat) (R : Row Kept)
    (e : StoreSpec.Entry RustTime.image.PacketDescriptor) : Prop extends
    AtQueue net fix x a slot R e where
  /-- The prefix through the incoming channel has already been chosen. -/
  incoming : (factsOf e.descriptor).travels → ∀ v, decodes SPRAY x e.descriptor = ok v →
    Trip.Matches (Trip.Shares net) (.incoming a.target.val) v (pathsOf fix.chosen e.descriptor.id)

structure Facing (SPRAY : Bool) (net : RustTime.image.SimulationImage) (good : Kept → Prop)
    (fix : Fixed Facts SideRecords (Option spray.DecodedPath)) (x : Rust) (a : Raw) (slot : Nat) (R : Row Kept)
    (e : StoreSpec.Entry RustTime.image.PacketDescriptor) : Prop extends
    BeforeArrival SPRAY net fix x a slot R e where
  /-- The path of the packet is the one that the run chose for it. -/
  ways : (factsOf e.descriptor).travels → ∀ v, decodes SPRAY x e.descriptor = ok v → v = pathsOf fix.chosen e.descriptor.id
  good : good R.rest
  named : Named x R.wire
  lines : Lines R.rest R.cursor (seenIn x R.queue)
  clock : Clock R.rest R.wire (seenIn x R.queue ++ onWire x R.busy.toList)
  behind : ∀ wfq, wfqOf R.rest = some wfq → wfq.last_updated_ns.val ≤ a.key.time_ns.val

structure FacingPorts (SPRAY : Bool) (net : RustTime.image.SimulationImage) (good : Kept → Prop)
    (fix : Fixed Facts SideRecords (Option spray.DecodedPath)) (x : Rust) (a : Raw) (slot : Nat) (R : Row Kept)
    (e : StoreSpec.Entry RustTime.image.PacketDescriptor) : Prop extends
    BeforeArrival SPRAY net fix x a slot R e where
  slotRead : fix.slot a = portRead SPRAY net x a
  ports : PerPort good a.key.time_ns.val ((hostStorage fix.sent).table x) R

/-- **What one arrival does to the run.** Row `R` becomes `N`. The packet joins the
    queue with one bit more at most or cut, or it ends. Nothing else of the table changes,
    except that the packet of a control frame enters it. -/
structure ArrivalEffect (image : SimulationImage (family (Role H))) (course : Course) (fits : Facts → Prop)
    (sentBits : SentBits) (x y : Rust) (m : NodeDescriptor) (a : Raw)
    (R N : Row Kept) (e : StoreSpec.Entry RustTime.image.PacketDescriptor) (l : Landing Kept) (seq : U64)
    (blank out : Children) (line : List Nat) (prior : Kept) : Prop where
  old : ((hostStorage sentBits).rows x .switch)[m.stateSlot]? = some R
  own : (hostStorage sentBits).rows y .switch = ((hostStorage sentBits).rows x .switch).set m.stateSlot N
  single : Routing.Inventory y.image y.switch_states.val
  hosts : y.hosts = x.hosts
  segments : y.tcp_sent_segments = x.tcp_sent_segments
  timers : y.superseded_timers = x.superseded_timers
  whole : y.local_node = x.local_node
  net : y.image = x.image
  paths : KeepsPaths x y
  calm : HostArm.Calm x y
  records : ∀ n p, HostArm.held y n p = HostArm.held x n p ∨ HostArm.At n m.kind m.stateSlot ∧ p = a.payload.val
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  start : R.cursor = seq.val
  batch : ∃ last, Batch a seq blank l.rows last out
  within : ∀ i, l.place = some i → i ≤ line.length
  /-- The switch marks only data that joins the queue. -/
  marking : l.mark = true → l.place.isSome ∧ kindOf e.descriptor.kind = .data ∧ l.shortened = none ∧
    image.markAtDeparture m.id = false
  /-- A packet that the switch cuts joins the queue. -/
  cutting : l.shortened ≠ none → l.place.isSome
  /-- A packet that joins may wait. -/
  waits : l.place.isSome → (factsOf e.descriptor).travels
  /-- A packet that joins stays in the table. -/
  joins : l.place.isSome → ∃ d, l.Becomes image x.image e.descriptor d ∧
    packets y a.payload.val = some { e with descriptor := d } ∧ l.seen = some (resident { e with descriptor := d }).seen
  /-- The store saves the size of a cut packet for the sender that still transmits it. -/
  saves : l.shortened ≠ none → saved y.packets a.payload.val =
    if e.resident.transmitters = 0 then saved x.packets a.payload.val else UScalar.cast .U32 e.descriptor.size_bytes
  lengths : ∀ p, p ≠ a.payload.val ∨ l.shortened = none → packets y p ≠ none → saved y.packets p = saved x.packets p
  /-- A packet that does not join ends. -/
  ends : l.place = none → ∃ t, StoreSpec.drop (packets x) a.payload.val false = .ok t ∧
    packets y a.payload.val = t a.payload.val
  other : ∀ p, p ≠ a.payload.val → (∀ c ∈ l.rows, Arrives c.wire → c.wire.payload ≠ p) → packets y p = packets x p
  /-- The call wakes this LP, and it may send one control frame. -/
  sends : ∀ c ∈ l.rows, Woken a c ∨ ∃ d, Allowed image course fits m a seq c d ∧
    packets x d.id.val = none ∧ packets y d.id.val = some ⟨d, some a.key.time_ns.val, ⟨0, false⟩⟩
  /-- A wake names a packet of the queue, or no data. -/
  names : ∀ c ∈ l.rows, Woken a c → c.wire.payload ∈ l.queue a line ∨ (image.packetIdentity c.wire.payload).kind ≠ .data
  alone : ∀ c ∈ l.rows, ∀ d ∈ l.rows, Arrives c.wire → Arrives d.wire → c = d
  wires : HostArm.wiresOf l.rest.queues = HostArm.wiresOf prior.queues
  noted : Completion.Wrote (l.notes a e.descriptor) x y

structure Touched (image : SimulationImage (family (Role H))) (course : Course) (fits : Facts → Prop)
    (sentBits : SentBits) (good : Kept → Prop) (x y : Rust) (m : NodeDescriptor) (a : Raw)
    (R N : Row Kept) (e : StoreSpec.Entry RustTime.image.PacketDescriptor) (l : Landing Kept) (seq : U64)
    (blank out : Children) : Prop extends
    ArrivalEffect image course fits sentBits x y m a R N e l seq blank out R.queue R.rest where
  row : N = Row.one (l.queue a R.queue) R.busy R.sent l.wake R.departed (seq.val + l.rows.length) l.rest
  good : good l.rest
  clock : Clock l.rest N.wire (l.waiting (seenIn x R.queue) ++ onWire x R.busy.toList)
  behind : ∀ wfq, wfqOf l.rest = some wfq → wfq.last_updated_ns.val ≤ a.key.time_ns.val
  lines : Lines l.rest N.cursor (l.waiting (seenIn x R.queue))

structure TouchedPorts (image : SimulationImage (family (Role H))) (course : Course) (fits : Facts → Prop)
    (sentBits : SentBits) (good : Kept → Prop) (x y : Rust) (m : NodeDescriptor) (a : Raw)
    (R N : Row Kept) (e : StoreSpec.Entry RustTime.image.PacketDescriptor) (l : Landing Kept) (seq : U64)
    (blank out : Children) : Prop extends
    ArrivalEffect image course fits sentBits x y m a R N e l seq blank out R.queue R.rest where
  queue : N.queue = l.queue a R.queue
  services : N.committed = R.committed
  marks : PortRow.marked N.ports = PortRow.marked R.ports
  layout : N.layout = R.layout.map (l.install a)
  wake : N.wake = l.firstWake (decode (R := Role H) (k := .switch) ((hostStorage sentBits).table x) R).privateState
  departed : N.departed = R.departed
  cursor : N.cursor = seq.val + l.rows.length
  rest : N.rest = l.rest
  ports : ∀ t : Table, N.queue.map (fun p => (t p).map Resident.seen) = l.waiting (seenIn x R.queue) →
    N.committed.map t.serving = onWire x R.committed → PerPort good a.key.time_ns.val t N

section

variable {SPRAY : Bool} {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}
    {good : Kept → Prop} {course : Course} {fits : Facts → Prop}
    {fix : Fixed Facts SideRecords (Option spray.DecodedPath)} {x y : Rust} {m : NodeDescriptor} {a : Raw} {slot : Nat}
    {R N : Row Kept} {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {l : Landing Kept} {seq : U64}
    {sentBits : SentBits} {blank out : Children}

/-- The existing per-link premises follow by looking at the unique port. -/
theorem FacingPorts.one (F : FacingPorts SPRAY net good fix x a slot R e) (one : R.layout = none)
    (off : Routing.adaptive net = false) :
    Facing SPRAY net good fix x a slot R e := by
  obtain ⟨configured, clock, past, lined⟩ := (perPort_iff (H := H)).mp F.ports
  have clock' := (ClockAt.one (by exact one)).mp clock
  have named := clock'.named
  rw [switch_decode one] at named
  refine { F.toBeforeArrival with
    ways := fun travels v decoded => Trip.unchanged off (F.incoming travels v decoded),
    good := (Configured.one one).mp configured, named := ?_,
    lines := (LinedAt.one (by exact one)).mp lined, clock := ?_,
    behind := (BehindAt.one (by exact one)).mp past }
  · have named : (seenIn x R.queue ++ onWire x R.busy.toList).map _ = (R.queue ++ R.busy.toList).map some := named
    rw [List.map_append, List.map_append] at named
    obtain ⟨front, back⟩ := List.append_inj named (by simp [seenIn])
    unfold Named seenIn Row.wire
    rw [R.committed_one one, List.map_append, List.map_append, List.map_append]
    exact congrArg₂ (· ++ ·) front (onWire_named back)
  · change Clock R.rest R.wire (seenIn x R.queue ++ onWire x R.committed) at clock'
    rw [R.committed_one one] at clock'
    exact clock'

/-- The launch marks of the port in a one-port row. -/
theorem switch_marks (one : R.layout = none) :
    PortRow.marked R.ports = R.busy.toList.filter (fun _ => R.sent) := by
  obtain ⟨_, shape⟩ := R.singleton one
  cases R
  cases shape
  rfl

theorem Touched.one (T : Touched image course fits sentBits good x y m a R N e l seq blank out)
    (one : R.layout = none) : TouchedPorts image course fits sentBits good x y m a R N e l seq blank out := by
  have single : N.layout = none := by rw [T.row]; rfl
  have busy : N.busy = R.busy := by rw [T.row]; rfl
  have rest : N.rest = l.rest := by rw [T.row]; rfl
  refine { T.toArrivalEffect with
    queue := by rw [T.row]; rfl
    services := by rw [N.committed_one single, R.committed_one one, busy]
    marks := by rw [switch_marks single, switch_marks one, busy, T.row]; rfl
    layout := by rw [single, one]; rfl
    wake := by simp only [Landing.firstWake, switch_decode one, Option.isNone_none, Bool.true_or, ite_true]; rw [T.row]; rfl
    departed := by rw [T.row]; rfl
    cursor := by rw [T.row]; rfl
    rest := rest
    ports := ?_ }
  intro t waiting served
  apply (perPort_iff (H := H)).mpr
  refine ⟨(Configured.one single).mpr (rest.symm ▸ T.good), (ClockAt.one (by exact single)).mpr ?_,
    (BehindAt.one (by exact single)).mpr ?_, (LinedAt.one (by exact single)).mpr ?_⟩
  · change Clock N.rest N.wire ((N.queue.map fun p => (t p).map Resident.seen) ++ N.committed.map t.serving)
    rw [rest, waiting, served, R.committed_one one]
    exact T.clock
  · change ∀ w, wfqOf N.rest = some w → _
    rw [rest]; exact T.behind
  · change Lines N.rest N.cursor (N.queue.map fun p => (t p).map Resident.seen)
    rw [rest, waiting]; exact T.lines

theorem switch_sent (old : ((hostStorage sentBits).rows x .switch)[slot]? = some R) :
    PortRow.marked R.ports = R.committed.filter (sentBits .switch slot) := by
  obtain ⟨s, rfl⟩ := row_of old
  rw [Row.committed_eq]
  simp only [row, PortRow.marked_eq, PortRow.committed]
  generalize s.queues.val = qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases eq : q.in_service <;> simp [portRow, PortRow.marks, eq, ih, List.filter_cons]; split <;> rfl

end

end DispatchProof.SwitchReady
