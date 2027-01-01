import Proof.Local.Part
import Proof.Dispatch.Queue
import Proof.Dispatch.SackTable

/-! # What all workers together keep of the serial run

The serial engine handles its events in the order of their keys. So the events before the horizon of a round are a prefix of
its log, and at a barrier all workers together are the serial state `g` after such a prefix, with its pending events.
`Whole` says this. Each clause speaks of one LP and of `g`, but for the messages on the way and the records. So a call for one
LP has to be checked at this LP only ([Turn.lean](Turn.lean)).

Nothing here names the loop of a worker: `Turn` and `Turns` say what its code does to one LP. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.SwitchArm (packets saved)
open DispatchProof.Completion (choiceOf)
open StoreProof (storeView specOf)

/-! ## Where the serial engine has a packet -/

theorem seat_state {h : scalar.HostStore} {i : Nat} {a : Host} (is : seats h i = some a) : (HostArm.states h)[i]? = some a.1 := by
  obtain ⟨s, there, rest⟩ := Option.bind_eq_some_iff.mp is
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp rest
  exact there

/-- The packets that wait at LP `n`. At a switch port that trims, the headers in its second queue are among them. -/
def lines (g : State) (n : Node) : List Nat := match n.kind with
  | .Host => ((HostArm.states g.hosts)[(home n).val]?).elim [] (·.queue.contents.map (·.val))
  | .Switch => (vec g.switch_states (home n).val).elim [] (·.queues.val.flatMap fun u => (DispatchProof.Completion.waitingPackets u).map (·.val))

/-- How many transmissions of packet `q` LP `n` has in service. -/
def serves (g : State) (n : Node) (q : Nat) : Nat := match n.kind with
  | .Host => ((HostArm.states g.hosts)[(home n).val]?).elim 0 fun s => if s.in_service.map (·.val) = some q then 1 else 0
  | .Switch => (vec g.switch_states (home n).val).elim 0 (·.queues.val.countP fun u => u.in_service.map (·.val) = some q)

theorem busy_count (q : Nat) : ∀ us : List image.SwitchQueueState,
    ((us.filterMap (·.in_service)).map (·.val)).count q = us.countP fun u => u.in_service.map (·.val) = some q
  | [] => rfl
  | u :: us => by
    rw [List.filterMap_cons, List.countP_cons, ← busy_count q us]
    cases u.in_service with
    | none => simp
    | some p => simp [List.count_cons]

/-- The event brings a packet to its LP: an arrival, the first packet of a source, or a timer that carries a packet for later. The
    timer of a token does not. `left` are the packets of the image that wait nowhere and that no event brings, as each token. -/
def Brings (left : Nat → Prop) (e : Event) : Prop :=
  e.kind = .remoteArrival ∨ e.kind = .packetArrival ∨ e.kind = .pacingTimer ∧ ¬left e.payload

/-- A place of a packet: it waits at an LP, an event brings it, or it was left over in the image. -/
inductive Place
  | line (n : Nat)
  | way (e : Event)
  | left

/-- Packet `q` is at this place. -/
def At (left : Nat → Prop) (g : State) (pending : List Event) (q : Nat) : Place → Prop
  | .line i => ∃ n ∈ g.image.nodes.val, n.id.val = i ∧ q ∈ lines g n
  | .way e => e ∈ pending ∧ Brings left e ∧ e.payload = q
  | .left => left q

/-- **What holds in the serial engine between two events**, for the state `g` and the pending events. -/
structure Settled (left : Nat → Prop) (g : State) (pending : List Event) : Prop where
  order : CanonicalPending pending
  known : ∀ e ∈ pending, ∃ n ∈ g.image.nodes.val, n.id.val = e.target
  clean : g.superseded_timers.val = []
  /-- A packet that has not ended has exactly one place. -/
  every : ∀ q x, packets g q = some x → x.resident.terminal = false → ∃ s, At left g pending q s
  one : ∀ q s t, At left g pending q s → At left g pending q t → s = t
  stored : ∀ q s, At left g pending q s → ∃ x, packets g q = some x ∧ x.resident.terminal = false
  /-- The entry of a packet counts the transmissions that the LPs have in service. `Whole.counted` says this for a packet without an entry too. -/
  counted : ∀ q x, packets g q = some x → x.resident.transmitters = (g.image.nodes.val.map fun n => serves g n q).sum
  /-- An LP does not transmit a packet that waits there, or that an event has for it. Nobody transmits the packet of a timer, or one
      that starts at a source. -/
  rests : ∀ n ∈ g.image.nodes.val, ∀ q ∈ lines g n, serves g n q = 0
  quiet : ∀ e ∈ pending, e.kind = .remoteArrival ∨ e.kind = .packetArrival ∨ e.kind = .pacingTimer → ∀ n ∈ g.image.nodes.val,
    n.id.val = e.target ∨ e.kind ≠ .remoteArrival → serves g n e.payload = 0
  /-- While a saved length is live, the packet has one transmission, that of the switch before the one that cut it. -/
  single : ∀ q, saved g.packets q ≠ 0#u32 → sent (packets g q) = 1

/-! ## What the workers have -/

/-- What a worker keeps for one LP: its state and its pending events. -/
structure Seat where
  state : State
  events : List Event

/-- An event for another LP, with a copy of its packet, the path choice of the packet, if it has one, in a run with HPCC the telemetry record
    that leaves with the packet, and for an ACK with SACK blocks these blocks. -/
structure Mail where
  event : Raw
  packet : Packet
  choice : Option scalar.SprayPacketEntry
  record : Option scalar.hpcc.OutboundHpccInt
  option : Option image.SackReply

/-- The record of the message is for the LP that gets the message. -/
def Mail.Addressed (f : Mail) : Prop := ∀ r, f.record = some r → r.target = f.event.target

section
variable (m : Mark)

def Mail.shown (f : Mail) : Event := project m f.event

/-- The place is at LP `n`, and `n` knows it: no message on the way has the event, and the packet is pinned at `n` if it was left over. -/
def Here (pin : Nat → Prop) (flight : List Mail) (n : Node) (q : Nat) : Place → Prop
  | .line i => i = n.id.val
  | .way e => e.target = n.id.val ∧ e ∉ flight.map (Mail.shown m)
  | .left => pin q

open Classical in
/-- The pending events of `n`, without those on the way. -/
noncomputable def here (pending : List Event) (flight : List Mail) (n : Node) : List Event :=
  pending.filter fun e => e.target = n.id.val ∧ e ∉ flight.map (Mail.shown m)

/-- The copy in a message is the packet of the serial engine, with its path choice. -/
def Exact (g : State) (f : Mail) : Prop :=
  ∃ x, packets g f.event.payload.val = some x ∧ x.descriptor = f.packet ∧ x.resident.terminal = false ∧ f.choice = picked g.spray f.event.payload.val

open Classical in
/-- The workers together changed the records as the serial engine did since the states `o`. Each made the changes of its LPs, in the same order. -/
def Kept (o : State × (Node → State)) (g : State) (x : Node → Seat) : Prop :=
  ∃ all all' : List (Node × Change), Changed (all.map (·.2)) o.1 g ∧ List.Forall₂ (fun a b => a.1 = b.1 ∧ Same a.2 b.2) all all' ∧
    (∀ c ∈ all', c.1 ∈ g.image.nodes.val) ∧ ∀ n ∈ g.image.nodes.val, Changed ((all'.filter (·.1 = n)).map (·.2)) (o.2 n) (x n).state

/-- A completion for this worker and payload is at the earliest
    pending time, inside the inclusive simulation stop. It has phase
    one, ahead of a service start. -/
def CompletionDue (pending : List Event) (stop : Nat) (n : Node) (q : Nat) : Prop :=
  ∃ b ∈ pending, b.kind = .txComplete ∧ b.target = n.id.val ∧ b.payload = q ∧ b.key.timeNs ≤ stop ∧
    ∀ a ∈ pending, b.key.timeNs ≤ a.key.timeNs

/-- **All workers together are the serial engine.** `x n` is what the worker of LP `n` has for it. The messages in `flight` are sent and
    not merged yet. `pin n` are the packets that this worker pinned at the start of the run, and `o` are the states there. -/
structure Whole (left : Nat → Prop) (pin : Node → Nat → Prop) (o : State × (Node → State)) (g : State) (pending : List Event) (flight : List Mail)
    (x : Node → Seat) : Prop where
  part : ∀ n ∈ g.image.nodes.val, Part n g (x n).state
  /-- The worker of a host has the state of its host. -/
  seated : ∀ n ∈ g.image.nodes.val, n.kind = .Host → seats (x n).state.hosts 0 ≠ none
  clean : ∀ n ∈ g.image.nodes.val, (x n).state.superseded_timers.val = []
  events : ∀ n ∈ g.image.nodes.val, (x n).events = here m pending flight n
  /-- The worker counts the transmissions of its own LP. -/
  counts : ∀ n ∈ g.image.nodes.val, ∀ q, sent (packets (x n).state q) = serves g n q
  /-- A copy that the LP does not transmit is there for a reason: the packet waits there, an event of the LP brings it, or it is pinned. -/
  reason : ∀ n ∈ g.image.nodes.val, ∀ q, Idle (x n).state q → ∃ s, At left g pending q s ∧ Here m (pin n) flight n q s
  /-- The LP has each packet that one of its events brings. -/
  brought : ∀ n ∈ g.image.nodes.val, ∀ e ∈ (x n).events, Brings left e → packets (x n).state e.payload ≠ none
  /-- Each pinned packet is there, and it is the packet of the serial engine. -/
  pins : ∀ n ∈ g.image.nodes.val, ∀ q, pin n q → left q ∧ picked g.spray q = none ∧
    ∃ y, packets (x n).state q = some y ∧ ∀ z, packets g q = some z → y.descriptor = z.descriptor
  /-- A message brings a pending event and an exact copy of its packet. -/
  flies : (flight.map (Mail.shown m)).Nodup ∧ ∀ f ∈ flight, f.shown m ∈ pending ∧ f.event.kind = .RemoteArrival ∧ Exact g f
  books : Kept o g x
  /-- A worker can retain an earlier adaptive choice only during
      the overlap of an arrival with its upstream completion. -/
  earlier : ∀ n ∈ g.image.nodes.val, ∀ q, Earlier g.spray (x n).state.spray q → CompletionDue pending g.image.stop_time_ns.val n q
  /-- No worker can extend the memory table into an unowned slot. -/
  unowned : ∀ i, (∀ n ∈ g.image.nodes.val, n.kind = .Switch → i ≠ (home n).val) →
    memoryAt g.spray i = g.image.spray.bind (·.switches.val[i]?)

/-! ## One event -/

/-- The engine calls the handler of event `a` for LP `n`. `HPCC`, `S`, `F` and `T` are its flags for HPCC, spraying, Swift, and the port options (including reply tables). The call gets no outbox for telemetry, and nothing is said about the list of telemetry that it returns. -/
def Calls (HPCC S F T : Bool) (n : Node) (a : Raw) (l l' : State) (children : List Raw) : Prop :=
  ∃ h cs, scalar.dispatch_target l.image.nodes.deref a = ok (.Ok (n, h)) ∧
    (if F then scalar.TransitionState.dispatch_swift_selected S T l n h a (alloc.vec.Vec.new _) = ok (.Ok (), l', cs)
      else ∃ o, scalar.TransitionState.dispatch_selected HPCC S T l n h a (alloc.vec.Vec.new _) none = ok (.Ok (), l', cs, o)) ∧ children = cs.val

/-- The worker pool chooses its specialization once from the shared image.
    Swift with a spray plan enables the port path even on an image without port options. -/
def workerPorts (im : image.SimulationImage) : Result Bool := do
  let ports ← scalar.port_options im
  if ports then ok true else if im.spray.isSome then scalar.image_has_swift im else ok false

/-- The call of a worker in a run with HPCC. It adds the records `rs` to the outbox of the worker. -/
def Posting (S PORTS : Bool) (n : Node) (a : Raw) (l l' : State) (children : List Raw) (rs : List scalar.hpcc.OutboundHpccInt) : Prop :=
  ∃ h cs out o, scalar.dispatch_target l.image.nodes.deref a = ok (.Ok (n, h)) ∧
    scalar.TransitionState.dispatch_selected true S PORTS l n h a (alloc.vec.Vec.new _) (some out) = ok (.Ok (), l', cs, some o) ∧ o.val = out.val ++ rs ∧ children = cs.val

/-- **The call of a worker, and the records of its messages `fs`.** The serial engine has no outbox: it writes a record into the table of the next LP.
    The worker of a run with HPCC sends each record with a message for this LP. In a run without HPCC there are no records. -/
def Works (HPCC S F PORTS : Bool) (n : Node) (a : Raw) (l l' : State) (children : List Raw) (fs : List Mail) : Prop :=
  if HPCC then ∃ rs, Posting S PORTS n a l l' children rs ∧ rs.Perm (fs.filterMap Mail.record) ∧ ∀ f ∈ fs, f.Addressed
  else Calls false S F PORTS n a l l' children ∧ ∀ f ∈ fs, f.record = none

/-- The flag for Swift of a worker: it looks at the store of the LP, once in a round, and only in a run without HPCC. A run with spraying may have Swift
    senders too (PLB). The serial engine has one flag for the run. -/
def flag (HPCC : Bool) (l : State) : Bool := !HPCC && swifted l

variable (HPCC S F T : Bool)

/-- The engine takes the timers that the call replaced out of the state. -/
def untimed (l : State) : State := { l with superseded_timers := alloc.vec.Vec.new _ }

/-- The pending events without the first one that the timer `t` names. The engine searches the keys with this time, phase and origin. -/
def withdraw (t : scalar.SupersededTimer) (es : List Event) : List Event := es.eraseP fun e =>
  e.kind = .retransmissionTimeout ∧ e.target = t.target.val ∧ e.payload = t.payload.val ∧ e.key.timeNs = t.deadline_ns.val ∧
    e.key.phase = eventPhase .retransmissionTimeout ∧ e.key.originNode = t.target.val

/-- The pending events after a call: without the replaced timers, and with the children. -/
def settle (children : List Raw) (timers : List scalar.SupersededTimer) (es : List Event) : List Event :=
  insertEvents (children.map (project m)) (timers.foldr withdraw es)

/-- A step of the serial engine: the event, the state and the pending events before it, and what the call did. -/
structure Step where
  before : State
  pending : List Event
  parent : Raw
  called : State
  children : List Raw

namespace Step
def timers (s : Step) : List scalar.SupersededTimer := s.called.superseded_timers.val
def after (s : Step) : State := untimed s.called
def next (s : Step) : List Event := settle m s.children s.timers (s.pending.erase (project m s.parent))
/-- The events that the step sends to other LPs. -/
def sent (s : Step) : List Raw := s.children.filter fun b => b.target ≠ s.parent.target
end Step

/-- **The serial steps before `horizon`**, from the state `g` with these pending events. -/
inductive Serial (horizon : Nat) : State → List Event → List Step → State → List Event → Prop
  | over {g es} (late : ∀ e ∈ es, horizon ≤ e.key.timeNs) : Serial horizon g es [] g es
  | step {g es log g' es'} (s : Step) (n : Node) (first : s.before = g ∧ s.pending = es) (least : es.head? = some (project m s.parent))
      (early : s.parent.key.time_ns.val < horizon) (call : Calls HPCC S F T n s.parent g s.called s.children)
      (rest : Serial horizon s.after (s.next m) log g' es') : Serial horizon g es (s :: log) g' es'

/-- The packet table and the table of path choices are in order. The code of the loop alone does not show this after the call of a handler, so
    the definitions below say what the loop does if it holds. -/
def Stored (l : State) : Prop := StoreProof.StoreInv StoreProof.payloadOf l.packets
def Listed (l : State) : Prop := ∀ r, l.spray = some r → StoreProof.StoreInv choiceOf r.packets

/-- The packet `d` enters the table of a worker that does not have it. A worker that has it keeps its copy. -/
def Puts (l l' : State) (d : Packet) : Prop := ∃ ps, l' = { l with packets := ps } ∧ (Stored l → StoreProof.StoreInv StoreProof.payloadOf ps ∧
  (∀ q, specOf storeView ps q = if q = d.id.val ∧ packets l q = none then some ⟨d, none, ⟨0, false⟩⟩ else packets l q) ∧
  ∀ q, saved ps q = saved l.packets q)

/-- The worker hands over the packets of the events for other LPs, one after the other. It keeps the packet `kept`. It reads the path choice of
    each packet in a run with spraying only. `Works` says which records the messages have, and `Takes` which SACK blocks. -/
inductive Hands (kept : Option event.PayloadId) : State → List Raw → List Mail → State → Prop
  | nil (l) : Hands kept l [] [] l
  | cons {l b bs d ps c r o fs l'} (run : scalar.residency.hand_over StoreProof.shippedStore l.packets b.payload (kept = some b.payload) = ok (.Ok d, ps))
      (choice : if S then Listed l → c = picked l.spray b.payload.val else c = none)
      (rest : Hands kept { l with packets := ps } bs fs l') : Hands kept l (b :: bs) (⟨b, d, c, r, o⟩ :: fs) l'

/-- **The TCP SACK blocks and Falcon bitmaps of the messages leave the table of LP `n`**, one after the other. The plain path takes no blocks. The engine takes them
    with the packet. `Hands` changes the packets and this step the port of the LP, so both can be told apart. The serial engine moved the
    blocks to the next LP within the call. -/
inductive Takes (PORTS : Bool) (n : Node) : State → List Mail → State → Prop
  | nil (l) : Takes PORTS n l [] l
  | keep {l f fs l'} (other : (PORTS && HostArm.SackTable.carries f.packet.kind) = false) (bare : f.option = none) (rest : Takes PORTS n l fs l') : Takes PORTS n l (f :: fs) l'
  | take {l f fs o l₁ l'} (is : (PORTS && HostArm.SackTable.carries f.packet.kind) = true) (own : f.option = some o)
      (run : scalar.sack.TransitionState.take_sack l n f.event.payload (HostArm.SackTable.bitmap f.packet.kind) = ok (.Ok o, l₁)) (rest : Takes PORTS n l₁ fs l') : Takes PORTS n l (f :: fs) l'

/-- **A worker handles event `a` for LP `n`.** `W` is its flag for Swift. It calls the handler of the node `k` that it looks up in the image, puts
    the packet of the event back if it is pinned, removes the replaced timers, and then the children: those for `n` go into its own list, the
    others into messages. -/
def Turn (W PORTS : Bool) (pin : Nat → Prop) (n : Node) (a : Raw) (x x' : Seat) (fs : List Mail) : Prop := ∃ l₁ l₂ l₃ kept k cs,
  x.events.head? = some (project m a) ∧ Works HPCC S W PORTS k a x.state l₁ cs fs ∧
  (pin a.payload.val ∧ (∃ d, kept = some d.id ∧ (Stored x.state → ∃ y, packets x.state a.payload.val = some y ∧ y.descriptor = d) ∧ Puts l₁ l₂ d) ∨
    ¬pin a.payload.val ∧ kept = none ∧ l₂ = l₁) ∧
  Hands S kept (untimed l₂) (cs.filter fun b => b.target ≠ n.id) fs l₃ ∧ Takes PORTS n l₃ fs x'.state ∧
  x'.events = settle m (cs.filter fun b => b.target = n.id) l₂.superseded_timers.val (x.events.erase (project m a))

/-- **A worker handles the events of LP `n` before `horizon`** and sends the messages `fs`. -/
inductive Turns (W PORTS : Bool) (horizon : Nat) (pin : Nat → Prop) (n : Node) : Seat → List Mail → Seat → Prop
  | over {x} (late : ∀ e ∈ x.events, horizon ≤ e.key.timeNs) : Turns W PORTS horizon pin n x [] x
  | turn {x a y fs hs z} (early : a.key.time_ns.val < horizon) (turn : Turn m HPCC S W PORTS pin n a x y fs) (rest : Turns W PORTS horizon pin n y hs z) :
      Turns W PORTS horizon pin n x (fs ++ hs) z

/-! ## The messages of a round -/

/-- These records enter the tables of a worker, one after the other. -/
inductive Noted : List scalar.hpcc.OutboundHpccInt → State → State → Prop
  | nil (l) : Noted [] l l
  | cons {r rs l l₁ l'} (one : scalar.TransitionState.install_hpcc_int l r.packet r.record = ok (.Ok (), l₁)) (rest : Noted rs l₁ l') : Noted (r :: rs) l l'

/-- These SACK blocks enter the table of LP `n`, one after the other, each under the number of its packet. -/
inductive Blocks (n : Node) : List (event.PayloadId × image.SackReply) → State → State → Prop
  | nil (l) : Blocks n [] l l
  | cons {b bs l l₁ l'} (one : scalar.sack.TransitionState.put_sack l n b.1 b.2 = ok (.Ok (), l₁)) (rest : Blocks n bs l₁ l') : Blocks n (b :: bs) l l'

/-- The SACK blocks of a message, with the number of its packet. -/
def Mail.blocks (f : Mail) : Option (event.PayloadId × image.SackReply) := f.option.map (f.event.payload, ·)

/-- The path choice `c` enters the table of a worker. -/
def Picks (l l' : State) (c : scalar.SprayPacketEntry) : Prop := ∃ sp, l' = { l with spray := sp } ∧ sp.isSome = l.spray.isSome ∧
  memoryAt sp 0 = memoryAt l.spray 0 ∧ (∀ f, flowed sp f = flowed l.spray f) ∧ (Listed l → (∀ r, sp = some r → StoreProof.StoreInv choiceOf r.packets) ∧
    (∀ p, Archived sp p → Archived l.spray p) ∧
    ∀ q, picked sp q = if q = c.payload.val ∧ l.spray.isSome then some c else picked l.spray q)

/-- These path choices enter, one after the other. -/
inductive Chosen : List scalar.SprayPacketEntry → State → State → Prop
  | nil (l) : Chosen [] l l
  | cons {c cs l l₁ l'} (one : Picks l l₁ c) (rest : Chosen cs l₁ l') : Chosen (c :: cs) l l'

/-- These messages enter, one after the other, each with its packet and its event. -/
inductive Enters : List Mail → Seat → Seat → Prop
  | nil (x) : Enters [] x x
  | cons {f fs x l y} (one : Puts x.state l f.packet) (rest : Enters fs ⟨l, insertEvents [f.shown m] x.events⟩ y) : Enters (f :: fs) x y

/-- The path choices of the messages `fs` enter, in any order, and then their packets and events. -/
def Joins (fs : List Mail) (x y : Seat) : Prop :=
  ∃ cs l, cs.Perm (fs.filterMap Mail.choice) ∧ Chosen cs x.state l ∧ Enters m fs ⟨l, x.events⟩ y

/-- **A worker merges the messages `fs` for its LP `n`**: first all records, in any order, then all path choices, then all SACK blocks, and then the
    packets and events. The blocks change no path choice, so they can come before the choices here. -/
def Merge (n : Node) (fs : List Mail) (x y : Seat) : Prop :=
  ∃ rs l bs l', rs.Perm (fs.filterMap Mail.record) ∧ Noted rs x.state l ∧ bs.Perm (fs.filterMap Mail.blocks) ∧ Blocks n bs l l' ∧ Joins m fs ⟨l', x.events⟩ y

theorem Noted.none {rs : List scalar.hpcc.OutboundHpccInt} {l l' : State} (N : Noted rs l l') (empty : rs = []) : l' = l := by
  cases N with
  | nil => rfl
  | cons => cases empty
theorem Blocks.none {n : Node} {bs : List (event.PayloadId × image.SackReply)} {l l' : State} (B : Blocks n bs l l') (empty : bs = []) : l' = l := by
  cases B with
  | nil => rfl
  | cons => cases empty

theorem no_records {fs : List Mail} (none' : ∀ f ∈ fs, f.record = none) : fs.filterMap Mail.record = [] := List.filterMap_eq_nil_iff.mpr none'
theorem no_blocks {fs : List Mail} (none' : ∀ f ∈ fs, f.option = none) : fs.filterMap Mail.blocks = [] :=
  List.filterMap_eq_nil_iff.mpr fun f mem => by rw [Mail.blocks, none' f mem]; rfl

/-- Messages without a record and without SACK blocks: a merge is only the last part. -/
theorem merge_joins {n : Node} {fs : List Mail} {x y : Seat} (none' : ∀ f ∈ fs, f.record = none) (none'' : ∀ f ∈ fs, f.option = none) : Merge m n fs x y ↔ Joins m fs x y := by
  constructor
  · rintro ⟨rs, l, bs, l', perm, noted, perm', blocks, joins⟩
    rw [no_records none', List.perm_nil] at perm
    rw [no_blocks none'', List.perm_nil] at perm'
    have one := noted.none perm
    have two := blocks.none perm'
    rw [two, one] at joins; exact joins
  · intro joins
    have one : ([] : List scalar.hpcc.OutboundHpccInt).Perm (fs.filterMap Mail.record) := (no_records none') ▸ List.Perm.nil
    have two : ([] : List (event.PayloadId × image.SackReply)).Perm (fs.filterMap Mail.blocks) := (no_blocks none'') ▸ List.Perm.nil
    exact ⟨[], x.state, [], x.state, one, Noted.nil _, two, Blocks.nil _, joins⟩

/-- With the port flag off, or without an ACK carrying blocks, the table stays put. -/
theorem Takes.plain {PORTS : Bool} {n : Node} {fs : List Mail} {l l' : State} (T : Takes PORTS n l fs l') (none' : ∀ f ∈ fs, (PORTS && HostArm.SackTable.carries f.packet.kind) = false) :
    l' = l ∧ ∀ f ∈ fs, f.option = none := by
  induction T with
  | nil => exact ⟨rfl, fun _ mem => absurd mem List.not_mem_nil⟩
  | keep _ bare _ ih =>
    obtain ⟨eq, rest⟩ := ih fun f mem => none' f (.tail _ mem)
    exact ⟨eq, fun f mem => by cases mem with | head => exact bare | tail _ mem => exact rest f mem⟩
  | take is => rw [none' _ List.mem_cons_self] at is; cases is

/-- If the worker cannot take a row of LP `n`, no message has blocks. -/
theorem Takes.lacking {PORTS : Bool} {n : Node} {fs : List Mail} {l l' : State} (T : Takes PORTS n l fs l') (none' : ∀ q bit row l₁, scalar.sack.TransitionState.take_sack l n q bit ≠ ok (.Ok row, l₁)) :
    l' = l ∧ ∀ f ∈ fs, f.option = none := by
  induction T with
  | nil => exact ⟨rfl, fun _ mem => absurd mem List.not_mem_nil⟩
  | keep _ bare _ ih =>
    obtain ⟨eq, rest⟩ := ih none'
    exact ⟨eq, fun f mem => by cases mem with | head => exact bare | tail _ mem => exact rest f mem⟩
  | take _ _ run => exact absurd run (none' _ _ _ _)

end

/-- The timer packet of a queue pair: RoCE, Swift or HPCC. -/
def Paces (k : image.PacketKind) : Prop := k = .RocePacingTimer ∨ k = .SwiftPacingTimer ∨ k = .HpccPacingTimer ∨ k = .FalconPacingTimer

end RoundProof
