import Proof.Dispatch.PathCommit
import Proof.Dispatch.Production
import Proof.Dispatch.Adapter
import Proof.Dispatch.CutCall
import Proof.Dispatch.Model

/-! # Facts of one run

An arm reads facts that its state alone does not determine, such as the CE bit
that an event carried when it was emitted. `Drive.recover` turns a successful
run into a log of its calls, without any premise on the handlers. `tag` reads a
value for each event from that log: from the state after the first call that
emits the event. The log holds Rust values only, so `tag` needs no arm.

`first` reads the value that the run stores first for a packet id, such as its
descriptor. It is the only value the run ever stores for that id, because a new
id is never one that was used before.

`Stage` says that a state occurs in the run, between two calls. Its results are
what an arm needs:

* `Stage.tagged`: the events that a call emits have the tags read after that
  call. It uses only facts of earlier calls, so an arm may use it before its own
  result is known.
* `Stage.known`: a stored packet has the value that the run stored first.
* `Stage.next`: the state after the call occurs in the run too. Here an arm owes
  `Stores`: it changes no stored value and makes new ids with its counter. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

/-- What the store shows of a packet that has not ended: its source time and its descriptor. -/
abbrev Content := Option Nat × RustTime.image.PacketDescriptor

variable {H M A X Y T V W : Type} {S : StateFamily}

/-! ## Values read from the log -/

open Classical in
/-- `value` after the first call that emits an event with `P`, and in the initial
    state `x` if an initial event has `P`. -/
noncomputable def pick (P : Raw → Prop) (value : X → T) (x : X) (events : List Raw)
    (log : List (Visit H M X)) : T :=
  if ∃ e ∈ events, P e then value x else
    ((log.find? fun v => decide (∃ e ∈ v.children.val, P e)).map fun v => value v.shown).getD (value x)

theorem pick_first {P : Raw → Prop} {value : X → T} {x : X} {events : List Raw} {done rest : List (Visit H M X)}
    {v : Visit H M X} (new : ∀ e ∈ events, ¬P e) (first : ∀ u ∈ done, ∀ e ∈ u.children.val, ¬P e)
    {e : Raw} (here : e ∈ v.children.val) (holds : P e) :
    pick P value x events (done ++ v :: rest) = value v.shown := by
  classical
  have none : done.find? (fun v => decide (∃ e ∈ v.children.val, P e)) = none :=
    List.find?_eq_none.mpr fun u mem => by simpa using first u mem
  have no : ¬∃ e ∈ events, P e := fun ⟨e, mem, holds⟩ => new e mem holds
  have yes : ∃ e ∈ v.children.val, P e := ⟨e, here, holds⟩
  simp [pick, no, List.find?_append, none, yes]

theorem pick_initial {P : Raw → Prop} {value : X → T} {x : X} {events : List Raw} {log : List (Visit H M X)}
    {e : Raw} (here : e ∈ events) (holds : P e) : pick P value x events log = value x :=
  ite_eq_left ⟨e, here, holds⟩

theorem pick_const {P : Raw → Prop} {value : X → T} {x : X} {events : List Raw} {log : List (Visit H M X)} {t : T}
    (same : ∀ y, value y = t) : pick P value x events log = t := by
  unfold pick
  split
  · exact same x
  · cases log.find? _ <;> simp [same]

/-- `read y e` after the first call that emits `e`. -/
noncomputable def tag (read : X → Raw → T) (x : X) (events : List Raw) (log : List (Visit H M X)) (e : Raw) : T :=
  pick (· = e) (read · e) x events log

/-- The first value that the run stores for the id `p`, from the initial state `x` on. -/
def first (read : X → Nat → Option T) (x : X) (log : List (Visit H M X)) (p : Nat) : Option T :=
  (x :: log.map Visit.shown).findSome? (read · p)

/-- The run stores one value for `p`: the one that an earlier state holds. -/
theorem first_same {read : X → Nat → Option T} {x : X} {done rest : List (Visit H M X)} {p : Nat} {t : T}
    (some' : ∃ z ∈ x :: done.map Visit.shown, read z p ≠ none)
    (all : ∀ z ∈ x :: done.map Visit.shown, ∀ u, read z p = some u → u = t) :
    first read x (done ++ rest) p = some t := by
  have split : x :: (done ++ rest).map Visit.shown = (x :: done.map Visit.shown) ++ rest.map Visit.shown := by simp
  have found : ((x :: done.map Visit.shown).findSome? (read · p)).isSome := by
    obtain ⟨z, mem, is⟩ := some'
    rw [List.findSome?_isSome_iff]; exact ⟨z, mem, Option.isSome_iff_ne_none.mpr is⟩
  obtain ⟨u, eq⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨z, mem, is⟩ := List.exists_of_findSome?_eq_some eq
  rw [first, split, List.findSome?_append, eq, all z mem u is]; rfl

theorem first_new {read : X → Nat → Option T} {x : X} {done rest : List (Visit H M X)} {v : Visit H M X}
    {p : Nat} (new : ∀ z ∈ x :: done.map Visit.shown, read z p = none) {t : T} (here : read v.shown p = some t) :
    first read x (done ++ v :: rest) p = some t := by
  have split : x :: (done ++ v :: rest).map Visit.shown =
      (x :: done.map Visit.shown) ++ v.shown :: rest.map Visit.shown := by simp
  rw [first, split, List.findSome?_append, List.findSome?_eq_none_iff.mpr new]
  simp [here]

/-! ## The events and the nodes -/

theorem project_injective {m : Mark} {a b : Raw} (same : project m a = project m b) : a = b := by
  obtain ⟨⟨t, p, o, s⟩, g, k, i⟩ := a
  obtain ⟨⟨t', p', o', s'⟩, g', k', i'⟩ := b
  simp only [project, wire, key, DaysExecutor.Event.mk.injEq, DaysExecutor.EventKey.mk.injEq] at same
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, _⟩ := same
  cases UScalar.eq_of_val_eq h1
  cases UScalar.eq_of_val_eq h2
  cases UScalar.eq_of_val_eq h3
  cases UScalar.eq_of_val_eq h4
  cases UScalar.eq_of_val_eq h5
  cases UScalar.eq_of_val_eq h7
  cases kind_injective h6
  rfl

theorem descriptor_injective {m n : Descriptor} (same : descriptor m = descriptor n) : m = n := by
  obtain ⟨i, k, s⟩ := m
  obtain ⟨i', k', s'⟩ := n
  simp only [descriptor, NodeDescriptor.mk.injEq] at same
  obtain ⟨h1, h2, h3⟩ := same
  cases UScalar.eq_of_val_eq h1
  cases UScalar.eq_of_val_eq h3
  cases k <;> cases k' <;> first | rfl | cases h2

theorem handler_injective {h g : model.TransitionHandler} (same : handler h = handler g) : h = g := by
  cases h <;> cases g <;> first | rfl | cases same

/-- The queue holds one least eligible event. -/
theorem least_unique {eligible : Event → Prop} {pending : List Event} {a b : Event}
    (canonical : CanonicalPending pending) (left : IsLeastEligible eligible a pending)
    (right : IsLeastEligible eligible b pending) : a = b := by
  exact List.inj_on_of_nodup_map (keys_nodup canonical) left.1 right.1
    (EventKey.le_antisymm (left.2.2 b right.1 right.2.1) (right.2.2 a left.1 left.2.1))

/-! ## The driver's own operations -/

/-- **What the shipped driver does around a call.** `dispatch_into` clears the
    children buffer first, so its result does not depend on the old contents.
    `take_timers_into` hands over the timer buffer and leaves it empty. -/
structure Reuses (d : Driver A X Y) (held : X → List scalar.SupersededTimer) (clear : X → X) : Prop where
  dispatch : ∀ {x n h a old old' y y' out out'}, d.ops.dispatch_into x n h a old = ok (.Ok (), y, out) →
    d.ops.dispatch_into x n h a old' = ok (.Ok (), y', out') → y = y' ∧ out = out'
  take : ∀ {y prev z next}, d.ops.take_timers_into y prev = ok (z, next) → z = clear y ∧ next.val = held y
  idle : ∀ {x}, held x = [] → clear x = x
  cleared : ∀ y, held (clear y) = []

/-! ## What is read from the states of a run -/

/-- **What the run facts read from a Rust state.** `still` is a fact that no call
    changes, such as the image. `identity` is what the run fixes of a stored packet,
    `queued` says that such a packet may wait in a queue, `given` what the image says
    of its own packets, and `fits` what the maker of a new packet owes. `chosen` is the path
    of a stored packet, once the run has chosen it, and `noted` says that the sprayer has
    a choice on record for the packet. `spent` says that the sprayer dropped the choice
    of a packet and still lists it. `record` is what an LP holds
    for a packet. `counter` counts the packet ids of an LP. `listed` says that the table of
    sent segments has the packet, and `once` that it has each packet once. -/
structure Reads (S : StateFamily) (X T V W : Type) where
  /-- What the run says of its own flags. No state is needed. -/
  mode : Prop := True
  /-- IDs allocated in the image, including TCP attempts only in the sent ledger. -/
  reserved : Nat → Prop := fun _ => False
  timers : X → List scalar.SupersededTimer
  still : X → Prop
  mark : X → Nat → Bool
  /-- Label at the receiver and port selected by the parent at a switch. -/
  observe : X → Raw → Option U32 × Nat
  identity : X → Nat → Option T
  /-- The stored copy, even if a transmitter still holds a terminal entry. -/
  header : X → Nat → Prop
  recorded : ∀ {x p}, header x p → identity x p ≠ none
  queued : T → Prop
  given : T → Prop
  fits : T → Prop
  chosen : X → Nat → Option W
  /-- In adaptive mode the route may still change beyond a given hop. -/
  agreement : Trip.Agreement W := fun _ _ _ => False
  stored : ∀ {x p}, chosen x p ≠ none → identity x p ≠ none
  noted : X → Nat → Prop
  spent : X → Nat → Prop
  record : X → NodeDescriptor → Nat → V
  /-- The record of a packet for which an LP holds none. -/
  blank : V
  /-- `none` also for a packet that has ended. -/
  content : X → Nat → Option Content
  /-- What a timer carries: an unmarked packet. -/
  bare : Content → Prop
  present : ∀ {x p c}, content x p = some c → identity x p ≠ none
  shows : ∀ {x p c}, content x p = some c → mark x p = c.2.ecn_marked
  counter : ∀ {k : NodeKind}, RoleState S k → Nat
  once : X → Prop
  listed : X → Nat → Prop

/-- **What each arm owes about the packets that stay.** A pending arrival or timer holds a packet as
    a queue does. At the end of a run the store has the packets that are held, and no others. -/
structure Resides (image : SimulationImage S) (reads : Reads S X T V W) (x y : X) (s : MachineState S)
    (n : NodeDescriptor) (e : Event) (r : TransitionResult S n.kind) : Prop where
  /-- A packet that waits after the call has not ended. -/
  waits : (∀ p ∈ (s.localState n).serviceQueue, reads.content x p ≠ none) →
    ∀ p ∈ r.nextState.serviceQueue, reads.content y p ≠ none
  /-- A packet that waited here, that the event brought, or that was not stored has ended, unless
      the call puts it into a queue, on a link or into a timer. -/
  ends : ∀ p, p ∈ (s.localState n).serviceQueue ∨ (Arrives e ∨ Books image e) ∧ e.payload = p ∨
      reads.content x p = none → reads.content y p ≠ none →
    p ∈ r.nextState.serviceQueue ∨ ∃ c ∈ r.children, (Arrives c ∨ Books image c) ∧ c.payload = p
  /-- A packet in service was in service before, or the call plans its completion. -/
  serves : ∀ p ∈ r.nextState.committedService,
    p ∈ (s.localState n).committedService ∧ ¬(e.kind = .txComplete ∧ e.payload = p) ∨
      ∃ c ∈ r.children, c.kind = .txComplete ∧ c.target = n.id ∧ c.payload = p
  /-- The packet of a planned completion arrives at the next LP, and not before the completion. -/
  pairs : ∀ c ∈ r.children, c.kind = .txComplete →
    ∃ b ∈ r.children, b.kind = .remoteArrival ∧ b.payload = c.payload ∧ c.key.timeNs ≤ b.key.timeNs
  /-- A wake is due now. -/
  wakes : ∀ c ∈ r.children, c.kind = .txReady → c.key.timeNs = e.key.timeNs
  /-- The table of sent segments has each packet once, and it lists a new packet only if the call
      puts the packet into the queue of a host. -/
  logs : reads.once x → (∀ p, reads.listed x p → Below image reads.counter s p) →
    reads.once y ∧ ∀ p, reads.listed y p → reads.listed x p ∨ p ∈ r.nextState.serviceQueue ∧ n.kind = .host

/-- **The call builds the packet `p` and sends it at once.** The packet is new, its transmission starts here in
    this call, and it has its path. It never waits in the queue. -/
structure Direct (image : SimulationImage S) (reads : Reads S X T V W) (y : X) (s : MachineState S)
    {n : NodeDescriptor} (r : TransitionResult S n.kind) (p : Nat) : Prop where
  serves : p ∈ r.nextState.committedService
  unused : Unused image s p
  known : ∃ t, reads.identity y p = some t ∧ reads.queued t
  path : reads.chosen y p ≠ none

/-- **What each arm owes about its call from `x` to `y`** at LP `n`, for event `e`,
    besides its effect on the machine. An LP makes new packet ids with its
    `counter`. -/
structure Stores (image : SimulationImage S) (course : Course) (reads : Reads S X T V W) (x y : X) (s : MachineState S)
    (n : NodeDescriptor) (e : Event) (r : TransitionResult S n.kind) : Prop where
  grows : reads.counter (s.localState n) ≤ reads.counter r.nextState
  /-- A stored packet was there before the call, or its id is new and it fits. -/
  kept : ∀ p t, reads.identity y p = some t → reads.identity x p = some t ∨
    p % image.nodes.length = n.id ∧ reads.counter (s.localState n) ≤ p / image.nodes.length ∧
      p / image.nodes.length < reads.counter r.nextState ∧ reads.fits t
  still : reads.still y
  /-- Only an arrival may refine a path, preserving all earlier hops. -/
  chosen : ∀ p w, reads.chosen x p = some w → reads.identity y p ≠ none →
    Trip.Update reads.agreement course e p w (reads.chosen y p)
  /-- Only a packet that joins the queue, or that is sent at once, gets a path choice. -/
  noted : ∀ p, reads.noted y p → reads.noted x p ∨ p ∈ r.nextState.serviceQueue ∨ Direct image reads y s r p
  /-- The choice of a packet is dropped only when the packet leaves the store. -/
  spent : ∀ p, reads.spent y p → reads.spent x p ∨
    reads.noted x p ∧ (reads.identity y p ≠ none → reads.identity x p = none)
  /-- A packet that joins the queue may wait there, and its path is chosen. -/
  queued : ∀ p ∈ r.nextState.serviceQueue, p ∈ (s.localState n).serviceQueue ∨
    (∃ t, reads.identity y p = some t ∧ reads.queued t) ∧ reads.chosen y p ≠ none ∧
      (n.kind = .host ∨ e.kind = .remoteArrival ∧ e.payload = p)
  /-- The record of `p` at `m` changes only if `p` waits or arrives here, or if the
      call sends `p` to `m`. -/
  records : ∀ m ∈ image.nodes, ∀ p, reads.record y m p = reads.record x m p ∨
    m = n ∧ (p ∈ r.nextState.wireCopies ∨ Arrives e ∧ e.payload = p) ∨
    ∃ c ∈ r.children, Arrives c ∧ c.payload = p ∧ c.target = m.id
  /-- The content of a packet changes only if it waited or arrives here, if it is new,
      or if the event is its timer. -/
  content : ∀ p, reads.content y p = reads.content x p ∨ p ∈ (s.localState n).serviceQueue ∨
    Arrives e ∧ e.payload = p ∨ ¬Below image reads.counter s p ∨ Books image e ∧ e.payload = p
  /-- A packet that the call sends has not ended. -/
  sends : ∀ c ∈ r.children, Arrives c → reads.content y c.payload ≠ none
  /-- Neither has a packet for which the call sets a timer. The packet of the event stays as
      it is, if the call sets its timer once more. -/
  carries : ∀ c ∈ r.children, Books image c → ∃ u, reads.content y c.payload = some u ∧ reads.bare u ∧
    (Books image e → c.payload = e.payload → reads.content x e.payload = some u)
  /-- A packet of the service lane that the call sends over a link waited in the queue, or it is new. -/
  flies : ∀ c ∈ r.children, c.kind = .remoteArrival → (c.payload ∈ (s.localState n).serviceQueue ∨
    (image.packetIdentity c.payload).kind.deliveryLane ≠ some .service) ∨ Direct image reads y s r c.payload
  resides : Resides image reads x y s n e r
  /-- A retained header cannot become an intact copy. -/
  unchanged : ∀ p, reads.header x p → reads.identity y p ≠ none → reads.header y p
  /-- A new header is the arriving packet itself, queued at this switch. -/
  shortened : ∀ p, reads.header y p → reads.header x p ∨
    p = e.payload ∧ n.kind = .switch ∧ e.kind = .remoteArrival ∧
    (image.packetIdentity p).kind = .data ∧ image.trimming ≠ none ∧ p ∈ r.nextState.serviceQueue
  portUse : CutHistory.PortUse image n e (s.localState n) r

/-- The CE bit of an event: the bit that `y` stores for its packet, if the event
    carries one. -/
def Reads.bit (reads : Reads S X T V W) (y : X) (e : Raw) : Bool :=
  match e.kind with
  | .TxComplete | .RemoteArrival | .PacketArrival => reads.mark y e.payload.val
  | _ => false

/-- **The values that a run fixes**: the mark of each event, the CE bit of a
    packet in service at an LP, the identity and the chosen path of a packet, and
    the record with which a packet arrives at an LP. -/
structure Fixed (T V W : Type) where
  marks : Mark
  /-- The choice the receiver reads before the event changes the store. -/
  label : Raw → Option U32
  /-- The queue of the event token. Its scheduler can serve a different packet. -/
  slot : Raw → Nat
  sent : Model.SentBits
  identity : Nat → Option T
  chosen : Nat → Option W
  source : Nat → Option CutSource
  carried : Nat → Nat → V
  content : Nat → Nat → Option Content
  /-- The packet that a timer carries for later. -/
  timed : Nat → Option Content
  /-- The packets of the image. -/
  loaded : Nat → Option Content

def Leaving (m : NodeDescriptor) (p : Nat) (e : Raw) : Prop :=
  e.kind = .TxComplete ∧ e.target.val = m.id ∧ e.payload.val = p

/-- A packet that has yet to join its first queue: a pacing timer carries it, or it
    arrives at its own source. -/
def Early (image : SimulationImage S) (b : Event) : Prop := Books image b ∨ b.kind = .packetArrival

def Coming (m : NodeDescriptor) (p : Nat) (e : Raw) : Prop :=
  (e.kind = .RemoteArrival ∨ e.kind = .PacketArrival) ∧ e.target.val = m.id ∧ e.payload.val = p

/-- A timer with the payload `p`. -/
def Clocked (p : Nat) (e : Raw) : Prop := e.kind = .PacingTimer ∧ e.payload.val = p

/-- **The identity that the run gives the id `p`**: the first packet that it stores
    for `p`, if loaded at the start or newly allocated and fitting. A reserved
    ID absent from the store cannot be assigned by a later call. Every state of a run stores
    only such packets (`Stage.identified`). So the kind of an id says where it comes from,
    before any arm is proved: no handler makes a timer token, so each token is loaded. -/
noncomputable def identified (reads : Reads S X T V W) (x : X) (log : List (Visit H M X)) (p : Nat) : Option T :=
  open Classical in (first reads.identity x log p).filter fun t => reads.identity x p = some t ∨ ¬reads.reserved p ∧ reads.fits t

theorem identified_iff {reads : Reads S X T V W} {x : X} {log : List (Visit H M X)} {p : Nat} {t : T} :
    identified reads x log p = some t ↔
      first reads.identity x log p = some t ∧ (reads.identity x p = some t ∨ ¬reads.reserved p ∧ reads.fits t) := by
  simp [identified, Option.filter_eq_some_iff]

theorem identified_source {reads : Reads S X T V W} {x : X} {log : List (Visit H M X)} {p : Nat} {t : T}
    (known : identified reads x log p = some t) : reads.identity x p = some t ∨ reads.fits t :=
  (identified_iff.mp known).2.imp_right (·.2)

/-- **The choice for `p`, if the state `z` can occur in the run**: it keeps the invariant, and `p` is the
    packet that the run fixed. So a fixed choice is one of the image's fabric. -/
noncomputable def fixedChoice (reads : Reads S X T V W) (x : X) (log : List (Visit H M X)) (z : X) (p : Nat) : Option W :=
  open Classical in if reads.still z ∧ reads.identity z p = identified reads x log p then reads.chosen z p else none

theorem fixedChoice_iff {reads : Reads S X T V W} {x z : X} {log : List (Visit H M X)} {p : Nat} {w : W} :
    fixedChoice reads x log z p = some w ↔
      (reads.still z ∧ reads.identity z p = identified reads x log p) ∧ reads.chosen z p = some w := by
  unfold fixedChoice; split <;> simp_all

/-- The path actually used for the run. Only commitments from the
    established part of the run are used to reason about the next call. -/
noncomputable def chosenRoute (image : SimulationImage S) (reads : Reads S X T V W)
    (x : X) (events : List Raw) (log : List (Visit H M X)) (p : Nat) : Option W :=
  Trip.resolve image reads.chosen (fixedChoice reads x log) reads.agreement x events log p

theorem chosenRoute_source {image : SimulationImage S} {reads : Reads S X T V W}
    {x : X} {events : List Raw} {log : List (Visit H M X)} {p : Nat} {w : W}
    (eq : chosenRoute image reads x events log p = some w) :
    ∃ z ∈ x :: log.map Visit.shown, fixedChoice reads x log z p = some w :=
  Trip.source eq

theorem chosenRoute_initial {image : SimulationImage S} {reads : Reads S X T V W}
    {x : X} {events : List Raw} {log : List (Visit H M X)} {p : Nat} {w : W}
    (ok : fixedChoice reads x log x p = some w) :
    ∃ u, chosenRoute image reads x events log p = some u ∧
      ∀ k, (Trip.initial image x events).asks p k → Trip.Matches reads.agreement k w u :=
  Trip.resolve_initial ok (fixedChoice_iff.mp ok).2


/-! ## The packets that stay in the store -/

/-- **A packet of the image that goes nowhere**: `new` stored it, it waits in no queue, and no arrival
    and no timer brings it. A timer token is one, and so is a TCP segment that was lost before a cut. -/
def Spare (image : SimulationImage S) (reads : Reads S X T V W) (x₀ : X) (p : Nat) : Prop :=
  reads.content x₀ p ≠ none ∧ (∀ m ∈ image.nodes, ∀ v, stateAt? image m = some v → p ∉ v.serviceQueue) ∧
    ∀ b ∈ image.initialEvents, Arrives b ∨ Books image b → b.payload ≠ p

/-- **What the run says about the packets that a later run needs.** `left` are the packets of the image
    that wait nowhere and come nowhere at the start. They stay as they are. Each other packet that the
    store has, and that has not ended, waits in a queue or comes with a pending event. -/
structure Residing (image : SimulationImage S) (reads : Reads S X T V W) (cut : Option Nat) (left : Nat → Prop) (x₀ x : X)
    (s : MachineState S) : Prop where
  waits : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue, reads.content x p ≠ none
  ends : ∀ p, reads.content x p ≠ none → (∃ m ∈ image.nodes, p ∈ (s.localState m).serviceQueue) ∨
    (∃ b ∈ s.pending, (Arrives b ∨ Books image b) ∧ b.payload = p) ∨ left p
  idle : ∀ p, left p → reads.content x p = reads.content x₀ p ∧ Below image reads.counter s p ∧
    (∀ m ∈ image.nodes, p ∉ (s.localState m).serviceQueue) ∧ (∀ b ∈ s.pending, Arrives b ∨ Books image b → b.payload ≠ p) ∧
      ∀ b ∈ s.pending, b.kind = .txComplete → b.payload = p → b.ecnMarked = image.initialCE p
  serves : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).committedService,
    ∃ b ∈ s.pending, b.kind = .txComplete ∧ b.target = m.id ∧ b.payload = p
  /-- The packet of a completion that is not due arrives later, with the CE bit of the completion. -/
  pairs : ∀ b ∈ s.pending, b.kind = .txComplete → ¬FelSpec.Eligible image.stopTimeNs cut b →
    left b.payload ∨ ∃ c ∈ s.pending, c.kind = .remoteArrival ∧ c.payload = b.payload ∧ b.key.timeNs ≤ c.key.timeNs ∧
      c.ecnMarked = b.ecnMarked
  /-- Each wake is due before the run ends. -/
  wakes : ∀ b ∈ s.pending, b.kind = .txReady → FelSpec.Eligible image.stopTimeNs cut b
  logs : reads.once x ∧ ∀ p, reads.listed x p → Below image reads.counter s p

/-- **Every arm keeps `Residing`.** -/
theorem Residing.step {image : SimulationImage S} {reads : Reads S X T V W} {cut : Option Nat} {left : Nat → Prop} {x₀ x y : X}
    {s : MachineState S} {n : NodeDescriptor} {e : Event} {r : TransitionResult S n.kind} {course : Course}
    (held : Residing image reads cut left x₀ x s) (ids : UniqueNodeIds image) (canonical : CanonicalPending s.pending)
    (member : n ∈ image.nodes) (home : n.id = e.target) (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs cut) e s.pending)
    (booked : Booked image reads.counter s) (stored : ∀ p, reads.identity x p ≠ none → Below image reads.counter s p)
    (stores : Stores image course reads x y s n e r) (resides : Resides image reads x y s n e r)
    (moves : Moves image reads.counter course s n e r)
    (marked : ∀ c ∈ r.children, c.ecnMarked = emittedMark (serviceSnapshot image n e (s.localState n) r) c) :
    Residing image reads cut left x₀ y (materializeScalarResult image n e r s) := by
  let s' := materializeScalarResult image n e r s
  have here : s'.localState n = r.nextState := by simp [s', materializeScalarResult]
  have away : ∀ m, m ≠ n → s'.localState m = s.localState m := fun m ne => by simp [s', materializeScalarResult, ne]
  have after := @pending_after _ image s n e r canonical
  have sent : ∀ c ∈ r.children, c ∈ s'.pending := fun c mem => (mem_insertEvents_iff ..).mpr (.inl mem)
  have stays : ∀ b ∈ s.pending, b ≠ e → b.kind ≠ .retransmissionTimeout → b ∈ s'.pending :=
    fun _ mem ne other => non_timer_stays mem ne other
  have lasting : ∀ {b : Event}, Arrives b ∨ Books image b → b.kind ≠ .retransmissionTimeout := by
    rintro b ((kind | kind) | is) eq
    · rw [kind] at eq; cases eq
    · rw [kind] at eq; cases eq
    · rw [is.1] at eq; cases eq
  have copy : ∀ {m p}, p ∈ (s.localState m).serviceQueue → p ∈ (s.localState m).wireCopies := List.mem_append_left _
  -- A packet of the image that goes nowhere is not touched.
  have calm : ∀ p, left p → p ∉ r.nextState.serviceQueue ∧ ∀ c ∈ r.children, Arrives c ∨ Books image c → c.payload ≠ p := by
    intro p is
    obtain ⟨_, below, off, still, _⟩ := held.idle p is
    have quiet : ∀ q, Arrives e ∨ Books image e → q = e.payload → q ≠ p := fun q comes eq same =>
      still e live.1 comes (eq.symm.trans same)
    refine ⟨fun waits => ?_, fun c mem comes same => ?_⟩
    · rcases moves.travels.joins p waits with old | ⟨came, eq⟩ | ⟨unused, _⟩
      · exact off n member old
      · exact quiet p (.inl came) eq rfl
      · rcases moves.joins p waits unused with new | ⟨tick, eq⟩
        · exact new below
        · exact quiet p (.inr tick) eq rfl
    · rcases comes with came | is
      · rcases (moves.travels.leaves c mem came).2 with ⟨old, _⟩ | ⟨unused, _⟩
        · exact off n member (same ▸ old)
        · rcases moves.sends c mem came unused with new | ⟨tick, eq⟩
          · exact new (same ▸ below)
          · exact quiet _ (.inr tick) eq same
      · rcases (moves.books c mem is).1 with ⟨new, _⟩ | ⟨tick, eq⟩
        · exact new (same ▸ below)
        · exact quiet _ (.inr tick) eq same
  refine ⟨fun m declared p waits => ?_, fun p now => ?_, fun p is => ?_, fun m declared p serves => ?_,
    fun b mem done late => ?_, fun b mem wake => ?_, ?_⟩
  · by_cases eq : m = n
    · subst eq
      exact resides.waits (held.waits m member) p (here ▸ waits)
    · rw [away m eq] at waits
      have was := held.waits m declared p waits
      rcases stores.content p with same | there | ⟨came, same⟩ | new | ⟨tick, same⟩
      · rw [same]; exact was
      · -- No packet waits at two LPs.
        have one := (moves.before.queued m declared p waits).1 n member (Ne.symm eq) (copy there)
        have two := (moves.before.queued n member p there).1 m declared eq (copy waits)
        exact absurd one.2.2 (Nat.lt_asymm two.2.2)
      · exact absurd same ((moves.before.queued m declared p waits).2 e live.1 came)
      · exact absurd (moves.known.held m declared p (copy waits)) new
      · exact absurd (copy waits) (same ▸ (booked.unused e live.1 tick).1 m declared)
  · -- Where the packet goes, if the call may have moved it.
    have goes : (p ∈ (s.localState n).serviceQueue ∨ (Arrives e ∨ Books image e) ∧ e.payload = p ∨ reads.content x p = none) →
        (∃ m ∈ image.nodes, p ∈ (s'.localState m).serviceQueue) ∨
          (∃ b ∈ s'.pending, (Arrives b ∨ Books image b) ∧ b.payload = p) ∨ left p := fun came =>
      (resides.ends p came now).elim (fun waits => .inl ⟨n, member, here.symm ▸ waits⟩)
        fun ⟨c, mem, is⟩ => .inr (.inl ⟨c, sent c mem, is⟩)
    by_cases was : reads.content x p = none
    · exact goes (.inr (.inr was))
    · rcases held.ends p was with ⟨m, declared, waits⟩ | ⟨b, mem, comes, same⟩ | is
      · by_cases eq : m = n
        · subst eq; exact goes (.inl waits)
        · exact .inl ⟨m, declared, by rw [away m eq]; exact waits⟩
      · by_cases eq : b = e
        · subst eq; exact goes (.inr (.inl ⟨comes, same⟩))
        · exact .inr (.inl ⟨b, stays b mem eq (lasting comes), comes, same⟩)
      · exact .inr (.inr is)
  · obtain ⟨same, below, off, still, bits⟩ := held.idle p is
    obtain ⟨out, silent⟩ := calm p is
    refine ⟨?_, below.step moves.grows, fun m declared waits => ?_, fun b mem comes => ?_, fun b mem done is => ?_⟩
    · rcases stores.content p with eq | there | ⟨came, eq⟩ | new | ⟨tick, eq⟩
      · exact eq.trans same
      · exact absurd there (off n member)
      · exact absurd eq (still e live.1 (.inl came))
      · exact absurd below new
      · exact absurd eq (still e live.1 (.inr tick))
    · by_cases eq : m = n
      · subst eq; exact out (here ▸ waits)
      · exact off m declared (away m eq ▸ waits)
    · rcases after b mem with new | ⟨old, _⟩
      · exact silent b new comes
      · exact still b old comes
    · rcases after b mem with new | ⟨old, _⟩
      · obtain ⟨_, busy, queued | unused⟩ := moves.starts b new done
        · exact absurd (is ▸ queued) (off n member)
        · rcases moves.travels.serves _ busy with held | ⟨c, child, came, same⟩
          · exact absurd held (unused.1 n member)
          · exact absurd (same.trans is) (silent c child (.inl came))
      · exact bits b old done is
  · by_cases eq : m = n
    · subst eq
      rcases resides.serves p (here ▸ serves) with ⟨old, other⟩ | ⟨c, mem, is⟩
      · obtain ⟨b, inside, done, target, same⟩ := held.serves m member p old
        exact ⟨b, stays b inside (fun eq => other ⟨eq ▸ done, eq ▸ same⟩) (by rw [done]; decide), done, target, same⟩
      · exact ⟨c, sent c mem, is⟩
    · obtain ⟨b, inside, done, target, same⟩ := held.serves m declared p (away m eq ▸ serves)
      refine ⟨b, stays b inside (fun eq' => eq ?_) (by rw [done]; decide), done, target, same⟩
      exact List.inj_on_of_nodup_map ids declared member (target.symm.trans ((congrArg Event.target eq').trans home.symm))
  · rcases after b mem with new | ⟨old, _⟩
    · obtain ⟨c, inside, kind, same, le⟩ := resides.pairs b new done
      exact .inr ⟨c, sent c inside, kind, same, le, by simp [marked b new, marked c inside, emittedMark, kind, done, same]⟩
    · refine (held.pairs b old done late).imp_right fun ⟨c, inside, kind, same, le, bit⟩ =>
        ⟨c, stays c inside (fun eq => ?_) (by rw [kind]; decide), kind, same, le, bit⟩
      exact late (due_before live.2.1 (eq ▸ le))
  · rcases after b mem with new | ⟨old, _⟩
    · exact due_before live.2.1 (resides.wakes b new wake).le
    · exact held.wakes b old wake
  · obtain ⟨once, from'⟩ := resides.logs held.logs.1 held.logs.2
    refine ⟨once, fun p lists => ?_⟩
    rcases from' p lists with old | waits
    · exact (held.logs.2 p old).step moves.grows
    · exact moves.issued.held n member p (by
        have waits := waits.1
        change p ∈ (s'.localState n).wireCopies
        rw [here]; exact List.mem_append_left _ waits)

open Classical in
/-- The last state shown before this event. Taking timers changes neither the label nor the port. -/
noncomputable def beforeEvent (x : X) (log : List (Visit H M X)) (a : Raw) : X :=
  (((log.takeWhile fun v => decide (v.parent ≠ a)).getLast?).map Visit.shown).getD x

private theorem beforeEvent_eq {x : X} {done rest : List (Visit H M X)} {v : Visit H M X}
    (early : ∀ w ∈ done, w.parent ≠ v.parent) :
    beforeEvent x (done ++ v :: rest) v.parent = (done.getLast?.map Visit.shown).getD x := by
  classical
  have eq : (done ++ v :: rest).takeWhile (fun w => decide (w.parent ≠ v.parent)) = done := by
    induction done with
    | nil => simp
    | cons w ws ih =>
      rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using early w List.mem_cons_self),
        ih (fun z mem => early z (List.mem_cons_of_mem _ mem))]
  rw [beforeEvent, eq]

/-- **The values of one run**, read from its log. -/
noncomputable def valuesOf (reads : Reads S X T V W) (image : SimulationImage S) (x : X) (events : List Raw)
    (log : List (Visit H M X)) : Fixed T V W where
  marks := tag reads.bit x events log
  label a := (reads.observe (beforeEvent x log a) a).1
  slot a := (reads.observe (beforeEvent x log a) a).2
  sent k i p :=
    let m := (image.nodes.find? fun m => m.kind = k ∧ m.stateSlot = i).getD ⟨0, k, i⟩
    pick (Leaving m p) (reads.mark · p) x events log
  identity := identified reads x log
  chosen := chosenRoute image reads x events log
  source := cutSource reads.header (tag reads.bit x events log) x log
  carried p id :=
    let m := (image.nodes.find? fun m => m.id = id).getD ⟨id, .host, 0⟩
    pick (Coming m p) (reads.record · m p) x events log
  content p id := pick (Coming ⟨id, .host, 0⟩ p) (reads.content · p) x events log
  timed p := pick (Clocked p) (reads.content · p) x events log
  loaded := reads.content x

/-! ## One state of the run -/

/-- **The state occurs in the run.** The rest of the log starts here, the queue
    there represents the pending events, and each event that was emitted before
    has an allocated key. The ids of all packets stored so far are below the
    counters, and each packet stored now has the values stored first. Every event
    so far is `Gone`. Each arriving packet finds its record at its target. A
    timer that carries a data packet is the only place of that packet. -/
structure Stage (c : Containers H M A) (d : Driver A X Y) (image : SimulationImage S) (clear : X → X)
    (reads : Reads S X T V W) (course : Course) (x₀ : X)
    (events : List Raw) (log : List (Visit H M X)) (x : X) (s : MachineState S) : Prop where
  here : ∃ done rest q y old ts last final, log = done ++ rest ∧
    Calls c d q (clear x) y old ts rest last final ∧ Represents c image q s ∧
    (∀ visit ∈ rest, StorageOK c visit) ∧
    (∀ visit ∈ done, ∀ e ∈ visit.children.val, key e.key ∈ s.allocatedKeys) ∧
    (∀ z ∈ x₀ :: done.map Visit.shown, ∀ p, reads.identity z p ≠ none → Below image reads.counter s p) ∧
    (∀ e, (e ∈ events ∨ ∃ visit ∈ done, e ∈ visit.children.val) →
      Gone image reads.counter course s (wire e false)) ∧
    Trip.Prior reads.chosen reads.agreement (Trip.trace image x₀ events done) (reads.identity x) (reads.chosen x) ∧
    CutHistory image reads.counter course s (parentsOf c.marks done) (emittedBy c.marks done) ∧
    (∀ z ∈ x₀ :: done.map Visit.shown, ∀ p, reads.header z p → reads.identity x p ≠ none → reads.header x p) ∧
    reads.observe x = reads.observe ((done.getLast?.map Visit.shown).getD x₀) ∧
    ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue,
      Trip.Follows reads.agreement (Trip.waiting m) (reads.chosen x p) (chosenRoute image reads x₀ events log p)
  cuts : CutMap image course (cutSource reads.header c.marks x₀ log)
  copies : CutState image s (reads.header x)
  still : reads.still x
  stored : ∀ p, reads.identity x p ≠ none → Below image reads.counter s p
  /-- The LPs issued the ids that the image names. -/
  opening : ∀ p ∈ initialPayloadIds image, Below image reads.counter s p
  /-- A stored packet is one of the image, or it fits. -/
  fits : ∀ p t, reads.identity x p = some t → reads.identity x₀ p = some t ∧ reads.given t ∨ reads.fits t
  known : ∀ p t, reads.identity x p = some t → DispatchProof.identified reads x₀ log p = some t
  chosen : ∀ p w, reads.chosen x p = some w → ∃ u, chosenRoute image reads x₀ events log p = some u ∧ Trip.Matches reads.agreement .origin w u
  initial : ∀ e ∈ events, key e.key ∈ s.allocatedKeys
  booked : Booked image reads.counter s
  waits : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue,
    ∃ t, identified reads x₀ log p = some t ∧ reads.queued t
  flying : ∀ b ∈ s.pending, Arrives b → ∀ m ∈ image.nodes, m.id = b.target →
    reads.record x m b.payload = (valuesOf reads image x₀ events log).carried b.payload m.id
  comes : ∀ b ∈ s.pending, Arrives b → ∃ c, reads.content x b.payload = some c ∧
    (valuesOf reads image x₀ events log).content b.payload b.target = some c ∧ b.ecnMarked = c.2.ecn_marked
  carries : ∀ b ∈ s.pending, Books image b → ∃ u, reads.content x b.payload = some u ∧
    (valuesOf reads image x₀ events log).timed b.payload = some u ∧ reads.bare u
  begins : ∀ b ∈ s.pending, Begins image course b
  /-- A packet of the image that goes nowhere stays as it is, unless a timer carries it for later. -/
  tokens : ∀ p u, reads.content x₀ p = some u → course p = [] → ¬Deferred (image.packetIdentity p).kind →
    reads.content x p = some u
  blank : ∀ m ∈ image.nodes, ∀ p, reads.record x m p ≠ reads.blank →
    Below image reads.counter s p ∧ ∀ b ∈ s.pending, Books image b → b.payload ≠ p
  valid : ∀ b ∈ s.pending, EventMarkValid image b
  /-- A packet of the service lane that is on a link has its path. -/
  arrived : ∀ b ∈ s.pending, b.kind = .remoteArrival →
    (image.packetIdentity b.payload).kind.deliveryLane = some .service →
      Trip.Follows reads.agreement (.incoming b.target) (reads.chosen x b.payload) (chosenRoute image reads x₀ events log b.payload)
  /-- A packet with a path choice was issued, and it has joined a queue. -/
  noted : ∀ p, reads.noted x p → Below image reads.counter s p ∧ ∀ b ∈ s.pending, Early image b → b.payload ≠ p
  /-- A packet with a path choice goes over links in the service lane. -/
  steered : ∀ p, reads.noted x p → ∃ t, identified reads x₀ log p = some t ∧ reads.queued t
  /-- A packet whose choice was dropped is not stored, and its id does not come again. -/
  spent : ∀ p, reads.spent x p → Below image reads.counter s p ∧ reads.identity x p = none
  /-- The packets that the store has now are those that are held. -/
  rests : Residing image reads d.cut (Spare image reads x₀) x₀ x s
  /-- No packet that is a header since the start of the run is in the table of sent segments. -/
  unlisted : ∀ p, reads.listed x p → image.cut p ≠ some .imported
  /-- An old attempt missing at the cut cannot turn into a packet. -/
  vacant : ∀ p, (∀ i, InitialMachine image i → Below image reads.counter i p ∧
      ∀ m ∈ image.nodes, p ∉ (i.localState m).committedService) →
    reads.identity x₀ p = none → ¬reads.listed x₀ p →
    Below image reads.counter s p ∧ reads.identity x p = none ∧ ¬reads.listed x p ∧
      ∀ m ∈ image.nodes, p ∉ (s.localState m).committedService
  reserved : ∀ p, reads.reserved p → Below image reads.counter s p

variable {c : Containers H M A} {d : Driver A X Y} {image : SimulationImage S} {clear : X → X}
  {reads : Reads S X T V W} {course : Course} {x₀ : X}
  {events : List Raw} {log : List (Visit H M X)}
  {x y : X} {s : MachineState S} {n : Descriptor} {h : model.TransitionHandler} {a : Raw} {old out : Children}

/-- The hypotheses that every arm has about its own call. -/
structure Call (d : Driver A X Y) (image : SimulationImage S) (marks : Mark)
    (held : X → List scalar.SupersededTimer) (x y : X) (s : MachineState S) (n : Descriptor)
    (h : model.TransitionHandler) (a : Raw) (old out : Children) : Prop where
  wf : MachineWellFormed image s
  empty : held x = []
  least : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) s.pending
  node : descriptor n ∈ image.nodes
  owner : (descriptor n).id = a.target.val
  role : handler h = ((descriptor n).kind, kind a.kind)
  ran : d.ops.dispatch_into x n h a old = ok (.Ok (), y, out)

/-- **The call is the next call of the log.** -/
theorem Stage.found (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (ids : UniqueNodeIds image) (call : Call d image c.marks reads.timers x y s n h a old out) :
    ∃ done rest q popped mid after' y' last final,
      log = done ++ (⟨q, mid, y, a, out⟩ : Visit H M X) :: rest ∧
      Check c q image.stopTimeNs d.cut true ∧ Pop c q a popped ∧
      (∃ requests, requests.val = reads.timers y ∧ Retirements c popped requests.val mid ∧
        Calls c d after' (clear y) y' out requests rest last final) ∧
      Drain c mid out.val after' ∧ Represents c image q s ∧
      StorageOK c (⟨q, mid, y, a, out⟩ : Visit H M X) ∧ (∀ visit ∈ rest, StorageOK c visit) ∧
      (∀ visit ∈ done, ∀ e ∈ visit.children.val, key e.key ∈ s.allocatedKeys) ∧
      (∀ z ∈ x₀ :: done.map Visit.shown, ∀ p, reads.identity z p ≠ none → Below image reads.counter s p) ∧
      (∀ e, (e ∈ events ∨ ∃ visit ∈ done, e ∈ visit.children.val) →
        Gone image reads.counter course s (wire e false)) ∧
      Trip.Prior reads.chosen reads.agreement (Trip.trace image x₀ events done) (reads.identity x) (reads.chosen x) ∧
      CutHistory image reads.counter course s (parentsOf c.marks done) (emittedBy c.marks done) ∧
      (∀ z ∈ x₀ :: done.map Visit.shown, ∀ p, reads.header z p → reads.identity x p ≠ none → reads.header x p) ∧
      reads.observe x = reads.observe ((done.getLast?.map Visit.shown).getD x₀) ∧
    ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue,
      Trip.Follows reads.agreement (Trip.waiting m) (reads.chosen x p) (chosenRoute image reads x₀ events log p) := by
  obtain ⟨done, rest, q, y0, old0, ts, last, final, split, calls, start, memory, before⟩ := stage.here
  rw [reuse.idle call.empty] at calls
  cases calls with
  | done guard =>
    rw [stop] at guard
    exact absurd call.least.2.1 (stopped c start.model start.size guard _ call.least.1)
  | @step _ _ _ _ _ a' popped n' h' shown children y' next requests mid out' rest' _ _
      guard pop select invoke observe take retire insert tail =>
    rw [stop] at guard
    have storage := memory _ List.mem_cons_self
    obtain ⟨_, live, _⟩ := selected c start.model start.size guard pop
    obtain rfl := project_injective (least_unique start.machine.1 call.least live)
    obtain ⟨member, owner, _, branch⟩ := dispatch_target select
    have same : descriptor n = descriptor n' :=
      List.inj_on_of_nodup_map ids call.node (nodes ▸ List.mem_map.mpr ⟨n', member, rfl⟩)
        (call.owner.trans owner.symm)
    obtain rfl := descriptor_injective same
    obtain rfl := handler_injective (call.role.trans branch.symm)
    obtain ⟨rfl, rfl⟩ := reuse.dispatch call.ran invoke
    obtain ⟨rfl, taken⟩ := reuse.take take
    exact ⟨done, rest', q, popped, mid, out', y', last, final, split, guard, pop, ⟨requests, taken, retire, tail⟩,
      insert, start, storage, fun v mem => memory v (List.mem_cons_of_mem _ mem), before⟩

/-- **What the call knows of the cut.** An earlier occurrence of a
header is impossible both for a fresh ID and for a stored intact packet. -/
theorem Stage.cutCall (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (call : Call d image c.marks reads.timers x y s n h a old out) :
    CutCall image course (cutSource reads.header c.marks x₀ log) s (descriptor n) (project c.marks a)
      (out.val.map (project c.marks)) (reads.header x) (reads.header y)
      (fun p => reads.identity x p ≠ none ∨ ¬Below image reads.counter s p) := by
  obtain ⟨done, rest, q, _, mid, _, _, _, _, split, _, _, _, _, _, _, _, _, past, _, _, history, stayed, _⟩ :=
    stage.found reuse nodes stop ids call
  have earlier : ∀ p, reads.identity x p ≠ none ∨ ¬Below image reads.counter s p → ¬reads.header x p →
      ∀ z ∈ x₀ :: done.map Visit.shown, ¬reads.header z p := by
    intro p known whole z inside header
    rcases known with stored | new
    · exact whole (stayed z inside p header stored)
    · exact new (past z inside p (reads.recorded header))
  have stored : Arrives (project c.marks a) → reads.identity x a.payload.val ≠ none := by
    intro came
    obtain ⟨_, held, _⟩ := stage.comes _ call.least.1 came
    exact reads.present held
  refine ⟨stage.cuts, stage.copies, history.flight, call.least.1, call.owner, fun h => .inl (stored h),
    ?_, stage.rests.serves, fun p known whole plain =>
      BeforeCut.of_log stage.cuts split (earlier p known whole) plain, ?_, ?_⟩
  · intro m mem p waits
    obtain ⟨u, held⟩ := Option.ne_none_iff_exists'.mp (stage.rests.waits m mem p waits)
    exact .inl (reads.present held)
  · intro on sw remote data enabled whole header
    have site := history.site distinct on stage.booked call.least remote ⟨_, call.node, call.owner, sw⟩ data
    rw [show (descriptor n).id = (project c.marks a).target from call.owner]
    exact stage.cuts.local_cut enabled
      (cutSource_now split (earlier _ (.inl (stored (.inl remote))) whole) header) site
  · intro on sw remote incoming
    rw [show (descriptor n).id = (project c.marks a).target from call.owner]
    exact CutState.placed stage.cuts history call.least.1 remote ⟨_, call.node, call.owner, sw⟩
      (on.flying _ call.least.1 (.inl remote)).1 incoming

/-- **The events that a call emits have the tags read after that call**, once
    their keys are new. -/
theorem Stage.tagged_fresh (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (ids : UniqueNodeIds image) (call : Call d image c.marks reads.timers x y s n h a old out)
    (new : ∀ e ∈ out.val, key e.key ∉ s.allocatedKeys) {B : Type} (value : X → Raw → B) :
    ∀ e ∈ out.val, tag value x₀ events log e = value y e := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, rfl, _, _, _, _, _, _, _, before, _⟩ :=
    stage.found reuse nodes stop ids call
  intro e mem
  have fresh := new e mem
  exact pick_first (P := (· = e)) (value := (value · e)) (v := ⟨q, mid, y, a, out⟩)
    (fun e' old eq => fresh (eq ▸ stage.initial e' old))
    (fun u inside e' old eq => fresh (eq ▸ before u inside e' old)) mem rfl

/-- The same for keys that come from the LP's cursor. -/
theorem Stage.tagged (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (ids : UniqueNodeIds image) (call : Call d image c.marks reads.timers x y s n h a old out)
    (keys : ∀ e ∈ out.val, e.key.origin_node.val = (descriptor n).id ∧
      s.nextOriginSeq (descriptor n).id ≤ e.key.origin_seq.val) {B : Type} (value : X → Raw → B) :
    ∀ e ∈ out.val, tag value x₀ events log e = value y e := by
  refine stage.tagged_fresh reuse nodes stop ids call (fun e mem old => ?_) value
  obtain ⟨owner, later⟩ := keys e mem
  have bound := (call.wf.2.2.1 _ old).1
  change e.key.origin_seq.val < s.nextOriginSeq e.key.origin_node.val at bound
  rw [owner] at bound
  omega

/-- **The CE bit of a started service**: the bit in the table after the call. -/
theorem Stage.sent (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (ids : UniqueNodeIds image) (owned : ExactStateOwnership image)
    (call : Call d image c.marks reads.timers x y s n h a old out) {e : Raw} (mem : e ∈ out.val)
    (kind : e.kind = .TxComplete) (home : e.target.val = (descriptor n).id)
    (waits : e.payload.val ∈ (s.localState (descriptor n)).serviceQueue ∨ ¬Below image reads.counter s e.payload.val) :
    (valuesOf reads image x₀ events log).sent (descriptor n).kind (descriptor n).stateSlot e.payload.val =
      reads.mark y e.payload.val := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, rfl, _, _, _, _, _, _, _, _, _, gone, _⟩ :=
    stage.found reuse nodes stop ids call
  have self : image.nodes.find? (fun m => m.kind = (descriptor n).kind ∧ m.stateSlot = (descriptor n).stateSlot) =
      some (descriptor n) := by
    have found : ∃ m, image.nodes.find?
        (fun m => m.kind = (descriptor n).kind ∧ m.stateSlot = (descriptor n).stateSlot) = some m :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨descriptor n, call.node, by simp⟩)
    obtain ⟨m, hit⟩ := found
    have same : m.kind = (descriptor n).kind ∧ m.stateSlot = (descriptor n).stateSlot := by
      simpa using List.find?_some hit
    rw [hit, private_slot owned (List.mem_of_find?_eq_some hit) call.node same.1 same.2]
  have never : ∀ e', (e' ∈ events ∨ ∃ visit ∈ done, e' ∈ visit.children.val) →
      ¬Leaving (descriptor n) e.payload.val e' := fun e' was ⟨kind', home', same⟩ =>
    (gone e' was).not_served (congrArg EventProof.kind kind') call.node home' (by
      change e'.payload.val ∈ _ ∨ ¬Below image reads.counter s e'.payload.val
      rw [same]; exact waits)
  simp only [valuesOf, self, Option.getD_some]
  exact pick_first (P := Leaving (descriptor n) e.payload.val) (value := (reads.mark · e.payload.val))
    (v := ⟨q, mid, y, a, out⟩) (fun e' old => never e' (.inl old))
    (fun u inside e' old => never e' (.inr ⟨u, inside, old⟩)) mem ⟨kind, home, rfl⟩

/-- **What a call leaves for a packet that it sends** to `m` is what the run fixes for
    its arrival there. No earlier event brings the packet to `m`. -/
theorem Stage.lands (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (call : Call d image c.marks reads.timers x y s n h a old out) {e : Raw} (mem : e ∈ out.val)
    (kind : e.kind = .RemoteArrival ∨ e.kind = .PacketArrival)
    (leaves : e.payload.val ∈ (s.localState (descriptor n)).serviceQueue ∧
      Next course e.payload.val (descriptor n).id e.target.val ∨ ¬Below image reads.counter s e.payload.val ∨ Books image (project c.marks a) ∧ e.payload.val = a.payload.val)
    {m : NodeDescriptor} (home : m.id = e.target.val) {B : Type} (value : X → B) :
    pick (Coming m e.payload.val) value x₀ events log = value y := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, rfl, _, _, _, _, _, _, _, _, _, gone, _⟩ :=
    stage.found reuse nodes stop ids call
  have never : ∀ e', (e' ∈ events ∨ ∃ visit ∈ done, e' ∈ visit.children.val) →
      ¬Coming m e.payload.val e' := by
    rintro e' was ⟨kind', home', same⟩
    have came : Arrives (wire e' false) := kind'.imp (congrArg EventProof.kind) (congrArg EventProof.kind)
    refine (gone e' was).not_sent came distinct call.node call.least.1 ?_
    change e'.payload.val ∈ _ ∧ Next course e'.payload.val _ e'.target.val ∨
      ¬Below image reads.counter s e'.payload.val ∨ Books image (project c.marks a) ∧ e'.payload.val = a.payload.val
    rw [same, home', home]; exact leaves
  exact pick_first (P := Coming m e.payload.val) (value := value)
    (v := ⟨q, mid, y, a, out⟩) (fun e' old => never e' (.inl old))
    (fun u inside e' old => never e' (.inr ⟨u, inside, old⟩)) mem ⟨kind, home.symm, rfl⟩

/-- **The record of a packet that a call sends**: the one at its target after the
    call. -/
theorem Stage.hands (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (call : Call d image c.marks reads.timers x y s n h a old out) {e : Raw} (mem : e ∈ out.val)
    (kind : e.kind = .RemoteArrival ∨ e.kind = .PacketArrival)
    (leaves : e.payload.val ∈ (s.localState (descriptor n)).serviceQueue ∧
      Next course e.payload.val (descriptor n).id e.target.val ∨ ¬Below image reads.counter s e.payload.val ∨ Books image (project c.marks a) ∧ e.payload.val = a.payload.val)
    {m : NodeDescriptor} (member : m ∈ image.nodes) (home : m.id = e.target.val) :
    (valuesOf reads image x₀ events log).carried e.payload.val m.id = reads.record y m e.payload.val := by
  have self : image.nodes.find? (fun k => k.id = m.id) = some m := by
    obtain ⟨k, hit⟩ : ∃ k, image.nodes.find? (fun k => k.id = m.id) = some k :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨m, member, by simp⟩)
    rw [hit, List.inj_on_of_nodup_map ids (List.mem_of_find?_eq_some hit) member (by simpa using List.find?_some hit)]
  simp only [valuesOf, self, Option.getD_some]
  exact stage.lands reuse nodes stop ids distinct call mem kind leaves home (reads.record · m e.payload.val)

/-- **What a call leaves for a new packet that a timer carries** is what the run fixes for it. -/
theorem Stage.timers (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (ids : UniqueNodeIds image)
    (call : Call d image c.marks reads.timers x y s n h a old out) {e : Raw} (mem : e ∈ out.val)
    (kind : e.kind = .PacingTimer) (new : ¬Below image reads.counter s e.payload.val)
    (books : Books image (wire e false)) :
    (valuesOf reads image x₀ events log).timed e.payload.val = reads.content y e.payload.val := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, rfl, _, _, _, _, _, _, _, _, _, gone, _⟩ :=
    stage.found reuse nodes stop ids call
  have never : ∀ e', (e' ∈ events ∨ ∃ visit ∈ done, e' ∈ visit.children.val) → ¬Clocked e.payload.val e' := by
    rintro e' was ⟨kind', same⟩
    refine new (same ▸ (gone e' was).timed ⟨congrArg EventProof.kind kind', ?_⟩)
    change Deferred (image.packetIdentity e'.payload.val).kind
    rw [same]; exact books.2
  exact pick_first (P := Clocked e.payload.val) (value := (reads.content · e.payload.val))
    (v := ⟨q, mid, y, a, out⟩) (fun e' old => never e' (.inl old))
    (fun u inside e' old => never e' (.inr ⟨u, inside, old⟩)) mem ⟨kind, rfl⟩

/-- The run gives a stored packet the identity that it has. -/
theorem Stage.identified (stage : Stage c d image clear reads course x₀ events log x s) {p : Nat} {t : T}
    (held : reads.identity x p = some t) : DispatchProof.identified reads x₀ log p = some t :=
  stage.known p t held

/-- **The identity of a packet that this call makes** is the first that the run stores. -/
theorem Stage.made (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (ids : UniqueNodeIds image)
    (call : Call d image c.marks reads.timers x y s n h a old out) {p : Nat} {t : T}
    (held : reads.identity y p = some t) (new : ¬Below image reads.counter s p) :
    first reads.identity x₀ log p = some t := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, rfl, _, _, _, _, _, _, _, _, past, _⟩ :=
    stage.found reuse nodes stop ids call
  exact first_new (v := ⟨q, mid, y, a, out⟩) (fun z inside => by_contra fun used => new (past z inside p used)) held

/-- **The path of a packet that this call makes** is the first that the run chooses for it. -/
theorem Stage.drew (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (ids : UniqueNodeIds image)
    (call : Call d image c.marks reads.timers x y s n h a old out) (still : reads.still y) {p : Nat} {t : T} {w : W}
    (held : reads.identity y p = some t) (new : ¬Below image reads.counter s p) (fits : reads.fits t)
    (chose : reads.chosen y p = some w) : ∃ u, chosenRoute image reads x₀ events log p = some u ∧ Trip.Matches reads.agreement .origin w u := by
  have settles : fixedChoice reads x₀ log y p = some w := fixedChoice_iff.mpr
    ⟨⟨still, held.trans (identified_iff.mpr ⟨stage.made reuse nodes stop ids call held new,
      .inr ⟨fun inside => new (stage.reserved p inside), fits⟩⟩).symm⟩, chose⟩
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, rfl, _, _, _, _, _, _, _, _, past, _⟩ :=
    stage.found reuse nodes stop ids call
  refine Trip.resolve_new (v := ⟨q, mid, y, a, out⟩) (fun z inside u is => ?_) settles chose
  exact new (past z inside p (reads.stored (by rw [is]; simp)))

/-- **The timer that this call releases is pending**, after the event of the call. The
    rest of the log removes it. -/
theorem Stage.released (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (ids : UniqueNodeIds image)
    (call : Call d image c.marks reads.timers x y s n h a old out)
    {req : Option scalar.SupersededTimer} {r : TransitionResult S (descriptor n).kind}
    (pushed : reads.timers y = req.toList) (request : Request req (project c.marks a) r.supersededTimer)
    (update : TimerAction image (descriptor n) (project c.marks a) (s.localState (descriptor n)) r) :
    TimerUpdateValid image (descriptor n) (project c.marks a) (s.localState (descriptor n)) r s.pending := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, _, guard, pop,
    ⟨requests, taken, retire, _⟩, _, rep, storage, _⟩ := stage.found reuse nodes stop ids call
  obtain ⟨head, _, _, view, good, _⟩ := selected c rep.model rep.size guard pop
  have pending := DispatchProof.released c ⟨_, view, good⟩ (head ▸ rep.machine.1) request
    update.not_expiry (retire.one (taken.trans pushed))
  rw [← head] at pending
  exact ⟨update, pending⟩

/-- **The state after the call occurs in the run.** The premises are the fields
    of `Shown` without `rest`. -/
theorem Stage.next {body : Body S} (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (protocol : Protocol image body)
    (call : Call d image c.marks reads.timers x y s n h a old out) {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {r : TransitionResult S (descriptor n).kind}
    (op : body h (descriptor n) a (c.marks a) (s.localState (descriptor n)) seq rows req r)
    (start : seq.val = s.nextOriginSeq (descriptor n).id) (batch : out.val = rows.map Recorded.event)
    (marked : ∀ row ∈ rows, c.marks row.event = row.marked) (pushed : reads.timers y = req.toList)
    (stores : Stores image course reads x y s (descriptor n) (project c.marks a) r) (distinct : ∀ p, (course p).Nodup)
    (moves : Moves image reads.counter course s (descriptor n) (project c.marks a) r)
    (starts : ∀ b ∈ r.children, b.kind = .remoteArrival →
      (image.packetIdentity b.payload).kind = .data → (project c.marks a).kind = .txReady)
    (marks : c.marks = (valuesOf reads image x₀ events log).marks) :
    Stage c d image clear reads course x₀ events log y
      (materializeScalarResult image (descriptor n) (project c.marks a) r s) := by
  obtain ⟨done, rest, q, popped, mid, after', y', last, final, split, guard, pop,
    ⟨requests, taken, retire, tail⟩, insert, rep, storage, memory, before, past, gone, chose, history, stayed, _, waited⟩ :=
    stage.found reuse nodes stop protocol.laws.ids call
  obtain ⟨blank, stopSeq, output, ret⟩ := protocol.emit op
  let b : Reply :=
    { handler := h, start := seq, initial := blank, records := rows, last := stopSeq,
      output := output, request := req }
  let f : Frame S :=
    { node := descriptor n, parent := project c.marks a,
      input := s.localState (descriptor n), result := r }
  have called : Called image body c.marks s a b f := ⟨call.node, rfl, rfl, start, ret, marked⟩
  obtain ⟨_, _, written⟩ := batch_result ret.batch
  have written : output.val = out.val := by
    change output.val = blank.val ++ rows.map Recorded.event at written
    have empty : blank.val = [] := ret.empty
    rw [written, empty, List.nil_append, batch]
  have removed : Retire c popped b.request mid := retire.one (taken.trans pushed)
  have effects := called.effects protocol rep guard pop removed
  have tick : Dispatch c image body d.cut q s a popped b f :=
    ⟨guard, pop, called, effects,
      publication_space rep guard pop called effects removed (by
        change ∀ layout, c.store.view c.marks mid layout → _ + output.val.length ≤ _
        rw [written]; exact storage.fits)⟩
  have insert : Drain c mid b.output.val after' := by change Drain c mid output.val after'; rw [written]; exact insert
  have model := (iteration protocol.laws rep tick removed insert).2
  rw [committed called] at model
  have keeps : ∀ k ∈ s.allocatedKeys,
      k ∈ (materializeScalarResult image (descriptor n) (project c.marks a) r s).allocatedKeys :=
    fun k mem => List.mem_append_left _ mem
  let s' := materializeScalarResult image (descriptor n) (project c.marks a) r s
  have here : s'.localState (descriptor n) = r.nextState := by simp [s', materializeScalarResult]
  have away : ∀ m, m ≠ descriptor n → s'.localState m = s.localState m :=
    fun m ne => by simp [s', materializeScalarResult, ne]
  have issued : ∀ p, Below image reads.counter s p → Below image reads.counter s' p := by
    intro p below m declared owner
    by_cases eq : m = descriptor n
    · subst eq; rw [here]; exact (below _ declared owner).trans_le stores.grows
    · rw [away m eq]; exact below m declared owner
  have stored : ∀ p, reads.identity y p ≠ none → Below image reads.counter s' p := by
    intro p used
    obtain ⟨t, held⟩ := Option.ne_none_iff_exists'.mp used
    rcases stores.kept p t held with was | ⟨owner, _, new, _⟩
    · exact issued p (stage.stored p (by simp [was]))
    · intro m declared owner'
      obtain rfl : m = descriptor n :=
        List.inj_on_of_nodup_map protocol.laws.ids declared call.node (owner'.trans owner)
      rw [here]; exact new
  have children : output.val.map (project c.marks) = r.children := called.output.1
  have child : ∀ e ∈ out.val, project c.marks e ∈ r.children := fun e mem => by
    rw [← children, written]; exact List.mem_map.mpr ⟨e, mem, rfl⟩
  have states : ∀ z, z ∈ x₀ :: List.map Visit.shown (done ++ [⟨q, mid, y, a, out⟩]) ↔
      z ∈ x₀ :: done.map Visit.shown ∨ z = y := by
    intro z; simp [or_assoc]
  -- An earlier state holds nothing for an id that is new now.
  have fresh : ∀ z ∈ x₀ :: done.map Visit.shown, ∀ p, p % image.nodes.length = (descriptor n).id →
      reads.counter (s.localState (descriptor n)) ≤ p / image.nodes.length → reads.identity z p = none := by
    intro z inside p owner new
    by_contra used
    exact absurd (past z inside p used _ call.node owner.symm) (Nat.not_lt.mpr new)
  have known : ∀ p t, reads.identity y p = some t → DispatchProof.identified reads x₀ log p = some t := by
    intro p t held
    rcases stores.kept p t held with was | ⟨owner, new, _, fits⟩
    · exact stage.known p t was
    · refine identified_iff.mpr ⟨?_, .inr ⟨fun mem => ?_, fits⟩⟩
      · rw [split]
        exact first_new (v := ⟨q, mid, y, a, out⟩) (fun z inside => fresh z inside p owner new) held
      · exact absurd (stage.reserved p mem _ call.node owner.symm) (Nat.not_lt.mpr new)
  have booked := stage.booked.step call.wf.1 call.node call.least.1 moves
  have fits : ∀ p t, reads.identity y p = some t → reads.identity x₀ p = some t ∧ reads.given t ∨ reads.fits t :=
    fun p t held => (stores.kept p t held).elim (stage.fits p t) (.inr ·.2.2.2)
  let current : Visit H M X := ⟨q, mid, y, a, out⟩
  have chose' : Trip.Prior reads.chosen reads.agreement (Trip.trace image x₀ events (done ++ [current]))
      (reads.identity y) (reads.chosen y) := by
    refine Trip.Prior.step (v := current) chose history gone call.least.1 ?_ stores.chosen
    intro z inside p w was still'
    obtain ⟨t, held⟩ := Option.ne_none_iff_exists'.mp still'
    rcases stores.kept p t held with old | ⟨owner, new, _⟩
    · simp [old]
    · exact absurd (fresh z inside p owner new) (reads.stored (by simp [was]))
  have resolved {p : Nat} {w : W} (now : reads.chosen y p = some w) :
      ∃ u, chosenRoute image reads x₀ events log p = some u ∧
        ∀ k, (Trip.visit current).asks p k → Trip.Matches reads.agreement k w u := by
    obtain ⟨t, held⟩ := Option.ne_none_iff_exists'.mp (reads.stored (x := y) (p := p) (by simp [now]))
    have ok : fixedChoice reads x₀ log y p = some w := fixedChoice_iff.mpr
      ⟨⟨stores.still, held.trans (known p t held).symm⟩, now⟩
    unfold chosenRoute
    rw [split] at ok ⊢
    exact Trip.Prior.resolve (v := current) chose' ok now (by simp [held])
  -- The content of a packet in flight stays, because only its next LP may change it.
  have flown : ∀ b ∈ s.pending, b ≠ project c.marks a → Arrives b → reads.content y b.payload = reads.content x b.payload := by
    intro b old other came
    rcases stores.content b.payload with same | waits | ⟨came', same⟩ | new' | ⟨tick, same⟩
    · exact same
    · exact absurd rfl ((moves.before.queued _ call.node _ waits).2 b old came)
    · exact absurd (moves.before.single b old _ call.least.1 came came' same.symm) other
    · exact absurd (moves.known.flying b old came) new'
    · exact absurd same.symm ((stage.booked.unused _ call.least.1 tick).2 b old came)
  have may : ∀ m ∈ image.nodes, ∀ p ∈ (s'.localState m).serviceQueue, ∃ t, DispatchProof.identified reads x₀ log p = some t ∧ reads.queued t := by
    intro m declared p waits
    by_cases eq : m = descriptor n
    · subst eq
      rcases stores.queued p (here ▸ waits) with old | ⟨⟨t, held, may⟩, _⟩
      · exact stage.waits _ declared p old
      · exact ⟨t, known p t held, may⟩
    · exact stage.waits m declared p (away m eq ▸ waits)
  -- A stored packet with an old id was stored before.
  have older : ∀ p, Below image reads.counter s p → reads.identity x p = none → reads.identity y p = none := by
    intro p below gone
    by_contra used
    obtain ⟨t, held⟩ := Option.ne_none_iff_exists'.mp used
    rcases stores.kept p t held with was | ⟨owner, new, _⟩
    · rw [gone] at was; cases was
    · exact absurd (below _ call.node owner.symm) (Nat.not_lt.mpr new)
  have headers : ∀ b ∈ r.children, (project c.marks a).key < b.key ∧ b.key.originNode = (descriptor n).id ∧
      b.key.phase = eventPhase b.kind := by
    intro b mem
    obtain ⟨lt, source, phase, _⟩ := (called.valid effects.channels).2.2.2.2 b mem
    exact ⟨lt, source, phase⟩
  have rests := stage.rests.step protocol.laws.ids call.wf.1 call.node call.owner call.least stage.booked stage.stored
    stores stores.resides moves effects.wire.1.2.2.2.2.2.2.1
  have copies : CutState image s' (reads.header y) := by
    have point := stage.cutCall reuse nodes stop protocol.laws.ids distinct call
    have change := point.change moves.before call.node moves.copies stores.unchanged stores.shortened
    have held : ∀ p, reads.content y p ≠ none → reads.identity y p ≠ none := by
      intro p present
      obtain ⟨_, eq⟩ := Option.ne_none_iff_exists'.mp present
      exact reads.present eq
    refine stage.copies.step stage.cuts moves.before call.wf.1 call.node call.least (fun b mem => (headers b mem).1)
      (protocol.laws.descriptors _ _ _ _ called.transition).2.2 effects.wire change (fun m declared p waits => held p (rests.waits m declared p waits)) ?_
    intro b mem came
    refine held _ ?_
    rcases pending_after call.wf.1 b mem with new | ⟨old, ne⟩
    · exact stores.sends b new came
    · obtain ⟨_, before, _⟩ := stage.comes _ old came
      rw [flown b old ne came, before]; simp
  refine ⟨⟨done ++ [⟨q, mid, y, a, out⟩], rest, after', y', out, requests, last, final, by simp [split], tail,
    model, memory, ?_, ?_, ?_, chose', ?_, ?_, by simp, ?_⟩, stage.cuts, copies, stores.still, stored, fun p mem => issued p (stage.opening p mem), fits, known, ?_,
    fun e mem => keeps _ (stage.initial e mem), booked,
    may, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p on => ?_, ?_, fun p mem => issued p (stage.reserved p mem)⟩
  · intro visit mem e inside
    rcases List.mem_append.mp mem with old | new
    · exact keeps _ (before visit old e inside)
    · obtain rfl := List.mem_singleton.mp new
      exact List.mem_append_right _ (List.mem_map.mpr ⟨project c.marks e, child e inside, rfl⟩)
  · intro z inside p used
    rcases (states z).mp inside with old | rfl
    · exact issued p (past z old p used)
    · exact stored p used
  · intro e was
    have old : (e ∈ events ∨ ∃ visit ∈ done, e ∈ visit.children.val) ∨ e ∈ out.val := by
      rcases was with initial | ⟨visit, inside, child⟩
      · exact .inl (.inl initial)
      · rcases List.mem_append.mp inside with old | new
        · exact .inl (.inr ⟨visit, old, child⟩)
        · obtain rfl := List.mem_singleton.mp new; exact .inr child
    rcases old with old | new
    · exact (gone e old).step distinct call.wf.1 call.node call.least.1 call.owner moves
    · have now := moves.emitted call.node booked (child e new) ((mem_insertEvents_iff ..).mpr (.inl (child e new)))
      exact ⟨now.served, now.came, now.timed⟩
  · have sent : out.val.map (project c.marks) = r.children := written ▸ children
    simp only [parentsOf, emittedBy, List.map_append, List.map_cons, List.map_nil,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, sent]
    exact history.step protocol.laws.ids distinct stage.booked call.wf.1 call.node call.owner call.least moves
      headers stores.resides.pairs starts stores.portUse
  · intro z inside p was held
    rcases (states z).mp inside with old | rfl
    · have before : reads.identity x p ≠ none := by
        intro none
        exact held (older p (past z old p (reads.recorded was)) none)
      exact stores.unchanged p (stayed z old p was before) held
    · exact was
  · intro m declared p waits
    have old' (old : p ∈ (s.localState m).serviceQueue) :
        Trip.Follows reads.agreement (Trip.waiting m) (reads.chosen y p) (chosenRoute image reads x₀ events log p) := by
      obtain ⟨w, u, was, fixed, agree⟩ := waited m declared p old
      obtain ⟨v, live⟩ := Option.ne_none_iff_exists'.mp (rests.waits m declared p waits)
      refine ⟨w, u, (stores.chosen p w was (reads.present live)).other ?_, fixed, agree⟩
      exact fun remote same => (moves.before.queued m declared p old).2 _ call.least.1 (.inl remote) same
    by_cases eq : m = descriptor n
    · subst eq
      rcases stores.queued p (here ▸ waits) with old | ⟨_, now, from'⟩
      · exact old' old
      obtain ⟨w, now⟩ := Option.ne_none_iff_exists'.mp now
      obtain ⟨u, eq, agree⟩ := resolved now
      refine ⟨w, u, now, eq, agree _ ?_⟩
      unfold Trip.waiting
      split
      · exact .inl rfl
      · rename_i sw
        obtain ⟨kind, same⟩ := from'.resolve_left sw
        rw [call.owner]
        exact .inr (.inr ⟨kind_injective kind, same, rfl⟩)
    · exact old' (away m eq ▸ waits)
  · intro p w now
    obtain ⟨u, eq, agree⟩ := resolved now
    exact ⟨u, eq, agree _ (.inl rfl)⟩
  · -- A sent packet finds the record that the call leaves. No call touches the record of another arriving packet.
    have sent : ∀ b ∈ r.children, Arrives b → ∀ m ∈ image.nodes, m.id = b.target →
        reads.record y m b.payload = (valuesOf reads image x₀ events log).carried b.payload m.id := by
      intro b mem came m declared home
      rw [← children, written] at mem
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
      refine (stage.hands reuse nodes stop protocol.laws.ids distinct call inside ?_ ?_ declared home).symm
      · rcases came with kind | kind
        · exact .inl (kind_injective kind)
        · exact .inr (kind_injective kind)
      · rcases (moves.travels.leaves _ (child e inside) came).2 with queued | ⟨unused, _⟩
        · exact .inl queued
        · exact .inr (moves.sends _ (child e inside) came unused)
    intro b mem came m declared home
    rcases pending_after call.wf.1 b mem with new | ⟨old, other⟩
    · exact sent b new came m declared home
    · rcases stores.records m declared b.payload with same | ⟨eq, copy | ⟨came', same⟩⟩ | ⟨e, inside, came', same, _⟩
      · rw [same]; exact stage.flying b old came m declared home
      · subst eq
        have := (moves.course.flying b mem came).2 _ declared (by rw [here]; exact copy)
        exact absurd (home ▸ this.2.2) (lt_irrefl _)
      · exact absurd (moves.before.single b old _ call.least.1 came came' same.symm) other
      · have : e = b := moves.course.single e ((mem_insertEvents_iff ..).mpr (.inl inside)) b mem came' came same
        exact sent b (this ▸ inside) came m declared home
  · intro b mem came
    rcases pending_after call.wf.1 b mem with new | ⟨old, other⟩
    · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp (written ▸ children ▸ new)
      have kind : e.kind = .RemoteArrival ∨ e.kind = .PacketArrival := came.imp (kind_injective ·) (kind_injective ·)
      obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp (stores.sends _ new came)
      have leaves := (moves.travels.leaves _ new came).2.imp_right fun ⟨unused, _⟩ => moves.sends _ new came unused
      refine ⟨u, now, (stage.lands reuse nodes stop protocol.laws.ids distinct call inside kind leaves
        (m := ⟨e.target.val, .host, 0⟩) rfl (reads.content · e.payload.val)).trans now, ?_⟩
      have fresh : ∀ e ∈ out.val, key e.key ∉ s.allocatedKeys := fun e mem =>
        (called.allocation call.wf).2.2.1 _ (child e mem)
      change c.marks e = _
      rw [marks]
      refine (stage.tagged_fresh reuse nodes stop protocol.laws.ids call fresh reads.bit e inside).trans ?_
      unfold Reads.bit
      rcases kind with kind | kind <;> rw [kind] <;> exact reads.shows now
    · obtain ⟨u, before', fixed, bit⟩ := stage.comes b old came
      exact ⟨u, (flown b old other came).trans before', fixed, bit⟩
  · -- No call changes the packet of another timer.
    intro b mem is
    rcases pending_after call.wf.1 b mem with new | ⟨old, other⟩
    · obtain ⟨u, now, bare, again⟩ := stores.carries b new is
      refine ⟨u, now, ?_, bare⟩
      rcases (moves.books b new is).1 with ⟨unissued, _⟩ | ⟨tick, eq⟩
      · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp (written ▸ children ▸ new)
        exact (stage.timers reuse nodes stop protocol.laws.ids call inside (kind_injective is.1) unissued is).trans now
      · obtain ⟨u', before', fixed, _⟩ := stage.carries _ call.least.1 tick
        obtain rfl := Option.some.inj ((again tick eq).symm.trans before')
        rw [eq]; exact fixed
    · obtain ⟨u, before', fixed, bare⟩ := stage.carries b old is
      refine ⟨u, ?_, fixed, bare⟩
      have unused := stage.booked.unused b old is
      rcases stores.content b.payload with same | waits | ⟨came, same⟩ | new' | ⟨tick, same⟩
      · rw [same]; exact before'
      · exact absurd (List.mem_append_left _ waits) (unused.1 _ call.node)
      · exact absurd same (unused.2 _ call.least.1 came)
      · exact absurd (stage.booked.issued b old is) new'
      · exact absurd (stage.booked.single b old _ call.least.1 is tick same.symm) other
  · intro b mem
    rcases pending_after call.wf.1 b mem with new | ⟨old, _⟩
    · exact moves.begins b new
    · exact stage.begins b old
  · intro p u loaded away' free
    refine .trans ?_ (stage.tokens p u loaded away' free)
    rcases stores.content p with same | waits | ⟨came, same⟩ | new' | ⟨tick, same⟩
    · exact same
    · have := moves.before.held _ call.node p (List.mem_append_left _ waits)
      rw [away'] at this; cases this
    · have := (moves.before.flying _ call.least.1 came).1
      rw [same, away'] at this; cases this
    · exact absurd (past x₀ List.mem_cons_self p (reads.present loaded)) new'
    · exact absurd (same ▸ tick.2) free
  · intro m declared p some'
    have now := booked.unused
    rcases stores.records m declared p with same | ⟨rfl, copy | ⟨came, rfl⟩⟩ | ⟨e, inside, came, rfl, _⟩
    · obtain ⟨below, free⟩ := stage.blank m declared p (same ▸ some')
      refine ⟨issued p below, fun b mem is eq => ?_⟩
      rcases pending_after call.wf.1 b mem with new | ⟨old, _⟩
      · rcases (moves.books b new is).1 with ⟨new', _⟩ | ⟨tick, again⟩
        · exact new' (eq ▸ below)
        · exact free _ call.least.1 tick (again.symm.trans eq)
      · exact free b old is eq
    · exact ⟨moves.issued.held _ declared p (by rw [here]; exact copy),
        fun b mem is eq => (now b mem is).1 _ declared (by rw [here, eq]; exact copy)⟩
    · refine ⟨issued _ (moves.known.flying _ call.least.1 came), fun b mem is eq => ?_⟩
      rcases pending_after call.wf.1 b mem with new | ⟨old, _⟩
      · rcases (moves.books b new is).1 with ⟨new', _⟩ | ⟨tick, _⟩
        · exact new' (eq ▸ moves.known.flying _ call.least.1 came)
        · rcases came with k | k <;> rw [tick.1] at k <;> cases k
      · exact (stage.booked.unused b old is).2 _ call.least.1 came eq.symm
    · have there : e ∈ (materializeScalarResult image (descriptor n) (project c.marks a) r s).pending :=
        (mem_insertEvents_iff ..).mpr (.inl inside)
      exact ⟨moves.issued.flying e there came, fun b mem is eq => (now b mem is).2 e there came eq.symm⟩
  · intro b mem
    rcases pending_after call.wf.1 b mem with new | ⟨old, _⟩
    · intro on
      have wire := effects.wire.1
      rw [wire.2.2.2.2.2.2.1 b new, emittedMark, Bool.and_eq_true] at on
      refine ⟨(wire.2.2.1.2 b.payload (by simpa using on.2)).2, .inr ?_⟩
      simpa using on.1
    · exact stage.valid b old
  · intro b mem kind lane
    have came : Arrives b := .inl kind
    rcases pending_after call.wf.1 b mem with new | ⟨old, other⟩
    · have present : reads.chosen y b.payload ≠ none := by
        rcases stores.flies b new kind with old | direct
        · obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp (stores.sends b new came)
          obtain ⟨w, _, is, _⟩ := waited _ call.node _ (old.resolve_right fun off => off lane)
          exact (stores.chosen _ w is (reads.present now)).present
        · exact direct.path
      obtain ⟨w, now⟩ := Option.ne_none_iff_exists'.mp present
      obtain ⟨u, eq, agree⟩ := resolved now
      refine ⟨w, u, now, eq, agree _ (.inr (.inl ?_))⟩
      rw [← children, written] at new
      obtain ⟨e, seen, rfl⟩ := List.mem_map.mp new
      exact ⟨e, seen, kind_injective kind, rfl, rfl⟩
    · obtain ⟨u, now, _⟩ := stage.comes b old came
      obtain ⟨w, v, is, eq, agreement⟩ := stage.arrived b old kind lane
      refine ⟨w, v, (stores.chosen _ w is (reads.present ((flown b old other came).trans now))).other ?_, eq, agreement⟩
      exact fun remote same =>
        other (moves.before.single _ old _ call.least.1 came (.inl remote) same.symm)
  · intro p now
    rcases stores.noted p now with old | joined | direct
    · obtain ⟨below, free⟩ := stage.noted p old
      refine ⟨issued p below, fun b mem early eq => ?_⟩
      rcases pending_after call.wf.1 b mem with new | ⟨old, _⟩
      · rcases early with is | kind
        · rcases (moves.books b new is).1 with ⟨new', _⟩ | ⟨tick, again⟩
          · exact new' (eq ▸ below)
          · exact free _ call.least.1 (.inl tick) (again.symm.trans eq)
        · rcases (moves.travels.leaves b new (.inr kind)).2 with ⟨_, front, back, course'⟩ | ⟨unused, _⟩
          · -- A packet that leaves a queue goes on, and not to the start of its course.
            have head := ((moves.begins b new).source kind).2
            have once := distinct b.payload
            rw [course'] at head once
            cases front with
            | nil => obtain same := Option.some.inj head; rw [same] at once; simp at once
            | cons h _ => obtain rfl := Option.some.inj head; simp at once
          · rcases moves.sends b new (.inr kind) unused with new' | ⟨tick, again⟩
            · exact new' (eq ▸ below)
            · exact free _ call.least.1 (.inl tick) (again.symm.trans eq)
      · exact free b old early eq
    · have copy := List.mem_append_left (r.nextState.committedService) joined
      refine ⟨moves.issued.held _ call.node p (by rw [here]; exact copy), fun b mem early eq => ?_⟩
      rcases early with is | kind
      · exact (booked.unused b mem is).1 _ call.node (by rw [here, eq]; exact copy)
      · exact (moves.course.queued _ call.node p (by rw [here]; exact joined)).2 b mem (.inr kind) eq
    · have copy := List.mem_append_right (r.nextState.serviceQueue) direct.serves
      refine ⟨moves.issued.held _ call.node p (by rw [here]; exact copy), fun b mem early eq => ?_⟩
      rcases early with is | kind
      · exact (booked.unused b mem is).1 _ call.node (by rw [here, eq]; exact copy)
      · -- An arrival at the source goes to the first LP of the course, and no copy is before that.
        have ahead := (moves.course.flying b mem (.inr kind)).2 _ call.node (by rw [here, eq]; exact copy)
        have head : (course b.payload).head? = some b.target := by
          rcases pending_after call.wf.1 b mem with new | ⟨old, _⟩
          · exact ((moves.begins b new).source kind).2
          · exact ((stage.begins b old).source kind).2
        obtain ⟨tail, course'⟩ := List.head?_eq_some_iff.mp head
        have low := ahead.2.2
        rw [course', List.idxOf_cons_self] at low
        exact Nat.not_lt_zero _ low
  · intro p now
    rcases stores.noted p now with old | joined | direct
    · exact stage.steered p old
    · exact may _ call.node p (here ▸ joined)
    · obtain ⟨t, held, may⟩ := direct.known
      exact ⟨t, known p t held, may⟩
  · intro p now
    rcases stores.spent p now with old | ⟨was, gone⟩
    · obtain ⟨below, none'⟩ := stage.spent p old
      exact ⟨issued p below, older p below none'⟩
    · have below := (stage.noted p was).1
      exact ⟨issued p below, by_contra fun used => used (older p below (gone used))⟩
  · exact rests
  · rcases (stores.resides.logs stage.rests.logs.1 stage.rests.logs.2).2 p on with old | ⟨waits, host⟩
    · exact stage.unlisted p old
    · intro cut
      have switch := copies.port _ call.node p (here ▸ waits) (by simp [SimulationImage.headerAt, cut])
      rw [host] at switch; cases switch
  · intro p low absent gone
    obtain ⟨below, missing, off, idle⟩ := stage.vacant p low absent gone
    have none' := older p below missing
    refine ⟨issued p below, none', ?_, ?_⟩
    · intro listed
      rcases (stores.resides.logs stage.rests.logs.1 stage.rests.logs.2).2 p listed with old | ⟨waits, _⟩
      · exact off old
      obtain ⟨_, held⟩ := Option.ne_none_iff_exists'.mp (rests.waits _ call.node p (here ▸ waits))
      exact reads.present held none'
    · intro m mem serves
      by_cases eq : m = descriptor n
      · subst m
        rcases stores.resides.serves p (here ▸ serves) with ⟨old, _⟩ | ⟨c, child, done, _, same⟩
        · exact idle _ mem old
        obtain ⟨b, inside, came, eq, _⟩ := stores.resides.pairs c child done
        obtain ⟨_, held⟩ := Option.ne_none_iff_exists'.mp (stores.sends b inside (.inl came))
        rw [eq, same] at held
        exact reads.present held none'
      · exact idle m mem (away m eq ▸ serves)

/-- **A completion that a call plans has the CE bit that its packet has after the call.** -/
theorem Stage.begun {body : Body S} (stage : Stage c d image clear reads course x₀ events log x s)
    (reuse : Reuses d reads.timers clear) (nodes : d.nodes.val.map descriptor = image.nodes)
    (stop : d.stop.val = image.stopTimeNs) (protocol : Protocol image body)
    (call : Call d image c.marks reads.timers x y s n h a old out) {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {r : TransitionResult S (descriptor n).kind}
    (op : body h (descriptor n) a (c.marks a) (s.localState (descriptor n)) seq rows req r)
    (start : seq.val = s.nextOriginSeq (descriptor n).id) (batch : out.val = rows.map Recorded.event)
    (marked : ∀ row ∈ rows, c.marks row.event = row.marked)
    (marks : c.marks = (valuesOf reads image x₀ events log).marks) :
    ∀ b ∈ r.children, b.kind = .txComplete → reads.mark y b.payload = b.ecnMarked := by
  obtain ⟨blank, stopSeq, output, ret⟩ := protocol.emit op
  have called : Called image body c.marks s a
      { handler := h, start := seq, initial := blank, records := rows, last := stopSeq, output := output, request := req }
      { node := descriptor n, parent := project c.marks a, input := s.localState (descriptor n), result := r } :=
    ⟨call.node, rfl, rfl, start, ret, marked⟩
  obtain ⟨_, _, written⟩ := batch_result ret.batch
  have written : output.val = out.val := by
    change output.val = blank.val ++ rows.map Recorded.event at written
    have empty : blank.val = [] := ret.empty
    rw [written, empty, List.nil_append, batch]
  have children : output.val.map (project c.marks) = r.children := called.output.1
  intro b mem done
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp (written ▸ children ▸ mem)
  have done : e.kind = .TxComplete := kind_injective done
  have fresh : ∀ e ∈ out.val, key e.key ∉ s.allocatedKeys := fun e mem =>
    (called.allocation call.wf).2.2.1 _ (by
      change project c.marks e ∈ r.children
      rw [← children, written]; exact List.mem_map.mpr ⟨e, mem, rfl⟩)
  change _ = c.marks e
  rw [marks]
  refine .trans ?_ (stage.tagged_fresh reuse nodes stop protocol.laws.ids call fresh reads.bit e inside).symm
  unfold Reads.bit; rw [done]; rfl

/-- The view of the state before the call does not depend on the timer buffer. -/
theorem Stage.clear_iff (reuse : Reuses d reads.timers clear)
    (same : ∀ p, reads.identity (clear x) p = reads.identity x p)
    (header : ∀ p, reads.header (clear x) p ↔ reads.header x p)
    (label : reads.observe (clear x) = reads.observe x)
    (path : ∀ p, reads.chosen (clear x) p = reads.chosen x p) (still : reads.still (clear x) ↔ reads.still x)
    (record : ∀ m p, reads.record (clear x) m p = reads.record x m p)
    (content : ∀ p, reads.content (clear x) p = reads.content x p)
    (noted : ∀ p, reads.noted (clear x) p ↔ reads.noted x p) (spent : ∀ p, reads.spent (clear x) p ↔ reads.spent x p)
    (once : reads.once (clear x) ↔ reads.once x) (listed : ∀ p, reads.listed (clear x) p ↔ reads.listed x p) :
    Stage c d image clear reads course x₀ events log (clear x) s ↔
      Stage c d image clear reads course x₀ events log x s := by
  have twice : clear (clear x) = clear x := reuse.idle (reuse.cleared x)
  have same : reads.identity (clear x) = reads.identity x := funext same
  have header : reads.header (clear x) = reads.header x := funext fun p => propext (header p)
  have path : reads.chosen (clear x) = reads.chosen x := funext path
  have record : reads.record (clear x) = reads.record x := funext fun m => funext (record m)
  have content : reads.content (clear x) = reads.content x := funext content
  have swap : ∀ left, Residing image reads d.cut left x₀ (clear x) s ↔ Residing image reads d.cut left x₀ x s := by
    intro left
    constructor <;> rintro ⟨waits, ends, idle, serves, pairs, wakes, logs⟩
    · exact ⟨content ▸ waits, content ▸ ends, content ▸ idle, serves, pairs, wakes, once.mp logs.1, fun p on => logs.2 p ((listed p).mpr on)⟩
    · exact ⟨content ▸ waits, content ▸ ends, content ▸ idle, serves, pairs, wakes, once.mpr logs.1, fun p on => logs.2 p ((listed p).mp on)⟩
  constructor <;> rintro ⟨here, cuts, copies, fixed, stored, opening, fits, known, chosen, initial, booked, waits, flying, comes, carries, begins, tokens, blank, valid, arrived, early, steered, dropped, rests, unlisted, vacant, reserved⟩
  · rw [twice, same, path, header, label] at here
    exact ⟨here, cuts, header ▸ copies, still.mp fixed, same ▸ stored, opening, same ▸ fits, same ▸ known, path ▸ chosen, initial, booked, waits,
      record ▸ flying, content ▸ comes, content ▸ carries, begins, content ▸ tokens, record ▸ blank, valid, path ▸ arrived,
      fun p on => early p ((noted p).mpr on), fun p on => steered p ((noted p).mpr on),
      fun p on => same ▸ dropped p ((spent p).mpr on), (swap _).mp rests, fun p on => unlisted p ((listed p).mpr on),
      (fun p old absent gone => by simpa only [same, listed] using vacant p old absent gone), reserved⟩
  · refine ⟨?_, cuts, header ▸ copies, still.mpr fixed, same ▸ stored, opening, same ▸ fits, same ▸ known, path ▸ chosen, initial, booked, waits,
      record ▸ flying, content ▸ comes, content ▸ carries, begins, content ▸ tokens, record ▸ blank, valid, path ▸ arrived,
      fun p on => early p ((noted p).mp on), fun p on => steered p ((noted p).mp on),
      fun p on => same ▸ dropped p ((spent p).mp on), (swap _).mpr rests, fun p on => unlisted p ((listed p).mp on),
      (fun p old absent gone => by simpa only [same, listed] using vacant p old absent gone), reserved⟩
    rw [twice, same, path, header, label]; exact here

/-- **The initial state occurs in the run.** -/
theorem Stage.start (reuse : Reuses d reads.timers clear) {q last : Queue H M} {y₀ : Y} {final : X}
    {old₀ : Children} {ts : Timers} (empty : reads.timers x = [])
    (calls : Calls c d q x y₀ old₀ ts log last final) (memory : ∀ visit ∈ log, StorageOK c visit)
    (init : InitialMachine image s) (rep : Represents c image q s)
    (same : events.map (project c.marks) = image.initialEvents)
    (below : ∀ p, reads.identity x p ≠ none → Below image reads.counter s p)
    (opening : ∀ p ∈ initialPayloadIds image, Below image reads.counter s p)
    (gone : ∀ e ∈ events, Gone image reads.counter course s (wire e false)) (still : reads.still x)
    (booked : Booked image reads.counter s) (given : ∀ p t, reads.identity x p = some t → reads.given t)
    (waits : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue,
      (∃ t, reads.identity x p = some t ∧ reads.queued t) ∧ reads.chosen x p ≠ none) (ids : UniqueNodeIds image)
    (marks : c.marks = (valuesOf reads image x events log).marks)
    (live : ∀ e ∈ events, e.kind = .RemoteArrival ∨ e.kind = .PacketArrival → reads.content x e.payload.val ≠ none)
    (carries : ∀ b ∈ image.initialEvents, Books image b → ∃ u, reads.content x b.payload = some u ∧ reads.bare u)
    (begins : ∀ b ∈ image.initialEvents, Begins image course b)
    (blank : ∀ m ∈ image.nodes, ∀ p, reads.record x m p ≠ reads.blank →
      Below image reads.counter s p ∧ ∀ b ∈ image.initialEvents, Books image b → b.payload ≠ p)
    (valid : ∀ e ∈ image.initialEvents, EventMarkValid image e)
    (arrived : ∀ b ∈ image.initialEvents, b.kind = .remoteArrival → reads.chosen x b.payload ≠ none)
    (noted : ∀ p, reads.noted x p → Below image reads.counter s p ∧
      ∀ b ∈ image.initialEvents, Early image b → b.payload ≠ p)
    (steered : ∀ p, reads.noted x p → ∃ t, reads.identity x p = some t ∧ reads.queued t) (spent : ∀ p, ¬reads.spent x p)
    (rests : Residing image reads d.cut (Spare image reads x) x x s)
    (cuts : CutMap image course (cutSource reads.header c.marks x log))
    (history : CutHistory image reads.counter course s [] [])
    (copies : CutState image s (reads.header x)) (unlisted : ∀ p, reads.listed x p → image.cut p ≠ some .imported)
    (reserved : ∀ p, reads.reserved p → Below image reads.counter s p) :
    Stage c d image clear reads course x events log x s := by
  have known : ∀ p t, reads.identity x p = some t → first reads.identity x log p = some t :=
    fun p t held => by simp [first, held]
  have initial : ∀ b ∈ s.pending, b ∈ image.initialEvents := fun b mem => by
    rw [init.1, canonicalizeEvents] at mem; simpa using (mem_insertEvents_iff ..).mp mem
  have resolved {p : Nat} {w : W} (held : reads.chosen x p = some w) :
      ∃ u, chosenRoute image reads x events log p = some u ∧
        ∀ k, (Trip.initial image x events).asks p k → Trip.Matches reads.agreement k w u := by
    obtain ⟨t, is⟩ := Option.ne_none_iff_exists'.mp (reads.stored (x := x) (p := p) (by simp [held]))
    exact chosenRoute_initial (fixedChoice_iff.mpr
      ⟨⟨still, is.trans (identified_iff.mpr ⟨known p t is, .inl is⟩).symm⟩, held⟩)
  have queue : ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue,
      Trip.Follows reads.agreement (Trip.waiting m) (reads.chosen x p) (chosenRoute image reads x events log p) := by
    intro m mem p queued
    obtain ⟨w, is⟩ := Option.ne_none_iff_exists'.mp (waits m mem p queued).2
    obtain ⟨u, eq, agree⟩ := resolved is
    refine ⟨w, u, is, eq, agree _ ?_⟩
    unfold Trip.waiting
    split
    · exact .inl rfl
    · exact .inr (.inr ⟨m, mem, _, (init.2.2.2.2.2.2.2.2.1 m mem).1, List.mem_append_left _ queued, rfl⟩)
  have arrival : ∀ b ∈ s.pending, b.kind = .remoteArrival →
      Trip.Follows reads.agreement (.incoming b.target) (reads.chosen x b.payload) (chosenRoute image reads x events log b.payload) := by
    intro b mem remote
    have first := initial b mem
    obtain ⟨w, is⟩ := Option.ne_none_iff_exists'.mp (arrived b first remote)
    obtain ⟨u, eq, agree⟩ := resolved is
    refine ⟨w, u, is, eq, agree _ (.inr (.inl ?_))⟩
    rw [← same] at first
    obtain ⟨a, listed, rfl⟩ := List.mem_map.mp first
    exact ⟨a, listed, kind_injective remote, rfl, rfl⟩
  refine ⟨⟨[], log, q, y₀, old₀, ts, last, final, rfl, ?_, rep, memory, by simp, by simpa using below,
    by simpa using gone, Trip.Prior.start, history, by simp +contextual, rfl, queue⟩, cuts, copies, still, below, opening,
    fun p t held => .inl ⟨held, given p t held⟩,
    (fun p t held => identified_iff.mpr ⟨known p t held, .inl held⟩), fun p w held => ?_, ?_, booked, fun m mem p queued => ?_, ?_,
    ?_, ?_, fun b mem => begins b (initial b mem), fun _ _ loaded _ _ => loaded, fun m declared p some' =>
      ⟨(blank m declared p some').1, fun b mem => (blank m declared p some').2 b (initial b mem)⟩,
    fun b mem => valid b (initial b mem), fun b mem kind _ => arrival b mem kind,
    fun p on => ⟨(noted p on).1, fun b mem => (noted p on).2 b (initial b mem)⟩,
    fun p on => (steered p on).imp fun t is => ⟨identified_iff.mpr ⟨known p t is.1, .inl is.1⟩, is.2⟩, fun p on => absurd on (spent p), rests, unlisted,
    fun p was absent gone => ⟨(was s init).1, absent, gone, (was s init).2⟩, reserved⟩
  · rwa [reuse.idle empty]
  · obtain ⟨u, eq, agree⟩ := resolved held
    exact ⟨u, eq, agree _ (.inl rfl)⟩
  · intro e mem
    rw [init.2.2.2.2.2.2.1, ← same, List.map_map]
    exact List.mem_map.mpr ⟨e, mem, rfl⟩
  · obtain ⟨⟨t, held, may⟩, _⟩ := waits m mem p queued
    exact ⟨t, identified_iff.mpr ⟨known p t held, .inl held⟩, may⟩
  · intro b mem came m declared home
    have pending := initial b mem
    rw [← same] at pending
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp pending
    have self : image.nodes.find? (fun k => k.id = m.id) = some m := by
      obtain ⟨k, hit⟩ : ∃ k, image.nodes.find? (fun k => k.id = m.id) = some k :=
        Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨m, declared, by simp⟩)
      rw [hit, List.inj_on_of_nodup_map ids (List.mem_of_find?_eq_some hit) declared
        (by simpa using List.find?_some hit)]
    simp only [valuesOf, self, Option.getD_some]
    exact (pick_initial (P := Coming m e.payload.val) (value := (reads.record · m e.payload.val)) inside
      ⟨came.imp (kind_injective ·) (kind_injective ·), home.symm, rfl⟩).symm
  · intro b mem came
    have pending := initial b mem
    rw [← same] at pending
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp pending
    have kind : e.kind = .RemoteArrival ∨ e.kind = .PacketArrival := came.imp (kind_injective ·) (kind_injective ·)
    obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp (live e inside kind)
    refine ⟨u, now, (pick_initial (P := Coming ⟨e.target.val, .host, 0⟩ e.payload.val)
      (value := (reads.content · e.payload.val)) inside ⟨kind, rfl, rfl⟩).trans now, ?_⟩
    change c.marks e = _
    rw [marks]
    refine (pick_initial (P := (· = e)) (value := (reads.bit · e)) inside rfl).trans ?_
    unfold Reads.bit
    rcases kind with kind | kind <;> rw [kind] <;> exact reads.shows now

  · intro b mem is
    obtain ⟨u, now, bare⟩ := carries b (initial b mem) is
    have pending := initial b mem
    rw [← same] at pending
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp pending
    exact ⟨u, now, (pick_initial (P := Clocked e.payload.val) (value := (reads.content · e.payload.val)) inside
      ⟨kind_injective is.1, rfl⟩).trans now, bare⟩

/-! ## What an arm takes from the run -/

/-- **The premise of each arm about the run.** `reached` says that a state
    occurs in the run, and `fix` holds the values that the run fixes. No state
    alone determines these facts. `Stage.inRun` proves them for every
    successful run of the shipped driver. -/
structure InRun (d : Driver A X Y) (image : SimulationImage S) (reads : Reads S X T V W) (course : Course)
    (fix : Fixed T V W) (arm : model.TransitionHandler) (body : Body S)
    (reached : X → MachineState S → Prop) : Prop where
  mode : reads.mode
  observe : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out →
    (fix.label a, fix.slot a) = reads.observe x a
  cuts : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out →
    CutCall image course fix.source s (descriptor n) (project fix.marks a) (out.val.map (project fix.marks))
      (reads.header x) (reads.header y) (fun p => reads.identity x p ≠ none ∨ ¬Below image reads.counter s p)
  /-- A stored packet has the identity that the run fixed for its id. -/
  known : ∀ {x s}, reached x s → ∀ p t, reads.identity x p = some t → fix.identity p = some t
  /-- So has a packet that this call makes, if it fits. -/
  made : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out →
    ∀ p t, reads.identity y p = some t → ¬Below image reads.counter s p → reads.fits t → fix.identity p = some t
  /-- And it has the path that the run fixed. -/
  drew : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out → reads.still y →
    ∀ p t w, reads.identity y p = some t → ¬Below image reads.counter s p → reads.fits t → reads.chosen y p = some w →
      ∃ u, fix.chosen p = some u ∧ Trip.Matches reads.agreement .origin w u
  /-- A timer that the call releases is pending. The arm says which one it is. -/
  released : ∀ {x y s n a old out req} {r : TransitionResult S (descriptor n).kind}, reached x s →
    Call d image fix.marks reads.timers x y s n arm a old out → reads.timers y = req.toList →
    Request req (project fix.marks a) r.supersededTimer →
    TimerAction image (descriptor n) (project fix.marks a) (s.localState (descriptor n)) r →
    TimerUpdateValid image (descriptor n) (project fix.marks a) (s.localState (descriptor n)) r s.pending
  still : ∀ {x s}, reached x s → reads.still x
  /-- The LPs issued the ids that the image names. -/
  opening : ∀ {x s}, reached x s → ∀ p ∈ initialPayloadIds image, Below image reads.counter s p
  /-- The data packet of a pending pacing timer is unused. -/
  booked : ∀ {x s}, reached x s → Booked image reads.counter s
  fits : ∀ {x s}, reached x s → ∀ p t, reads.identity x p = some t → reads.given t ∨ reads.fits t
  /-- A waiting packet may wait, and the run chose its path before it joined the queue. -/
  waits : ∀ {x s}, reached x s → ∀ m ∈ image.nodes, ∀ p ∈ (s.localState m).serviceQueue,
    (∃ t, fix.identity p = some t ∧ reads.queued t) ∧
      (reads.identity x p ≠ none → Trip.Follows reads.agreement (Trip.waiting m) (reads.chosen x p) (fix.chosen p))
  /-- A stored packet has the path that the run fixed for it, if it has one. -/
  chosen : ∀ {x s}, reached x s → ∀ p w, reads.chosen x p = some w →
    ∃ u, fix.chosen p = some u ∧ Trip.Matches reads.agreement .origin w u
  /-- An arriving packet finds its record at its target. -/
  flying : ∀ {x s}, reached x s → ∀ b ∈ s.pending, Arrives b → ∀ m ∈ image.nodes, m.id = b.target →
    reads.record x m b.payload = fix.carried b.payload m.id
  /-- **An arriving packet is as it was sent**: it is stored, it has not ended, and its
      CE bit is the mark of the event. -/
  comes : ∀ {x s}, reached x s → ∀ b ∈ s.pending, Arrives b → ∃ c, reads.content x b.payload = some c ∧
    fix.content b.payload b.target = some c ∧ b.ecnMarked = c.2.ecn_marked
  /-- **The packet of a timer waits for it**: it is stored, it has not ended, and it has
      no mark. -/
  carries : ∀ {x s}, reached x s → ∀ b ∈ s.pending, Books image b → ∃ u, reads.content x b.payload = some u ∧
    fix.timed b.payload = some u ∧ reads.bare u
  /-- A packet that arrives at its source is data, and its course starts there. -/
  begins : ∀ {x s}, reached x s → ∀ b ∈ s.pending, Begins image course b
  /-- **A queue pair's token stays as it was loaded.** It has no course, and no timer
      carries it for later. -/
  tokens : ∀ {x s}, reached x s → ∀ p u, fix.loaded p = some u → course p = [] →
    ¬Deferred (image.packetIdentity p).kind → reads.content x p = some u
  /-- No LP holds a record for an id that was never issued. -/
  blank : ∀ {x s}, reached x s → ∀ p, ¬Below image reads.counter s p → ∀ m ∈ image.nodes,
    reads.record x m p = reads.blank
  /-- Nor for the packet of a timer. -/
  bare : ∀ {x s}, reached x s → ∀ b ∈ s.pending, Books image b → ∀ m ∈ image.nodes,
    reads.record x m b.payload = reads.blank
  valid : ∀ {x s}, reached x s → ∀ b ∈ s.pending, EventMarkValid image b
  /-- **An arriving packet of the service lane has its path.** -/
  arrived : ∀ {x s}, reached x s → ∀ b ∈ s.pending, b.kind = .remoteArrival →
    (image.packetIdentity b.payload).kind.deliveryLane = some .service → reads.chosen x b.payload ≠ none
  incoming : ∀ {x s}, reached x s → ∀ b ∈ s.pending, b.kind = .remoteArrival →
    (image.packetIdentity b.payload).kind.deliveryLane = some .service →
    Trip.Follows reads.agreement (.incoming b.target) (reads.chosen x b.payload) (fix.chosen b.payload)
  /-- A packet whose choice is in the departure log has left the live store. -/
  spent : ∀ {x s}, reached x s → ∀ p, reads.spent x p → reads.identity x p = none
  /-- **A packet that has yet to join its first queue has no path choice**, and an id that was
      never issued has none. -/
  unnoted : ∀ {x s}, reached x s → ∀ p, ¬Below image reads.counter s p ∨ (∃ b ∈ s.pending, Early image b ∧ b.payload = p) →
    ¬reads.noted x p
  /-- An emitted event is marked as the state after the call stores its packet. -/
  marked : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out →
    (∀ e ∈ out.val, e.key.origin_node.val = (descriptor n).id ∧
      s.nextOriginSeq (descriptor n).id ≤ e.key.origin_seq.val) → ∀ e ∈ out.val, fix.marks e = reads.bit y e
  /-- A ready token and a timer carry no mark. -/
  quiet : ∀ e : Raw, e.kind ≠ .TxComplete → e.kind ≠ .RemoteArrival → e.kind ≠ .PacketArrival →
    fix.marks e = false
  /-- A packet that waited here or is new, and goes into service, keeps this bit until it completes. -/
  sent : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out →
    ∀ e ∈ out.val, e.kind = .TxComplete → e.target.val = (descriptor n).id →
      e.payload.val ∈ (s.localState (descriptor n)).serviceQueue ∨ ¬Below image reads.counter s e.payload.val →
      fix.sent (descriptor n).kind (descriptor n).stateSlot e.payload.val = reads.mark y e.payload.val
  /-- A packet that waited here or is new arrives with the record at its target. -/
  hands : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out →
    ∀ e ∈ out.val, e.kind = .RemoteArrival ∨ e.kind = .PacketArrival →
      (e.payload.val ∈ (s.localState (descriptor n)).serviceQueue ∧
        Next course e.payload.val (descriptor n).id e.target.val ∨
        ¬Below image reads.counter s e.payload.val ∨ Books image (project fix.marks a) ∧ e.payload.val = a.payload.val) →
      ∀ m ∈ image.nodes, m.id = e.target.val →
        fix.carried e.payload.val m.id = reads.record y m e.payload.val
  /-- It arrives with the content that the call leaves. -/
  brings : ∀ {x y s n a old out}, reached x s → Call d image fix.marks reads.timers x y s n arm a old out →
    ∀ e ∈ out.val, e.kind = .RemoteArrival ∨ e.kind = .PacketArrival →
      (e.payload.val ∈ (s.localState (descriptor n)).serviceQueue ∧
        Next course e.payload.val (descriptor n).id e.target.val ∨
        ¬Below image reads.counter s e.payload.val ∨ Books image (project fix.marks a) ∧ e.payload.val = a.payload.val) →
      fix.content e.payload.val e.target.val = reads.content y e.payload.val
  /-- A completion that the call plans has the CE bit that its packet has after the call. -/
  begun : ∀ {x y s n a old out seq rows req r}, reached x s →
    Call d image fix.marks reads.timers x y s n arm a old out →
    body arm (descriptor n) a (fix.marks a) (s.localState (descriptor n)) seq rows req r →
    seq.val = s.nextOriginSeq (descriptor n).id → out.val = rows.map Recorded.event →
    (∀ row ∈ rows, fix.marks row.event = row.marked) →
    ∀ b ∈ r.children, b.kind = .txComplete → reads.mark y b.payload = b.ecnMarked
  /-- The premises after the call are the fields of `Shown` without `rest`, and
      what the arm proved about the packet store and the packets' ways. -/
  next : ∀ {x y s n a old out seq rows req r}, reached x s →
    Call d image fix.marks reads.timers x y s n arm a old out →
    body arm (descriptor n) a (fix.marks a) (s.localState (descriptor n)) seq rows req r →
    seq.val = s.nextOriginSeq (descriptor n).id → out.val = rows.map Recorded.event →
    (∀ row ∈ rows, fix.marks row.event = row.marked) → reads.timers y = req.toList →
    Stores image course reads x y s (descriptor n) (project fix.marks a) r →
    Moves image reads.counter course s (descriptor n) (project fix.marks a) r →
    reached y (materializeScalarResult image (descriptor n) (project fix.marks a) r s)

/-- The packet of a pending timer, without the run's value. -/
theorem InRun.carried {fix : Fixed T V W} {arm : model.TransitionHandler} {body : Body S}
    {reached : X → MachineState S → Prop} (run : InRun d image reads course fix arm body reached)
    (there : reached x s) (b : Event) (mem : b ∈ s.pending) (is : Books image b) :
    ∃ u, reads.content x b.payload = some u ∧ reads.bare u :=
  (run.carries there b mem is).imp fun _ c => ⟨c.1, c.2.2⟩

/-- **Every arm's premise holds in a real run**, for the values read from its log. -/
theorem Stage.inRun {body : Body S} (reuse : Reuses d reads.timers clear)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (protocol : Protocol image body) (owned : ExactStateOwnership image) (distinct : ∀ p, (course p).Nodup)
    (starts : ∀ {h n a mark input seq rows req r}, body h n a mark input seq rows req r →
      ∀ b ∈ r.children, b.kind = .remoteArrival → (image.packetIdentity b.payload).kind = .data →
        (wire a mark).kind = .txReady)
    (marks : c.marks = (valuesOf reads image x₀ events log).marks) (mode : reads.mode) (arm : model.TransitionHandler) :
    InRun d image reads course (valuesOf reads image x₀ events log) arm body
      (Stage c d image clear reads course x₀ events log) where
  mode := mode
  observe stage call := by
    rename_i x y s n a old out
    rw [← marks] at call
    obtain ⟨done, rest, q, _, mid, _, _, _, _, split, _, _, _, _, _, _, _, _, _, _, _, history, _, label, _⟩ :=
      stage.found reuse nodes stop protocol.laws.ids call
    have early : ∀ w ∈ done, w.parent ≠ a := by
      intro w mem eq
      have prior := (history.called _ (List.mem_map_of_mem (f := fun v => project c.marks v.parent) mem)).1 _ call.least.1
      rw [eq] at prior
      exact EventKey.lt_irrefl _ prior
    change reads.observe (beforeEvent x₀ log a) a = _
    rw [split, beforeEvent_eq (v := ⟨q, mid, y, a, out⟩) early, label]
  cuts stage call := by
    have eq : (valuesOf reads image x₀ events log).source = cutSource reads.header c.marks x₀ log := by
      rw [marks]; rfl
    rw [eq, ← marks]
    exact stage.cutCall reuse nodes stop protocol.laws.ids distinct (marks ▸ call)
  known stage _ _ held := stage.identified held
  made stage call p t held new fits :=
    identified_iff.mpr ⟨stage.made reuse nodes stop protocol.laws.ids (marks ▸ call) held new,
      .inr ⟨fun inside => new (stage.reserved p inside), fits⟩⟩
  drew stage call still _ _ _ held new fits chose := stage.drew reuse nodes stop protocol.laws.ids (marks ▸ call) still held new fits chose
  released stage call pushed request update := by
    rw [← marks] at call request update ⊢
    exact stage.released reuse nodes stop protocol.laws.ids call pushed request update
  still stage := stage.still
  opening stage := stage.opening
  booked stage := stage.booked
  fits stage p t held := (stage.fits p t held).imp_left (·.2)
  waits stage m declared p waits := by
    refine ⟨stage.waits m declared p waits, fun stored => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, chose, _, _, _, waited⟩ := stage.here
    exact waited m declared p waits
  chosen stage := stage.chosen
  flying stage := stage.flying
  comes stage := stage.comes
  carries stage := stage.carries
  begins stage := stage.begins
  tokens stage := stage.tokens
  blank stage p new m declared := by_contra fun some' => new (stage.blank m declared p some').1
  bare stage b mem is m declared := by_contra fun some' => (stage.blank m declared _ some').2 b mem is rfl
  valid stage := stage.valid
  arrived stage b mem came lane := (stage.arrived b mem came lane).present
  incoming stage := stage.arrived
  spent stage p gone := (stage.spent p gone).2
  unnoted stage p early on := early.elim (· (stage.noted p on).1) fun ⟨b, mem, is, eq⟩ => (stage.noted p on).2 b mem is eq
  marked stage call keys e mem := by
    rw [← marks] at call
    exact stage.tagged reuse nodes stop protocol.laws.ids call keys reads.bit e mem
  quiet e done came put := by
    refine pick_const (P := (· = e)) (value := (reads.bit · e)) fun y => ?_
    unfold Reads.bit; split <;> simp_all
  sent stage call e mem := by
    rw [← marks] at call
    exact stage.sent reuse nodes stop protocol.laws.ids owned call mem
  hands stage call e mem kind leaves m member home := by
    rw [← marks] at call
    exact stage.hands reuse nodes stop protocol.laws.ids distinct call mem kind leaves member home
  brings stage call e mem kind leaves := by
    rw [← marks] at call
    exact stage.lands reuse nodes stop protocol.laws.ids distinct call mem kind leaves
      (m := ⟨e.target.val, .host, 0⟩) rfl (reads.content · e.payload.val)
  begun stage call op start batch marked := by
    rw [← marks] at call op marked
    exact stage.begun reuse nodes stop protocol call op start batch marked marks
  next stage call op start batch marked pushed stores moves := by
    rw [← marks] at call op marked stores moves ⊢
    exact stage.next reuse nodes stop protocol call op start batch marked pushed stores distinct moves (starts op) marks

/-! ## The log does not depend on the marks -/

/-- The same containers with other marks. -/
def Containers.remark (c : Containers H M A) (marks : Mark)
    (empty : Allocates c.store marks c.alloc c.env) : Containers H M A :=
  { c with marks := marks, empty := empty }

/-- The marks are bookkeeping of the proof: the shipped queue does not hold them.
    So the log of a run comes first, and the marks are defined from it. -/
theorem Calls.remark {c : Containers H M A} {marks : Mark} {empty : Allocates c.store marks c.alloc c.env}
    {q last : Queue H M} {x final : X} {y : Y} {old : Children} {ts : Timers}
    (calls : Calls c d q x y old ts log last final) :
    Calls (c.remark marks empty) d q x y old ts log last final := by
  have retired : ∀ {q ts out}, Retirements c q ts out → Retirements (c.remark marks empty) q ts out := by
    intro q ts out run
    induction run with
    | nil => exact .nil _
    | cons remove _ ih => exact .cons remove ih
  have drained : ∀ {q xs out}, Drain c q xs out → Drain (c.remark marks empty) q xs out := by
    intro q xs out run
    induction run with
    | nil => exact .nil _
    | cons add _ ih => exact .cons add ih
  induction calls with
  | done guard => exact .done guard
  | step guard pop target dispatch observe take retire insert _ ih =>
    exact .step guard pop target dispatch observe take (retired retire) (drained insert) ih

end DispatchProof
