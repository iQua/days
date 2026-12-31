import Proof.Dispatch.SwitchLands
import Proof.Dispatch.SwitchReadyArm
import Proof.Dispatch.PacketEnd
import Proof.Dispatch.HostJoin
import Proof.Dispatch.CutStore

/-! # The arm `switch_remote_arrival` at D1g's interface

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
structure Facing (SPRAY : Bool) (net : RustTime.image.SimulationImage) (good : Kept → Prop)
    (fix : Fixed Facts SideRecords (Option spray.DecodedPath)) (x : Rust) (a : Raw) (slot : Nat) (R : Row Kept)
    (e : StoreSpec.Entry RustTime.image.PacketDescriptor) : Prop where
  old : ((hostStorage fix.sent).rows x .switch)[slot]? = some R
  good : good R.rest
  unique : R.wire.Nodup
  absent : a.payload.val ∉ R.wire
  named : Named x R.wire
  lines : Lines R.rest R.cursor (seenIn x R.queue)
  clock : Clock R.rest R.wire (seenIn x R.queue ++ onWire x R.busy.toList)
  behind : ∀ wfq, wfqOf R.rest = some wfq → wfq.last_updated_ns.val ≤ a.key.time_ns.val
  kind : a.kind = .RemoteArrival
  phase : a.key.phase.val = 0
  stored : packets x a.payload.val = some e
  id : e.descriptor.id = a.payload
  alive : e.resident.terminal = false
  /-- The packet is as it was sent, and the event has its CE bit. -/
  sent : fix.content a.payload.val a.target.val = some (e.sourceTime, e.descriptor)
  bit : fix.marks a = e.descriptor.ecn_marked
  known : fix.identity a.payload.val = some ((factsOf e.descriptor).original net)
  /-- The path of the packet is the one that the run chose for it. -/
  ways : (factsOf e.descriptor).travels → ∀ v, decodes SPRAY x e.descriptor = ok v → v = pathsOf fix.chosen e.descriptor.id
  /-- The record of the packet is here already. -/
  record : HostArm.held x ⟨a.target.val, .switch, slot⟩ a.payload.val = fix.carried a.payload.val a.target.val

/-- **What one arrival does to the run.** Row `R` becomes `N`. The packet joins the
    queue with one bit more at most or cut, or it ends. Nothing else of the table changes,
    except that the packet of a control frame enters it. -/
structure Touched (image : SimulationImage (family (Role H))) (course : Course) (fits : Facts → Prop)
    (sentBits : SentBits) (good : Kept → Prop) (x y : Rust) (m : NodeDescriptor) (a : Raw)
    (R N : Row Kept) (e : StoreSpec.Entry RustTime.image.PacketDescriptor) (l : Landing Kept) (seq : U64)
    (blank out : Children) : Prop where
  old : ((hostStorage sentBits).rows x .switch)[m.stateSlot]? = some R
  own : (hostStorage sentBits).rows y .switch = ((hostStorage sentBits).rows x .switch).set m.stateSlot N
  single : ∀ s ∈ y.switch_states.val, s.queues.val.length = 1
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
  row : N = { R with queue := l.queue a R.queue, wake := l.wake, cursor := seq.val + l.rows.length, rest := l.rest }
  batch : ∃ last, Batch a seq blank l.rows last out
  within : ∀ i, l.place = some i → i ≤ R.queue.length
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
  names : ∀ c ∈ l.rows, Woken a c → c.wire.payload ∈ l.queue a R.queue ∨ (image.packetIdentity c.wire.payload).kind ≠ .data
  alone : ∀ c ∈ l.rows, ∀ d ∈ l.rows, Arrives c.wire → Arrives d.wire → c = d
  good : good l.rest
  clock : Clock l.rest N.wire (l.waiting (seenIn x R.queue) ++ onWire x R.busy.toList)
  behind : ∀ wfq, wfqOf l.rest = some wfq → wfq.last_updated_ns.val ≤ a.key.time_ns.val
  lines : Lines l.rest N.cursor (l.waiting (seenIn x R.queue))
  wires : HostArm.wiresOf l.rest.queues = HostArm.wiresOf R.rest.queues
  noted : Completion.Wrote (l.notes a e.descriptor) x y

/-- A packet that ends shows nothing any more, also if its last transmission still runs. -/
theorem dropped_content {x y : Rust} {p : Nat} {t : StoreSpec.Map (StoreSpec.Entry RustTime.image.PacketDescriptor)}
    (step : StoreSpec.drop (packets x) p false = .ok t) (here : packets y p = t p) : content y p = none := by
  unfold StoreSpec.drop at step
  cases old : packets x p with
  | none => rw [old] at step; cases step
  | some e =>
    rw [old] at step
    obtain rfl := Except.ok.inj step
    unfold content
    rw [here]
    unfold StoreSpec.settle
    split
    · simp [StoreSpec.Map.erase]
    · simp [StoreSpec.Map.put, QueueSpec.Resident.drop]

/-- **The model records what the shipped call records** of the arriving packet `d`. -/
theorem landed_notes {R : NodeKind → Type} {image : SimulationImage (family R)} {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : Nat}
    {p : Private (R n.kind)} {q : List Nat} {busy : Option Nat} {marks : List Nat} {l : Landing (R n.kind)}
    {d : RustTime.image.PacketDescriptor} (id : d.id = a.payload) (wired : image.wirePacket (wire a mark) = copyOf a.payload.val d)
    (pause : isPfcPayload image a.payload.val = true ↔ ∃ h, kindOf d.kind = .pfc h) (bit : mark = d.ecn_marked)
    (cut : l.shortened ≠ none → l.place.isSome ∧ l.mark = false) :
    Ledger.notes kindOf (l.notes a d) = (landed image a mark seq p q busy marks l).notes := by
  subst bit
  have size : (image.wirePacket (wire a d.ecn_marked)).sizeBytes = d.size_bytes.val := by rw [wired]; rfl
  have record : ∀ bit, Trace.descriptor kindOf { d with ecn_marked := bit } = arrivalRecord image a bit := by
    intro bit
    have copy' : image.wirePacket (wire a bit) = copyOf a.payload.val d := wired
    simp only [arrivalRecord, copy', copyOf, factsOf, Trace.descriptor, PacketIdentity.toDescriptor, id]
  cases frame : isPfcPayload image a.payload.val with
  | true =>
    obtain ⟨h, k⟩ := pause.mp frame
    have none' : l.notes a d = [] := by simp only [Landing.notes, k]
    rw [none']
    simp only [TransitionResult.notes, landed, frame, ite_true]; rfl
  | false =>
    have other : l.notes a d = match l.shortened with
        | some size => [.cut d a.key size]
        | none => [.arrived { d with ecn_marked := d.ecn_marked || l.mark } a.key l.ends] := by
      unfold Landing.notes
      split
      · rename_i h k; rw [pause.mpr ⟨h, k⟩] at frame; cases frame
      · rfl
    rw [other]
    cases short : l.shortened with
    | none =>
      have record := record (d.ecn_marked || l.mark)
      simp only [Ledger.notes, List.foldr_cons, List.foldr_nil, Ledger.Entry.note, TransitionResult.notes, landed, frame, short, record, size,
        Bool.false_eq_true, ite_false, Option.map_none, Option.getD_none, Option.isSome_none]
      simp only [id]
      rfl
    | some n =>
      obtain ⟨placed, off⟩ := cut (by rw [short]; simp)
      have record : Trace.descriptor kindOf d = arrivalRecord image a d.ecn_marked := record d.ecn_marked
      simp only [Ledger.notes, List.foldr_cons, List.foldr_nil, Ledger.Entry.note, TransitionResult.notes, landed, frame, short, record, id, off,
        Bool.or_false, Landing.ends, placed, Bool.false_eq_true, ite_false, ite_true, Option.map_some, Option.getD_some, Option.isSome_some]
      rfl

/-! ## The arm -/

/-- **The arm `switch_remote_arrival`** for any protocol that supplies its effect.
    `attempts` lets the switch cut a packet: the run gets the old size back from its sender. -/
theorem lands_handles {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage}
    {SPRAY : Bool}
    {image : SimulationImage (family (Role H))} {landing : Landings (Role H)}
    {good : Kept → Prop} {course : Course}
    {payloads : RoleState (family (Role H)) .host → Nat} {reached : Reached H}
    {fits : Facts → Prop} {fix : Fixed Facts SideRecords (Option spray.DecodedPath)}
    {call' : Rust → RustTime.image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .SwitchRemoteArrival call')
    (took : ∀ {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : event.Event}
      {before out : alloc.vec.Vec event.Event} {R : Row Kept} {e : StoreSpec.Entry RustTime.image.PacketDescriptor},
      before.val = [] → Real (hostStorage fix.sent) x → (∃ s, reached x s) → x.image = net → node.id = a.target →
      (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes →
      a.target.val ∈ course a.payload.val → Facing SPRAY net good fix x a node.state_slot.val R e →
      call' x node a before = ok (.Ok (), y, out) →
      ∃ N l seq, Touched image course fits fix.sent good x y ⟨a.target.val, .switch, node.state_slot.val⟩ a R N e l seq
        before out ∧ landing .switch (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R) a seq = some l)
    (filled : ∀ {x s}, reached x s → ∀ k, ((hostStorage fix.sent).rows x k).length = (image.stateArena k).length)
    (listed : Listed image fix.identity) (attempts : Edges.Attempts net fits)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .SwitchRemoteArrival (Lands image landing) reached)
    (buf : TimerBuffer d (view (hostStorage fix.sent) image (Inv fix.sent image (HostArm.hosts fix.sent) good course payloads reached)))
    (held : buf.held = (hostStorage fix.sent).timers)
    (rest' : buf.rest = Rest (hostStorage fix.sent) image (Inv fix.sent image (HostArm.hosts fix.sent) good course payloads reached)) :
    HandlesAt buf image (Lands image landing) fix.marks .SwitchRemoteArrival := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨blank, empty, arm⟩ := routes ran
  have here := sync.valid.2.2.2.2.2.2.2.2.2
  have call' : Call d image fix.marks (hostStorage fix.sent).timers x shown before n .SwitchRemoteArrival a old children :=
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have told := run.marked here call'
  have made := run.made here call'
  have point := run.cuts here call'
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) here call'
  obtain ⟨timeless, range, real, fine, sound, on, ticking, issued, ⟨lining, copied⟩, trace⟩ := sync.valid
  have shape : handler .SwitchRemoteArrival = (.switch, .remoteArrival) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .switch := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .RemoteArrival := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have at' : (descriptor n).stateSlot = n.state_slot.val := rfl
  have owner' : n.id.val = a.target.val := owner
  generalize descriptor n = m at *
  obtain ⟨id, k, stateSlot⟩ := m
  simp only at kindN at' owner
  subst kindN at' owner
  let mid : NodeDescriptor := ⟨a.target.val, .switch, n.state_slot.val⟩
  rw [slotted] at read
  have came : Arrives (project fix.marks a) := .inl (by change kind a.kind = _; rw [kindA]; rfl)
  -- The row of this LP, and the packet that arrives.
  obtain ⟨R, old, inputR⟩ : ∃ R : Row Kept, ((hostStorage fix.sent).rows x .switch)[n.state_slot.val]? = some R ∧
      before.localState mid = decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R := by
    have read' := read
    change (((hostStorage fix.sent).rows x .switch).map _)[n.state_slot.val]? = _ at read'
    rw [List.getElem?_map] at read'
    obtain ⟨R, at3, _⟩ := Option.map_eq_some_iff.mp read'
    exact ⟨R, at3, SwitchArm.input read at3⟩
  have oldRow : R ∈ (hostStorage fix.sent).rows x .switch := List.mem_of_getElem? old
  obtain ⟨c, shows, fixed, bit⟩ := run.comes trace _ live.1 came
  obtain ⟨e, stored, alive, rfl⟩ : ∃ e, packets x a.payload.val = some e ∧ e.resident.terminal = false ∧
      c = (e.sourceTime, e.descriptor) := by
    change content x a.payload.val = some c at shows
    obtain ⟨e, stored, shows⟩ := Option.bind_eq_some_iff.mp shows
    split at shows
    · cases shows
    · rename_i alive; exact ⟨e, stored, by simpa using alive, (Option.some.inj shows).symm⟩
  have wires : (before.localState mid).wireCopies = R.wire := by rw [inputR]; rfl
  have absent : a.payload.val ∉ R.wire := by rw [← wires]; exact sound.coming _ live.1 came mid mem rfl
  have identity : fix.identity a.payload.val = some ((factsOf e.descriptor).original net) :=
    run.known trace _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have ofNet : x.image = net := (run.still trace).1
  have fitted : Given net ((factsOf e.descriptor).original net) ∨ fits ((factsOf e.descriptor).original net) :=
    run.fits trace a.payload.val _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have kindO : (image.packetIdentity a.payload.val).kind = if kindOf e.descriptor.kind = .roceTrimmed then .data else kindOf e.descriptor.kind := by
    rw [listed.packet identity]; exact Facts.original_kind net _
  have travels : (factsOf e.descriptor).travels → chosenPath SPRAY x a.payload.val ≠ none := by
    intro goes
    refine run.arrived trace _ live.1 (by change kind a.kind = _; rw [kindA]; rfl) ?_
    change (image.packetIdentity a.payload.val).kind.deliveryLane = _
    rw [kindO]
    split
    · rfl
    · exact goes
  have copies : R.wire.Nodup := wires ▸ sound.copies _ mem
  have faces : Facing SPRAY net good fix x a n.state_slot.val R e :=
    { old := old, good := fine _ oldRow, unique := copies, absent := absent
      named := by
        have := (ticking.clocks _ mem).named
        rw [inputR] at this
        have this : (seenIn x R.queue ++ onWire x R.busy.toList).map _ = (R.queue ++ R.busy.toList).map some := this
        rw [List.map_append, List.map_append] at this
        obtain ⟨front, back⟩ := List.append_inj this (by simp [seenIn])
        unfold Named seenIn Row.wire
        rw [List.map_append, List.map_append, List.map_append]
        exact congrArg₂ (· ++ ·) front (onWire_named back)
      lines := by have := lining _ mem; rw [inputR] at this; exact this
      clock := by
        have := ticking.clocks _ mem
        rw [inputR] at this
        exact this
      behind := by have := ticking.past _ mem _ live.1; rwa [inputR] at this
      kind := kindA
      phase := (sound.phases _ live.1).trans (by change eventPhase (kind a.kind) = 0; rw [kindA]; rfl)
      stored := stored
      id := UScalar.eq_of_val_eq (SwitchArm.stored_id real.store stored)
      alive := alive, sent := fixed, bit := bit, known := identity
      ways := by
        intro goes v decoded
        obtain ⟨w, now⟩ := Option.ne_none_iff_exists'.mp
          (travels goes)
        have fixed : fix.chosen a.payload.val = some w := run.chosen trace _ _ now
        rw [chosen_decodes stored now decoded, UScalar.eq_of_val_eq (SwitchArm.stored_id real.store stored)]
        simp only [pathsOf, fixed, Option.join_some]
      record := run.flying trace _ live.1 came mid mem rfl }
  obtain ⟨N, l, seq, T, does⟩ := took empty real ⟨_, trace⟩ (run.still trace).1 (UScalar.eq_of_val_eq owner') mem
    (on.flying _ live.1 came).1 faces arm
  -- A cut packet, and its sender that still transmits it.
  have shape : ∀ {d size}, l.Becomes image x.image e.descriptor d → l.shortened = some size →
      Shortened net e.descriptor d size ∧ ∃ t, image.trimming = some t ∧ size.val = min t.sizeBytes e.descriptor.size_bytes.val := by
    intro d size how short
    simp only [Landing.Becomes, short, ofNet] at how
    exact how
  have told' : ∀ {d size}, Shortened net e.descriptor d size → Given net (factsOf e.descriptor) ∨ fits (factsOf e.descriptor) := by
    rintro d size ⟨⟨_, _, k, _⟩, _⟩
    rwa [Facts.intact (by simp [factsOf, k, kindOf])] at fitted
  have bitA : ∀ {d}, l.Becomes image x.image e.descriptor d → d.ecn_marked = (e.descriptor.ecn_marked || l.mark) := by
    intro d how
    cases short : l.shortened with
    | none => simp only [Landing.Becomes, short] at how; rw [how]
    | some size =>
      have off : l.mark = false := Bool.eq_false_iff.mpr fun on' => by
        have := (T.marking on').2.2.1; rw [short] at this; cases this
      obtain ⟨⟨⟨_, _, _, rfl⟩, _⟩, _⟩ := shape how short
      rw [off, Bool.or_false]
  have shown' : l.place.isSome → packets shown a.payload.val ≠ none := fun placed => by
    obtain ⟨_, _, now, _⟩ := T.joins placed
    rw [now]; simp
  -- The control frame, if there is one.
  have seqR : counters payloads (before.localState mid) = seq.val := by rw [inputR]; exact T.start
  have control : ∀ c ∈ l.rows, Arrives c.wire → ∃ d, Allowed image course fits mid a seq c d ∧
      packets x c.wire.payload = none ∧ packets shown c.wire.payload = some ⟨d, some a.key.time_ns.val, ⟨0, false⟩⟩ := by
    intro c inside goes
    rcases T.sends c inside with woken | ⟨d, ok, none, now⟩
    · rcases goes with k | k <;> rw [woken.wire.1] at k <;> cases k
    · have eq : c.wire.payload = d.id.val := congrArg UScalar.val ok.packet
      exact ⟨d, ok, eq ▸ none, eq ▸ now⟩
  have numbered : ∀ c ∈ l.rows, Arrives c.wire →
      c.wire.payload % image.nodes.length = a.target.val ∧ c.wire.payload / image.nodes.length = seq.val := by
    intro c inside goes
    obtain ⟨d, ok, _⟩ := control c inside goes
    have eq : c.wire.payload = d.id.val := congrArg UScalar.val ok.packet
    rw [eq]; exact ok.id
  have unissued : ∀ c ∈ l.rows, Arrives c.wire → ¬Below image (counters payloads) before c.wire.payload := by
    intro c inside goes below
    obtain ⟨home, div⟩ := numbered c inside goes
    have less : _ < counters payloads (before.localState mid) := below mid mem home.symm
    rw [seqR, div] at less
    exact Nat.lt_irrefl _ less
  have differs : ∀ c ∈ l.rows, Arrives c.wire → c.wire.payload ≠ a.payload.val := by
    intro c inside goes eq
    obtain ⟨_, _, none, _⟩ := control c inside goes
    rw [eq, stored] at none; cases none
  -- Every row belongs to an LP.
  have lp : ∀ (k : NodeKind) (r : Row (Role H k)), r ∈ (hostStorage fix.sent).rows x k → ∃ m ∈ image.nodes,
      (∀ p, p ∈ r.wire → p ∈ (before.localState m).wireCopies) ∧
        ∀ p, p ∈ r.queue → p ∈ (before.localState m).serviceQueue := by
    intro k r inside
    obtain ⟨i, at3⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨fits', _⟩ := List.getElem?_eq_some_iff.mp at3
    rw [filled trace k] at fits'
    obtain ⟨m, declared', rfl, rfl, _⟩ := (owned.2 _ _).mp fits'
    have at4 := sync.arena m declared'
    change (((hostStorage fix.sent).rows x m.kind).map _)[m.stateSlot]? = _ at at4
    rw [List.getElem?_map, at3] at at4
    have at4 := Option.some.inj at4
    exact ⟨m, declared', fun p held' => by rw [← at4]; exact held', fun p held' => by rw [← at4]; exact held'⟩
  have apart : ∀ c ∈ l.rows, Arrives c.wire → ∀ (k : NodeKind) (r : Row (Role H k)),
      r ∈ (hostStorage fix.sent).rows x k → c.wire.payload ∉ r.wire := by
    intro c there goes k r inside held'
    obtain ⟨m, declared', wire', _⟩ := lp k r inside
    exact (issued.fresh (unissued c there goes)).1 m declared' (wire' _ held')
  have away : ∀ (k : NodeKind) (r : Row (Role H k)), r ∈ (hostStorage fix.sent).rows x k → a.payload.val ∉ r.queue := by
    intro k r inside held'
    obtain ⟨m, declared', _, queue'⟩ := lp k r inside
    exact (on.queued m declared' _ (queue' _ held')).2 _ live.1 came rfl
  -- The table, for the packets that an LP holds.
  have tableO : ∀ (k : NodeKind) (r : Row (Role H k)), r ∈ (hostStorage fix.sent).rows x k → ∀ p ∈ r.wire,
      p ≠ a.payload.val → packets shown p = packets x p :=
    fun k r inside p held' ne => T.other p ne fun c there goes eq => apart c there goes k r inside (eq ▸ held')
  -- An LP that still transmits the packet sees it as before.
  have busyA : ∀ {k : NodeKind} {r : Row (Role H k)}, r ∈ (hostStorage fix.sent).rows x k → r.busy = some a.payload.val →
      e.resident.transmitters ≠ 0 := by
    intro k r inside is none'
    have count := (real.counted _ e stored).trans none'
    obtain ⟨host, switch⟩ := Nat.add_eq_zero_iff.mp count
    cases k with
    | host => exact List.countP_eq_zero.mp host r inside (by simp [is])
    | switch => exact List.countP_eq_zero.mp switch r inside (by simp [is])
  have seenA : (∃ (k : NodeKind) (r : Row (Role H k)), r ∈ (hostStorage fix.sent).rows x k ∧ r.busy = some a.payload.val) →
      ((hostStorage fix.sent).table shown).serving a.payload.val = ((hostStorage fix.sent).table x).serving a.payload.val := by
    rintro ⟨k, r, inside, is⟩
    change (packets shown a.payload.val).map (active shown a.payload.val) = (packets x a.payload.val).map (active x a.payload.val)
    have busy := busyA inside is
    cases where' : l.place with
    | some i =>
      have placed : l.place.isSome := by rw [where']; rfl
      obtain ⟨d, how, now, _⟩ := T.joins placed
      rw [now, stored, Option.map_some, Option.map_some]
      congr 1
      cases short : l.shortened with
      | none =>
        simp only [Landing.Becomes, short] at how
        subst how
        exact active_marked _ (T.lengths _ (.inr short) (shown' placed))
      | some size =>
        have cut := (shape how short).1
        have saves := T.saves (by rw [short]; simp)
        rw [ite_eq_right busy] at saves
        exact active_cut cut attempts (told' cut) (shown' placed) saves
    | none =>
      obtain ⟨t, step, now⟩ := T.ends where'
      have ended := PacketEnd.ended (S := hostStorage fix.sent) (image := image) (before := before) (course := course)
        (e := project fix.marks a) real (fun m declared' => by
          have at4 := sync.arena m declared'
          change (((hostStorage fix.sent).rows x m.kind).map _)[m.stateSlot]? = _ at at4
          rwa [List.getElem?_map] at at4) on live.1 came step
      rcases ended.moved a.payload.val with same | gone
      · have table : (hostStorage fix.sent).table shown a.payload.val = (hostStorage fix.sent).table x a.payload.val := by
          change (packets shown a.payload.val).map resident = (packets x a.payload.val).map resident
          rw [now]; exact same
        refine serving_kept (T.lengths _ (.inr ?_) fun none' => ?_) table
        · by_contra short
          have := T.cutting short
          rw [where'] at this; cases this
        · have : (packets shown a.payload.val).map resident = (packets x a.payload.val).map resident := table
          rw [none', stored] at this; cases this
      · obtain ⟨m, declared', wire', _⟩ := lp k r inside
        exact absurd (wire' _ (List.mem_append_right _ (by rw [is]; exact List.mem_cons_self))) (gone m declared')
  have same' : ∀ (k : NodeKind) (r : Row (Role H k)), r ∈ (hostStorage fix.sent).rows x k →
      Same ((hostStorage fix.sent).table shown) ((hostStorage fix.sent).table x) r := by
    intro k r inside
    refine ⟨fun p waits => congrArg (Option.map resident) (tableO k r inside p (List.mem_append_left _ waits) fun eq =>
      away k r inside (eq ▸ waits)), fun p serves => ?_⟩
    by_cases eq : p = a.payload.val
    · subst eq; exact seenA ⟨k, r, inside, by simpa using serves⟩
    · have table := tableO k r inside p (List.mem_append_right _ serves) eq
      change (packets shown p).map (active shown p) = (packets x p).map (active x p)
      cases now : packets shown p with
      | none => rw [← table, now]; rfl
      | some e' =>
        rw [← table, now]
        have lengths := T.lengths p (.inl eq) (by rw [now]; simp)
        simp only [Option.map_some, active_saved, transmitted_saved lengths]
  have wrote : Wrote (hostStorage fix.sent) x shown mid N :=
    { own := T.own
      kinds := by
        intro k ne
        cases k with
        | host => exact HostArm.hosts_agree _ _ T.hosts T.segments T.net
        | switch => exact absurd rfl ne
      others := fun k i r at3 _ => same' k r (List.mem_of_getElem? at3) }
  -- The call, as the model sees it.
  let p := (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R).privateState
  let bits := (decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table x) R).marked
  have inputEq : before.localState mid = ⟨p, R.queue, R.busy.toList, bits⟩ := by rw [inputR]; rfl
  have kindP : kindOf e.descriptor.kind = .data → (image.packetIdentity a.payload.val).kind = .data := by
    intro data; rw [kindO, data]; rfl
  have plainC : ∀ {c : Recorded} {d : RustTime.image.PacketDescriptor}, Allowed image course fits mid a seq c d →
      (factsOf d).kind ≠ .roceTrimmed :=
    fun ok marked => ok.lane (by rw [show kindOf _ = _ from marked]; rfl)
  have novelD : ∀ c ∈ l.rows, Arrives c.wire → ∀ d, Allowed image course fits mid a seq c d →
      packets shown c.wire.payload = some ⟨d, some a.key.time_ns.val, ⟨0, false⟩⟩ →
      image.packetIdentity d.id.val = ⟨d.id.val, d.flow.val, d.size_bytes.val, kindOf d.kind⟩ := by
    intro c inside goes d ok now
    have eq : c.wire.payload = d.id.val := congrArg UScalar.val ok.packet
    have fixed' := made _ _ (show (packets shown c.wire.payload).map _ = some (factsOf d) by
      rw [now, Option.map_some, Facts.intact (plainC ok)]) (unissued c inside goes) ok.fits
    rw [eq] at fixed'
    exact listed.packet fixed'
  have bitsQ : bits = R.queue.filter (fun p => ((hostStorage fix.sent).table x p).any Resident.marked) ++
      R.busy.toList.filter fun _ => R.sent := rfl
  have first' : ∀ c ∈ l.rows, Woken a c ∨ SentFirst image mid a bits c := by
    intro c inside
    rcases T.sends c inside with woken | ⟨d, ok, _⟩
    · exact .inl woken
    · have goes : Arrives c.wire := .inl (by change EventProof.kind c.event.kind = _; rw [ok.kind]; rfl)
      obtain ⟨d, ok, _, now⟩ := control c inside goes
      have known' := novelD c inside goes d ok now
      have eq : c.wire.payload = d.id.val := congrArg UScalar.val ok.packet
      refine .inr ⟨by change EventProof.kind c.event.kind = _; rw [ok.kind]; rfl, ok.plain, fun marked => ?_,
        by_contra fun cut => ok.lane (by have := point.map.data cut; rw [eq, known'] at this; rw [show kindOf d.kind = .data from this]; rfl), ok.away, ok.peer,
        by rw [eq, known']; exact ok.lane, (ok.onward known').2⟩
      refine apart c inside goes .switch R oldRow ?_
      rw [bitsQ] at marked
      exact (List.mem_append.mp marked).imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)
        |> List.mem_append.mpr
  let result : TransitionResult (family (Role H)) mid.kind := landed image a (fix.marks a) seq.val p R.queue R.busy bits l
  obtain ⟨last, batch⟩ := T.batch
  obtain rfl : blank = noChildren := alloc.vec.Vec.ext _ _ empty
  obtain ⟨keys, _, grown⟩ := batch_result batch
  replace grown : children.val = l.rows.map Recorded.event := by rw [grown]; rfl
  -- The copy of the packet at this port, and the order of the wakes.
  have cutting : l.shortened.isSome = true ↔ ¬IsHeader x a.payload.val ∧ IsHeader shown a.payload.val := by
    cases short : l.shortened with
    | some size =>
      obtain ⟨d, how, now, _⟩ := T.joins (T.cutting (by rw [short]; simp))
      have cut := (shape how short).1
      refine iff_of_true rfl ⟨?_, _, now, cut.header⟩
      rintro ⟨e', was, marked⟩
      obtain rfl := Option.some.inj (stored.symm.trans was)
      obtain ⟨⟨_, _, k, _⟩, _⟩ := cut
      rw [k] at marked; cases marked
    | none =>
      refine iff_of_false (by simp) ?_
      rintro ⟨whole, e', now, marked⟩
      refine whole ⟨e, stored, ?_⟩
      cases where' : l.place with
      | some i =>
        obtain ⟨d, how, now', _⟩ := T.joins (by rw [where']; rfl)
        simp only [Landing.Becomes, short] at how
        subst how
        obtain rfl := Option.some.inj (now'.symm.trans now)
        exact marked
      | none =>
        obtain ⟨t, step, now'⟩ := T.ends where'
        have ended := PacketEnd.ended (S := hostStorage fix.sent) (image := image) (before := before) (course := course)
          (e := project fix.marks a) real (fun m declared' => by
            have at4 := sync.arena m declared'
            change (((hostStorage fix.sent).rows x m.kind).map _)[m.stateSlot]? = _ at at4
            rwa [List.getElem?_map] at at4) on live.1 came step
        obtain ⟨e0, was, desc, _⟩ := ended.kept _ e' (now' ▸ now)
        obtain rfl := Option.some.inj (stored.symm.trans was)
        rwa [desc] at marked
  have kindE : (project fix.marks a).kind = .remoteArrival := by change kind a.kind = _; rw [kindA]; rfl
  have order : (l.queue a R.queue).Perm (l.own a ++ R.queue) := by
    unfold Landing.queue Landing.own
    cases where' : l.place with
    | none => exact .refl _
    | some i => exact List.perm_insertIdx _ _ (T.within i where')
  have uniqueN : (l.queue a R.queue ++ R.busy.toList).Nodup := by
    rw [(order.append_right _).nodup_iff, List.append_assoc]
    unfold Landing.own
    split
    · exact List.nodup_cons.mpr ⟨absent, copies⟩
    · exact copies
  have joined : l.place.isSome → a.payload.val ∈ l.queue a R.queue := fun placed =>
    order.mem_iff.mpr (List.mem_append_left _ (by simp [Landing.own, placed]))
  have sized : l.shortened.isSome = true → (image.packetIdentity a.payload.val).kind = .data ∧ image.trimming ≠ none ∧
      a.payload.val ∈ l.queue a R.queue := by
    intro short
    obtain ⟨size, short⟩ := Option.isSome_iff_exists.mp short
    have placed := T.cutting (by rw [short]; simp)
    obtain ⟨d, how, _⟩ := T.joins placed
    obtain ⟨⟨⟨_, _, k, _⟩, _⟩, t, setting, _⟩ := shape how short
    exact ⟨kindP (by rw [k]; rfl), by rw [setting]; simp, joined placed⟩
  have copy : ArrivalCopy image mid (project fix.marks a) (before.localState mid) result l.shortened.isSome :=
    point.arrival on mem rfl kindE uniqueN (by
      change (image.packetIdentity a.payload.val).kind ≠ _
      rw [listed.packet identity]; exact Facts.original_whole net _) cutting sized
  have wireA : image.wirePacket (project fix.marks a) = copyOf a.payload.val e.descriptor := by
    have form := (point.state.flying _ point.pending (.inl kindE))
    exact copied.physical stored form (listed.packet identity)
  have wakes' : ∀ c ∈ l.rows, Woken a c →
      c.wire.key.originNode = mid.id ∧ WakeOrder image (l.queue a R.queue) c.wire := by
    intro c inside woken
    have source : c.wire.key.originNode = mid.id := (HostArm.keyed l.rows seq.val keys c inside).1
    have later : (project fix.marks a).key < c.wire.key := (HostArm.keyed l.rows seq.val keys c inside).2.2
    refine ⟨source, point.arrival_wake on mem rfl kindE (fun whole seen => ?_) later woken.wire.1 source ?_⟩
    · obtain ⟨data, enabled, _⟩ := sized (cutting.mpr ⟨whole, seen⟩)
      exact ⟨data, enabled⟩
    · refine (T.names c inside woken).imp_left fun waits => ⟨?_, waits⟩
      rcases List.mem_append.mp (order.mem_iff.mp waits) with own | old'
      · refine .inr ?_
        unfold Landing.own at own
        split at own
        · exact List.mem_singleton.mp own
        · cases own
      · exact .inl (by rw [inputEq]; exact old')
  have body : Lands.Call image landing .SwitchRemoteArrival mid a (fix.marks a) (before.localState mid) seq l.rows none result
      p R.queue R.busy bits l :=
    { member := mem, owner := rfl, switch := rfl, branch := by rw [kindA]; rfl, remote := kindA, timer := rfl
      event := run.valid trace _ live.1, read := inputEq, once := copies, valid := sound.marks _ mem, absent := absent
      does := by rw [inputR]; exact does
      within := T.within
      marking := fun new => ⟨(T.marking new).1, kindP (T.marking new).2.1⟩
      copy := copy, wakes := wakes'
      gate := fun new => ⟨(T.marking new).2.2.1, by
        rw [show wire a (fix.marks a) = project fix.marks a from rfl, wireA]; exact (T.marking new).2.1, (T.marking new).2.2.2⟩
      sends := first'
      single := fun c inside d inside' goes goes' _ => T.alone c inside d inside' goes goes'
      sent := ⟨last, children, batch⟩, records := rfl, result := rfl }
  have queueN : N.queue = l.queue a R.queue := by rw [T.row]
  have busyN : N.busy = R.busy := by rw [T.row]
  have cursorN : N.cursor = seq.val + l.rows.length := by rw [T.row]
  have restN : N.rest = l.rest := by rw [T.row]
  have sameR := same' .switch R oldRow
  have waitingN : (N.queue.map fun p => ((hostStorage fix.sent).table shown p).map Resident.seen) =
      l.waiting (seenIn x R.queue) := by
    have front : (R.queue.map fun p => ((hostStorage fix.sent).table shown p).map Resident.seen) = seenIn x R.queue :=
      List.map_congr_left fun p waits => by rw [sameR.waits p waits]; rfl
    rw [queueN]
    unfold Landing.queue Landing.waiting
    cases where' : l.place with
    | none => exact front
    | some i =>
      dsimp only
      rw [List.map_insertIdx, front]
      congr 1
      obtain ⟨d, _, now, seen⟩ := T.joins (by rw [where']; rfl)
      change ((packets shown a.payload.val).map resident).map _ = _
      rw [now, seen]; rfl
  have servingN : N.busy.toList.map ((hostStorage fix.sent).table shown).serving =
      R.busy.toList.map ((hostStorage fix.sent).table x).serving := by
    rw [busyN]; exact List.map_congr_left sameR.serves
  have markedN : ∀ u ∈ l.queue a R.queue, ((hostStorage fix.sent).table shown u).any Resident.marked =
      l.bit a (fix.marks a) bits u := by
    intro u inside
    have inBits : ∀ {v}, v ∈ R.queue → (v ∈ bits ↔ ((hostStorage fix.sent).table x v).any Resident.marked = true) := by
      intro v waits
      rw [bitsQ, List.mem_append, List.mem_filter, List.mem_filter]
      constructor
      · rintro (⟨_, on'⟩ | ⟨serves, _⟩)
        · exact on'
        · exact absurd rfl ((List.nodup_append.mp copies).2.2 v waits v serves)
      · exact fun on' => .inl ⟨waits, on'⟩
    rw [Bool.eq_iff_iff, Landing.bit_iff]
    rcases body.mem.mp inside with ⟨placed, rfl⟩ | waits
    · have none' : a.payload.val ∉ bits := by
        rw [bitsQ, List.mem_append, List.mem_filter, List.mem_filter]
        rintro (⟨held', _⟩ | ⟨held', _⟩)
        · exact absent (List.mem_append_left _ held')
        · exact absent (List.mem_append_right _ held')
      obtain ⟨d, how, now, _⟩ := T.joins placed
      have bitD : d.ecn_marked = (e.descriptor.ecn_marked || l.mark) := bitA how
      change ((packets shown a.payload.val).map resident).any _ = true ↔ _
      rw [now, faces.bit]
      simp [resident, none', bitD]
    · have ne : u ≠ a.payload.val := fun eq => absent (List.mem_append_left _ (eq ▸ waits))
      rw [sameR.waits u waits, inBits waits]
      simp [ne]
  have written : decode (R := Role H) (k := .switch) ((hostStorage fix.sent).table shown) N = result.nextState := by
    refine RoleState.mk.injEq .. |>.mpr ⟨?_, queueN, by change N.busy.toList = _; rw [busyN], ?_⟩
    · have departed : N.departed = R.departed := by rw [T.row]
      have wake : N.wake = l.wake := by rw [T.row]
      change Private.mk N.wake N.departed N.cursor _ _ N.rest = _
      rw [waitingN, servingN, departed, wake, cursorN, restN]; rfl
    · change List.filter _ N.queue ++ N.busy.toList.filter (fun _ => N.sent) = _
      have sentN : N.sent = R.sent := by rw [T.row]
      rw [queueN, busyN, sentN]
      refine congrArg₂ (· ++ ·) (List.filter_congr markedN) (List.filter_congr fun u serves => ?_)
      rw [Bool.eq_iff_iff, List.contains_iff_mem, bitsQ, List.mem_append, List.mem_filter, List.mem_filter]
      constructor
      · exact fun on' => .inr ⟨serves, on'⟩
      · rintro (⟨waits, _⟩ | ⟨_, on'⟩)
        · exact absurd rfl ((List.nodup_append.mp copies).2.2 u waits u serves)
        · exact on'
  have high : counters payloads result.nextState = seq.val + l.rows.length := rfl
  have novel : Novel image (counters payloads) course before mid result l := by
    intro c inside goes
    obtain ⟨home, div⟩ := numbered c inside goes
    obtain ⟨d, ok, _, now⟩ := control c inside goes
    have eq : c.wire.payload = d.id.val := congrArg UScalar.val ok.packet
    refine ⟨home, seqR.trans_le div.ge, ?_, ?_⟩
    · exact div.trans_lt ((Nat.lt_add_of_pos_right (List.length_pos_of_mem inside)).trans_eq high.symm)
    · rw [eq]; exact (ok.onward (novelD c inside goes d ok now)).1
  have grows : counters payloads (before.localState mid) ≤ counters payloads result.nextState := by
    rw [seqR, high]; exact Nat.le_add_right _ _
  have moves := body.moves issued on distinct wf.1 ids mem live.1 grows novel
  have keeps := body.keeps on distinct mem moves.travels
  -- What happens to an entry of the table.
  have entry : ∀ p e', packets shown p = some e' →
      (∃ c ∈ l.rows, Arrives c.wire ∧ c.wire.payload = p) ∨
      ∃ e0, packets x p = some e0 ∧ (Alike e'.descriptor e0.descriptor ∧ (p ≠ a.payload.val ∨ l.shortened = none) ∨
          p = a.payload.val ∧ ∃ size, l.shortened = some size ∧ Shortened net e0.descriptor e'.descriptor size) ∧
        e'.resident.transmitters = e0.resident.transmitters ∧
        (e'.resident.terminal = true → e0.resident.terminal = true ∨ (p = a.payload.val ∧ l.place = none) ∧ 0 < e'.resident.transmitters) := by
    intro p e' now
    by_cases new : ∃ c ∈ l.rows, Arrives c.wire ∧ c.wire.payload = p
    · exact .inl new
    right
    by_cases eq : p = a.payload.val
    · subst eq
      cases where' : l.place with
      | some i =>
        obtain ⟨d, how, now', _⟩ := T.joins (by rw [where']; rfl)
        rw [now'] at now
        obtain rfl := Option.some.inj now
        refine ⟨e, stored, ?_, rfl, .inl⟩
        cases short : l.shortened with
        | none =>
          simp only [Landing.Becomes, short] at how
          subst how
          exact .inl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr rfl⟩
        | some size => exact .inr ⟨rfl, size, rfl, (shape how short).1⟩
      | none =>
        obtain ⟨t, step, now'⟩ := T.ends where'
        have ended := PacketEnd.ended (S := hostStorage fix.sent) (image := image) (before := before) (course := course)
          (e := project fix.marks a) real (fun m declared' => by
            have at4 := sync.arena m declared'
            change (((hostStorage fix.sent).rows x m.kind).map _)[m.stateSlot]? = _ at at4
            rwa [List.getElem?_map] at at4) on live.1 came step
        obtain ⟨e0, was, desc, _, count, final⟩ := ended.kept _ e' (now' ▸ now)
        refine ⟨e0, was, .inl ⟨desc ▸ .refl _, .inr ?_⟩, count, fun gone => (final gone).imp_right fun ⟨_, stays⟩ => ⟨⟨rfl, rfl⟩, stays⟩⟩
        by_contra short
        have := T.cutting short
        rw [where'] at this; cases this
    · rw [T.other p eq fun c there goes eq' => new ⟨c, there, goes, eq'⟩] at now
      exact ⟨e', now, .inl ⟨.refl _, .inl eq⟩, rfl, .inl⟩
  -- The run's name for a packet, and its way, do not see a cut.
  have named : ∀ {p : Nat} {e' e0 : StoreSpec.Entry RustTime.image.PacketDescriptor}, packets x p = some e0 → (Alike e'.descriptor e0.descriptor ∧ (p ≠ a.payload.val ∨ l.shortened = none) ∨
      p = a.payload.val ∧ ∃ size, l.shortened = some size ∧ Shortened net e0.descriptor e'.descriptor size) →
      (factsOf e'.descriptor).original net = (factsOf e0.descriptor).original net ∧
        e'.descriptor.id = e0.descriptor.id ∧ e'.descriptor.flow = e0.descriptor.flow ∧
        HostArm.needsChoice e'.descriptor.kind = HostArm.needsChoice e0.descriptor.kind ∧
        HostArm.forward e'.descriptor.kind = HostArm.forward e0.descriptor.kind ∧
        falconPacket e'.descriptor.kind = falconPacket e0.descriptor.kind := by
    rintro p e' e0 was (⟨alike, _⟩ | ⟨rfl, size, _, cut⟩)
    · exact ⟨congrArg (Facts.original net) alike.facts, alike.id, alike.flow, alike.choice, alike.forward, alike.falcon⟩
    · obtain rfl := Option.some.inj (stored.symm.trans was)
      have called := cut.original attempts (told' cut)
      obtain ⟨⟨h, last, k, eq⟩, _⟩ := cut
      refine ⟨called.trans (Facts.intact (by simp [factsOf, k, kindOf])).symm, ?_⟩
      rw [eq, k]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hostRows : (hostStorage fix.sent).rows shown .host = (hostStorage fix.sent).rows x .host :=
    HostArm.hosts_agree _ _ T.hosts T.segments T.net
  have real' : Real (hostStorage fix.sent) shown := by
    have count : ∀ p, serving (hostStorage fix.sent) shown p = serving (hostStorage fix.sent) x p := by
      intro p
      have count := countP_replaced (P := fun r : Row (Role H .switch) => decide (r.busy = some p)) (i := n.state_slot.val) (b := N) T.old
      rw [busyN] at count
      have same := (congrArg (List.countP fun r : Row (Role H .switch) => decide (r.busy = some p)) T.own).trans
        (Nat.add_right_cancel count)
      simp only [serving, hostRows]
      exact congrArg (_ + ·) same
    refine ⟨T.whole.trans real.whole, T.single, T.store, fun p e' now => ?_, fun p e' now gone k r inside => ?_, fun p e' now gone => ?_⟩
    · rw [count]
      rcases entry p e' now with ⟨c, there, goes, rfl⟩ | ⟨e0, was, _, same2, _⟩
      · have none' : serving (hostStorage fix.sent) x c.wire.payload = 0 := by
          have zero : ∀ k, ((hostStorage fix.sent).rows x k).countP (fun r => decide (r.busy = some c.wire.payload)) = 0 := by
            intro k
            rw [List.countP_eq_zero]
            intro r inside busy
            refine apart c there goes k r inside (List.mem_append_right _ ?_)
            simpa using busy
          exact Nat.add_eq_zero_iff.mpr ⟨zero .host, zero .switch⟩
        obtain ⟨d, _, _, now'⟩ := control c there goes
        rw [now'] at now
        obtain rfl := Option.some.inj now
        exact none'
      · rw [same2]; exact real.counted p e0 was
    · rcases entry p e' now with ⟨c, there, goes, rfl⟩ | ⟨e0, was, _, _, how⟩
      · obtain ⟨d, _, _, now'⟩ := control c there goes
        rw [now'] at now
        obtain rfl := Option.some.inj now
        cases gone
      · have rowsX : ∀ r' ∈ (hostStorage fix.sent).rows x k, p ∉ r'.queue := by
          rcases how gone with dead | ⟨⟨rfl, _⟩, _⟩
          · exact real.idle p e0 was dead k
          · exact away k
        cases k with
        | host => exact rowsX r (hostRows ▸ inside)
        | switch =>
          rw [T.own] at inside
          rcases List.mem_or_eq_of_mem_set inside with old' | rfl
          · exact rowsX r old'
          · rw [queueN]
            intro waits
            rcases body.mem.mp waits with ⟨placed, rfl⟩ | waits
            · rcases how gone with dead | ⟨⟨_, none'⟩, _⟩
              · rw [stored] at was
                obtain rfl := Option.some.inj was
                rw [alive] at dead; cases dead
              · rw [none'] at placed; cases placed
            · exact rowsX R oldRow waits
    · rcases entry p e' now with ⟨c, there, goes, rfl⟩ | ⟨e0, was, _, same2, how⟩
      · obtain ⟨d, _, _, now'⟩ := control c there goes
        rw [now'] at now
        obtain rfl := Option.some.inj now
        cases gone
      · rcases how gone with dead | ⟨_, stays⟩
        · rw [same2]; exact real.leaves p e0 was dead
        · exact stays
  have declared := cursorAt_declared (S := hostStorage fix.sent) ids range mem
  have start : seq.val = cursorAt (hostStorage fix.sent) image x a.target.val := by
    refine Eq.trans ?_ declared.symm
    have at3 := T.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3]; exact T.start.symm
  have counter : cursorAt (hostStorage fix.sent) image x a.target.val = before.nextOriginSeq a.target.val :=
    congrFun sync.cursor a.target.val
  have marked' : ∀ row ∈ l.rows, fix.marks row.event = row.marked := by
    have own := HostArm.keyed l.rows seq.val keys
    have said := told fun e inside => by
      rw [grown] at inside
      obtain ⟨c, there, rfl⟩ := List.mem_map.mp inside
      obtain ⟨node, low, _⟩ := own c there
      exact ⟨node, (counter ▸ start) ▸ low⟩
    intro c inside
    rcases T.sends c inside with woken | ⟨d, ok, _⟩
    · rw [woken.plain]
      exact run.quiet _ (by rw [woken.kind]; simp) (by rw [woken.kind]; simp) (by rw [woken.kind]; simp)
    · have goes : Arrives c.wire := .inl (by change EventProof.kind c.event.kind = _; rw [ok.kind]; rfl)
      obtain ⟨d, ok, _, now⟩ := control c inside goes
      refine (said _ (by rw [grown]; exact List.mem_map_of_mem inside)).trans ?_
      have arrive : (reads (H := H) SPRAY net fits payloads).bit shown c.event =
          (packets shown c.event.payload.val).any fun e => e.descriptor.ecn_marked := by
        simp only [Reads.bit, ok.kind]; rfl
      rw [arrive, show packets shown c.event.payload.val = _ from now, ok.plain]
      exact ok.bit
  have quiet : HostArm.Quiet x shown := .of_hosts T.hosts (HostArm.switches_kept (.inr ⟨_, _, _, T.own, T.old, by rw [T.row]; exact T.wires⟩)) T.calm
  have still := run.still trace
  have kept' : ∀ p t, (reads (H := H) SPRAY net fits payloads).identity shown p = some t →
      (reads (H := H) SPRAY net fits payloads).identity x p = some t ∨
      p % image.nodes.length = mid.id ∧ counters payloads (before.localState mid) ≤ p / image.nodes.length ∧
        p / image.nodes.length < counters payloads result.nextState ∧ fits t := by
    intro p t now
    obtain ⟨e', at3, rfl⟩ := Option.map_eq_some_iff.mp now
    clear now
    rcases entry p e' at3 with ⟨c, there, goes, rfl⟩ | ⟨e0, was, how, _⟩
    · obtain ⟨d, ok, _, now'⟩ := control c there goes
      obtain ⟨home, low, high', _⟩ := novel c there goes
      rw [now'] at at3
      obtain rfl := Option.some.inj at3
      exact .inr ⟨home, low, high', by rw [Facts.intact (plainC ok)]; exact ok.fits⟩
    · exact .inl (Option.map_eq_some_iff.mpr ⟨e0, was, (named was how).1.symm⟩)
  have stores : Stores image (reads SPRAY net fits payloads) x shown before mid (project fix.marks a) result :=
    { grows := grows
      kept := kept'
      still := still.quiet T.net T.paths quiet
      chosen := by
        intro p w chose kept'
        obtain ⟨t, kept'⟩ := Option.ne_none_iff_exists'.mp kept'
        obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp kept'
        rcases entry p e' now with ⟨c, inside, goes, rfl⟩ | ⟨e0, was, how, _⟩
        · obtain ⟨_, _, none, _⟩ := control c inside goes
          have := (reads (H := H) SPRAY net fits payloads).stored (p := c.wire.payload) (x := x) (by rw [chose]; simp)
          exact absurd (by change (packets x _).map _ = _; rw [none]; rfl) this
        · obtain ⟨_, id, flow, choice, way, fal⟩ := named was how
          exact (chosen_same T.net still.choosing T.paths T.store was now id flow choice way fal).trans chose
      noted := fun p now => .inl (noted_same T.paths still.choosing now)
      spent := spent_kept T.paths still.choosing
      queued := by
        intro p waits
        rcases body.mem.mp waits with ⟨placed, rfl⟩ | waits
        · right
          obtain ⟨d, how, now, _⟩ := T.joins placed
          have goes := T.waits placed
          obtain ⟨called, id, flow, choice, way, fal⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
            rcases entry _ _ now with ⟨c, there, goes', eq'⟩ | ⟨e0, was, how', _⟩
            · exact absurd eq' (differs c there goes')
            · obtain rfl := Option.some.inj (stored.symm.trans was)
              exact named was how'
          refine ⟨⟨_, by change (packets shown a.payload.val).map _ = _; rw [now]; rfl, ?_⟩, ?_⟩
          · change Facts.travels ((factsOf d).original net)
            rw [called]
            unfold Facts.travels at goes ⊢
            rw [Facts.original_kind]
            split
            · rfl
            · exact goes
          change chosenPath SPRAY shown a.payload.val ≠ none
          rw [chosen_same T.net still.choosing T.paths T.store stored now id flow choice way fal]
          exact travels goes
        · exact .inl (by rw [inputEq]; exact waits)
      records := fun m declared' p => (T.records m p).imp_right fun ⟨ours, eq'⟩ =>
        .inl ⟨HostArm.sole owned declared' mem ours, .inr ⟨came, eq'.symm⟩⟩
      content := by
        intro p
        by_cases new : ∃ c ∈ l.rows, Arrives c.wire ∧ c.wire.payload = p
        · obtain ⟨c, there, goes, rfl⟩ := new
          exact .inr (.inr (.inr (.inl (unissued c there goes))))
        by_cases eq : p = a.payload.val
        · exact .inr (.inr (.inl ⟨came, eq.symm⟩))
        · refine .inl ?_
          change content shown p = content x p
          unfold content
          rw [T.other p eq fun c there goes eq' => new ⟨c, there, goes, eq'⟩]
      sends := by
        intro c inside goes
        obtain ⟨c, there, rfl⟩ := List.mem_map.mp inside
        obtain ⟨d, _, _, now⟩ := control c there goes
        change content shown c.wire.payload ≠ none
        simp [content, now]
      carries := fun c inside timer => by
        have := timer.1
        rcases body.untimed inside with k | k <;> rw [k] at this <;> cases this
      flies := fun c inside is => by
        obtain ⟨c, there, rfl⟩ := List.mem_map.mp inside
        rcases first' c there with woken | first
        · have := woken.wire.1; rw [is] at this; cases this
        · exact .inl (.inr first.lane)
      unchanged := by
        rintro p ⟨e0, was, marked⟩ kept''
        obtain ⟨t, now⟩ := Option.ne_none_iff_exists'.mp kept''
        obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp now
        refine ⟨e', now, ?_⟩
        rcases entry p e' now with ⟨c, there, goes, rfl⟩ | ⟨e1, was', ⟨alike, _⟩ | ⟨_, _, _, cut⟩, _⟩
        · obtain ⟨_, _, none, _⟩ := control c there goes
          rw [none] at was; cases was
        · obtain rfl := Option.some.inj (was.symm.trans was')
          exact alike.kind.trans marked
        · exact cut.header
      shortened := by
        rintro p ⟨e', now, marked⟩
        rcases entry p e' now with ⟨c, there, goes, rfl⟩ | ⟨e0, was, ⟨alike, _⟩ | ⟨rfl, _, short, cut⟩, _⟩
        · obtain ⟨d, ok, _, now'⟩ := control c there goes
          obtain rfl := Option.some.inj (now'.symm.trans now)
          exact absurd marked (plainC ok)
        · exact .inl ⟨e0, was, alike.kind.symm.trans marked⟩
        · obtain ⟨data, enabled, waits⟩ := sized (by rw [short]; rfl)
          exact .inr ⟨rfl, rfl, kindE, data, enabled, waits⟩
      portUse := by
        intro _ c inside _ data
        obtain ⟨c, there, rfl⟩ := List.mem_map.mp inside
        rcases first' c there with woken | first
        · exact .inr (.inl ((T.names c there woken).resolve_right fun other => other data))
        · exact absurd (by rw [data]; rfl) first.lane
      resides :=
        { waits := by
            intro all p waits
            change content shown p ≠ none
            rcases body.mem.mp waits with ⟨placed, rfl⟩ | waits
            · obtain ⟨d, _, now, _⟩ := T.joins placed
              simp [content, now, alive]
            · have same : content shown p = content x p := by
                unfold content
                rw [tableO .switch R oldRow p (List.mem_append_left _ waits) fun eq => away .switch R oldRow (eq ▸ waits)]
              rw [same]
              exact all p (by rw [inputEq]; exact waits)
          ends := by
            intro p how now
            have now : content shown p ≠ none := now
            by_cases new : ∃ c ∈ l.rows, Arrives c.wire ∧ c.wire.payload = p
            · obtain ⟨c, there, goes, eq⟩ := new
              exact .inr ⟨_, List.mem_map_of_mem there, .inl goes, eq⟩
            refine .inl (body.mem.mpr ?_)
            by_cases eq : p = a.payload.val
            · subst eq
              cases where' : l.place with
              | some i => exact .inl ⟨rfl, rfl⟩
              | none =>
                obtain ⟨t, step, now'⟩ := T.ends where'
                exact absurd (dropped_content step now') now
            · rcases how with waits | ⟨_, eq'⟩ | gone
              · exact .inr (by rw [inputEq] at waits; exact waits)
              · exact absurd eq'.symm eq
              · refine absurd ?_ now
                unfold content
                rw [T.other p eq fun c there goes eq' => new ⟨c, there, goes, eq'⟩]
                exact gone
          serves := fun p now => .inl ⟨by rw [inputEq]; exact now, fun done => by
            have := done.1; change kind a.kind = _ at this; rw [kindA] at this; cases this⟩
          pairs := fun c inside done => by rcases body.untimed inside with k | k <;> rw [k] at done <;> cases done
          wakes := by
            intro c inside is
            obtain ⟨c, there, rfl⟩ := List.mem_map.mp inside
            rcases T.sends c there with woken | ⟨d, ok, _⟩
            · exact congrArg UScalar.val woken.now
            · have := ok.kind; change EventProof.kind c.event.kind = _ at is; rw [this] at is; cases is
          logs := logs_kept (SPRAY := SPRAY) (net := net) (fits := fits) (r := result) mem T.segments kept' } }
  -- The records of the call are those of the event.
  have booked : Ledger.notes kindOf (l.notes a e.descriptor) = result.notes := by
    refine landed_notes (R := Role H) (n := mid) (l := l) faces.id wireA ?_ faces.bit fun short => ⟨T.cutting short, Bool.eq_false_iff.mpr fun on' => short (T.marking on').2.2.1⟩
    unfold isPfcPayload
    rw [kindO]
    cases kindOf e.descriptor.kind <;> simp [PacketKind.deliveryLane]
  -- The table and the record give the packet the same CE bit.
  have reported : ∀ q ∈ result.observedPackets, q.id = a.payload.val ∧ q.ecnMarked = (e.descriptor.ecn_marked || l.mark) := by
    intro q inside
    simp only [result, landed] at inside
    split at inside
    · cases inside
    · obtain rfl := List.mem_singleton.mp inside
      exact ⟨rfl, by rw [← faces.bit]; rfl⟩
  have control' : result.observedPackets = [] → l.mark = false := by
    intro none'
    cases on : l.mark with
    | false => rfl
    | true =>
      have data := kindP (T.marking on).2.1
      simp [result, landed, isPfcPayload, data, PacketKind.deliveryLane] at none'
  have keepsMarks : KeepsMarks x shown before result.observedPackets := by
    intro p e' now
    by_cases eq : p = a.payload.val
    · subst eq
      have bit' : e'.descriptor.ecn_marked = (e.descriptor.ecn_marked || l.mark) := by
        cases where' : l.place with
        | some i =>
          obtain ⟨d, how, now', _⟩ := T.joins (by rw [where']; rfl)
          rw [now'] at now
          rw [← Option.some.inj now]
          exact bitA how
        | none =>
          have off : l.mark = false := by
            cases on : l.mark with
            | false => rfl
            | true => have := (T.marking on).1; rw [where'] at this; cases this
          obtain ⟨t, step, now'⟩ := T.ends where'
          have ended := PacketEnd.ended (S := hostStorage fix.sent) (image := image) (before := before) (course := course)
            (e := project fix.marks a) real (fun m declared' => by
              have at4 := sync.arena m declared'
              change (((hostStorage fix.sent).rows x m.kind).map _)[m.stateSlot]? = _ at at4
              rwa [List.getElem?_map] at at4) on live.1 came step
          obtain ⟨e0, was, desc, _⟩ := ended.kept _ e' (now' ▸ now)
          rw [desc, ← Option.some.inj (stored.symm.trans was), off, Bool.or_false]
      cases seen : result.observedPackets with
      | nil => exact .inr (.inr ⟨fun _ q inside => (nomatch inside), .inl ⟨e, stored, by rw [bit', control' seen, Bool.or_false]⟩⟩)
      | cons q rest =>
        have inside : q ∈ result.observedPackets := seen ▸ List.mem_cons_self
        obtain ⟨id, same⟩ := reported q inside
        cases on : (e.descriptor.ecn_marked || l.mark) with
        | true => exact .inr (.inl ⟨q, List.mem_cons_self, id, same.trans on⟩)
        | false =>
          exact .inr (.inr ⟨fun on' => absurd ((bit'.trans on).symm.trans on') (by simp),
            .inl ⟨e, stored, by rw [bit', on]; exact (Bool.or_eq_false_iff.mp on).1⟩⟩)
    · by_cases new : ∃ c ∈ l.rows, Arrives c.wire ∧ c.wire.payload = p
      · obtain ⟨c, there, goes, rfl⟩ := new
        obtain ⟨d, ok, _, now'⟩ := control c there goes
        obtain rfl := Option.some.inj (now'.symm.trans now)
        exact .inr (.inr ⟨fun on' => absurd (ok.bit.symm.trans on') (by simp),
          .inr ⟨ok.bit, unissued_free wf sound issued (unissued c there goes)⟩⟩)
      rw [T.other p eq fun c there goes eq' => new ⟨c, there, goes, eq'⟩] at now
      exact .inr (.inr ⟨fun _ q inside is => eq (is.symm.trans (reported q inside).1), .inl ⟨e', now, rfl⟩⟩)
  -- The packets that are still on their links.
  have ordered : ∀ c ∈ result.children, (project fix.marks a).key.timeNs ≤ c.key.timeNs := fun c inside => body.later inside
  have untimed : ∀ c ∈ result.children, c.kind ≠ .txComplete := fun c inside done => by
    rcases body.untimed inside with k | k <;> rw [k] at done <;> cases done
  have others' : ∀ p e', packets shown p = some e' → (p ≠ a.payload.val ∨ l.shortened = none) →
      (∃ v, packets x p = some v ∧ Alike e'.descriptor v.descriptor ∧ e'.resident.transmitters = v.resident.transmitters) ∨
      (packets x p = none ∧ kindOf e'.descriptor.kind ≠ .roceTrimmed ∧ ∀ b ∈ before.pending, b.kind = .txComplete → b.payload ≠ p) := by
    intro p e' now apart'
    rcases entry p e' now with ⟨c, there, goes, rfl⟩ | ⟨e0, was, ⟨alike, _⟩ | ⟨eq, _, short, _⟩, count, _⟩
    · obtain ⟨d, ok, none, now'⟩ := control c there goes
      obtain rfl := Option.some.inj (now'.symm.trans now)
      exact .inr ⟨none, plainC ok, unissued_free wf sound issued (unissued c there goes)⟩
    · exact .inl ⟨e0, was, alike, count⟩
    · rcases apart' with ne | none'
      · exact absurd eq ne
      · rw [short] at none'; cases none'
  have copied' : SavedCopies image shown (materializeScalarResult image mid (project fix.marks a) result before) := by
    cases short : l.shortened with
    | none => exact copied.kept wf.1 live.1 (by rw [kindE]; simp) ordered untimed (fun p => T.lengths p (.inr short)) fun p e' now => others' p e' now (.inr short)
    | some size =>
      obtain ⟨d, how, now, _⟩ := T.joins (T.cutting (by rw [short]; simp))
      obtain ⟨cut, t, setting, least⟩ := shape how short
      have whole : kindOf e.descriptor.kind ≠ .roceTrimmed := by
        obtain ⟨⟨_, _, k, _⟩, _⟩ := cut; rw [k]; simp [kindOf]
      have read' : ∀ m ∈ image.nodes, ((hostStorage fix.sent).rows x m.kind)[m.stateSlot]?.map
          (decode (R := Role H) ((hostStorage fix.sent).table x)) = some (before.localState m) := by
        intro m declared'
        have := sync.arena m declared'
        change (((hostStorage fix.sent).rows x m.kind).map _)[m.stateSlot]? = _ at this
        rwa [List.getElem?_map] at this
      refine copied.cut wf.1 live.1 (by rw [kindE]; simp) ordered untimed attempts (told' cut) stored now cut setting least ?_
        (T.saves (by rw [short]; simp)) ?_ ?_ (fun p ne => T.lengths p (.inl ne)) fun p e' ne now => others' p e' now (.inl ne)
      · change image.packetIdentity a.payload.val = _
        rw [listed.packet identity, Facts.intact whole]; rfl
      · intro busy
        have count := real.counted _ e stored
        have one := sole_sender owned ids (filled trace) read' sound on point.flight point.serves live kindE
          (kindP (by obtain ⟨⟨_, _, k, _⟩, _⟩ := cut; rw [k]; rfl)) (by change serving _ x a.payload.val ≠ 0; rw [count]; exact busy)
        exact ⟨count.symm.trans one.1, one.2⟩
      · intro b pending done is
        obtain ⟨_, m, member, home, _⟩ := wf.2.2.2.1 b pending
        have serves := (sound.serving b pending done m member home.symm).1
        rw [is, SwitchArm.input (sync.arena m member) (List.getElem?_eq_getElem (range _ member))] at serves
        exact busyA (List.getElem_mem (range _ member)) (Option.mem_toList.mp serves)
  refine ⟨seq, l.rows, none, result, ⟨⟨p, R.queue, R.busy, bits, l, body⟩, start, grown, marked', ?_, ?_, ?_, ?_,
    fun sees => Reports.step sees wf (.of booked) T.noted keepsMarks fun c inside done => ?_,
    .none T.paths (firstSent_own (fun q inside => (reported q inside).1) (.inl (congrArg EventProof.kind kindA)))⟩⟩
  · rw [held]
    change shown.superseded_timers.val = x.superseded_timers.val ++ []
    rw [T.timers, List.append_nil]
  · change Model.arena (hostStorage fix.sent) shown = _
    rw [wrote.arena, written]; rfl
  · exact wrote.cursor owned ids range mem cursorN
  · rw [rest']
    refine ⟨wrote.range range, real', ?_, ?_, moves.course, ?_, moves.issued, ⟨lining.step ?_, copied'⟩,
      stays ⟨p, R.queue, R.busy, bits, l, body⟩ (start.trans counter) grown marked'
        ((congrArg (fun t => t.val) T.timers).trans timeless) stores moves⟩
    · intro r inside
      rw [T.own] at inside
      rcases List.mem_or_eq_of_mem_set inside with old' | rfl
      · exact fine r old'
      · rw [restN]; exact T.good
    · exact sound.step wf.1 ids mem live.1 rfl (body.effects before).wire keeps
    · refine ticking.step wf.1 mem live.1 (least_first live) ⟨?_, T.behind, fun c inside => body.later inside⟩
      have := T.clock
      rw [T.row] at this
      exact this
    · have := T.lines
      rw [cursorN] at this
      exact this
  · -- The call plans no completion.
    rcases body.untimed inside with k | k <;> rw [k] at done <;> cases done

end DispatchProof.SwitchReady
