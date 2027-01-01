import Proof.Dispatch.HostPort
import Proof.Dispatch.Queues
import Proof.Dispatch.HostState
import Proof.Dispatch.CompletionArm
import Proof.Dispatch.HostArm
import Proof.Dispatch.KeepCopies
import Proof.Dispatch.JoinCopies

/-! # New packets in a host's queue, on the shipped state

`Seats` says in rows what one call does to the run: one host gets a new queue, a new
private rest and a new cursor, and packets enter the shared table. `Seats.settles`
draws every consequence that does not depend on the body of the arm.
`Seats.shown` is the rest of the argument for the body `Queues`. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

/-- **What a call that queues packets does to the run.** The host at `slot` has row
    `R` before and `N` after. Its packet in service stays. -/
structure Seats (sentBits : SentBits) (x y : Rust) (slot : Nat) (R N : Row Kept)
    (j : Join) (echoes : Bool) (seq : U64) (sends : Nat) : Prop where
  old : ((hostStorage sentBits).rows x .host)[slot]? = some R
  own : (hostStorage sentBits).rows y .host = ((hostStorage sentBits).rows x .host).set slot N
  switches : (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch
  same : N = Row.one j.queue R.busy R.sent N.wake R.departed (seq.val + sends) N.rest
  start : R.cursor = seq.val
  whole : y.local_node = x.local_node
  single : Routing.Inventory y.image y.switch_states.val
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  net : y.image = x.image
  /-- The new packets were not in the store. They enter it alive, and an echo with the
      bit of the event. -/
  absent : ∀ p ∈ j.fresh ++ j.later, packets x p = none
  enter : ∀ p ∈ j.fresh ++ j.later, ∃ e, packets y p = some e ∧
    e.descriptor.ecn_marked = (echoes && j.echo.contains p) ∧ e.resident.terminal = false ∧ e.resident.transmitters = 0
  /-- An older packet keeps what the run fixed, its CE bit and its transmissions. -/
  kept : ∀ p, p ∉ j.fresh ++ j.later → ∀ e', packets y p = some e' → ∃ e, packets x p = some e ∧
    Alike e'.descriptor e.descriptor ∧ e'.descriptor.ecn_marked = e.descriptor.ecn_marked ∧
    e'.resident.transmitters = e.resident.transmitters
  /-- A host builds whole packets. -/
  intact : ∀ p ∈ j.fresh ++ j.later, ¬IsHeader y p
  /-- The call saves no length for a transmission. That happens only where a switch cuts a packet. -/
  lengths : ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p

/-- What the call may change for older packets: the source time of a packet that is
    nowhere, and the end of a packet that waits nowhere. -/
structure Apart (sentBits : SentBits) (image : SimulationImage (family (Role Kept))) (x y : Rust)
    (before : MachineState (family (Role Kept))) (j : Join) : Prop where
  moved : ∀ p, p ∉ j.fresh ++ j.later →
    (hostStorage sentBits).table y p = (hostStorage sentBits).table x p ∨
    ∀ m ∈ image.nodes, p ∉ (before.localState m).wireCopies
  ended : ∀ p e', p ∉ j.fresh ++ j.later → packets y p = some e' → e'.resident.terminal = true →
    (∃ e, packets x p = some e ∧ e.resident.terminal = true) ∨
    p ∉ j.queue ∧ (∀ m ∈ image.nodes, p ∉ (before.localState m).serviceQueue) ∧ 0 < e'.resident.transmitters
  /-- An older packet that ended stays ended. -/
  over : ∀ p, p ∉ j.fresh ++ j.later → content x p = none → content y p = none

/-- Every row of the tables is the row of a declared LP. -/
def Filled (sentBits : SentBits) (image : SimulationImage (family (Role Kept))) (x : Rust) : Prop :=
  ∀ k, ((hostStorage sentBits).rows x k).length = (image.stateArena k).length

variable {x y : Rust} {R N : Row Kept} {j : Join} {echoes : Bool} {seq : U64} {sends : Nat}
  {image : SimulationImage (family (Role Kept))} {before : MachineState (family (Role Kept))}
  {id place : Nat}

/-- A packet of a row is at the row's LP. -/
theorem Filled.at_node (filled : Filled sentBits image x) (owned : ExactStateOwnership image)
    (read : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m))
    {k : NodeKind} {i : Nat} {r : Row (Role Kept k)} (here : ((hostStorage sentBits).rows x k)[i]? = some r) :
    ∃ m ∈ image.nodes, m.kind = k ∧ m.stateSlot = i ∧ (∀ p, p ∈ r.queue ↔ p ∈ (before.localState m).serviceQueue) ∧
      ∀ p, p ∈ r.wire ↔ p ∈ (before.localState m).wireCopies := by
  obtain ⟨fits, _⟩ := List.getElem?_eq_some_iff.mp here
  rw [filled k] at fits
  obtain ⟨m, mem, rfl, rfl, _⟩ := (owned.2 _ _).mp fits
  have at' := read m mem
  rw [here] at at'
  have at' := Option.some.inj at'
  exact ⟨m, mem, rfl, rfl, fun p => by rw [← at']; rfl, fun p => by rw [← at']; rfl⟩

theorem Seats.table (E : Seats sentBits x y place R N j echoes seq sends) {p : Nat}
    (new : p ∈ j.fresh ++ j.later) :
    ((hostStorage sentBits).table y p).any Resident.marked = (echoes && j.echo.contains p) := by
  obtain ⟨e, stored, bit, _⟩ := E.enter p new
  change ((packets y p).map resident).any _ = _
  rw [stored]; exact bit

theorem Seats.bit (E : Seats sentBits x y place R N j echoes seq sends) {p : Nat}
    (old : p ∉ j.fresh ++ j.later) (stored : packets y p ≠ none) :
    ((hostStorage sentBits).table y p).any Resident.marked =
      ((hostStorage sentBits).table x p).any Resident.marked := by
  obtain ⟨e', now⟩ := Option.ne_none_iff_exists'.mp stored
  obtain ⟨e, was, _, bit, _⟩ := E.kept p old e' now
  change ((packets y p).map resident).any _ = ((packets x p).map resident).any _
  rw [now, was]; exact bit

/-- A packet that is stored after the call has the form that it had. -/
theorem Seats.header_kept (E : Seats sentBits x y place R N j echoes seq sends) {p : Nat}
    (stored : packets y p ≠ none) : IsHeader y p ↔ IsHeader x p := by
  obtain ⟨e', now⟩ := Option.ne_none_iff_exists'.mp stored
  by_cases new : p ∈ j.fresh ++ j.later
  · refine iff_of_false (E.intact p new) ?_
    rintro ⟨e, was, _⟩
    rw [E.absent p new] at was; cases was
  · obtain ⟨e, was, alike, _⟩ := E.kept p new e' now
    constructor
    · rintro ⟨v, at', cut⟩
      obtain rfl := Option.some.inj (now.symm.trans at')
      exact ⟨e, was, alike.kind.symm.trans cut⟩
    · rintro ⟨v, at', cut⟩
      obtain rfl := Option.some.inj (was.symm.trans at')
      exact ⟨e', now, alike.kind.trans cut⟩

/-- A cut packet and the packet that it was go over the same links. -/
theorem _root_.DispatchProof.SwitchArm.Facts.travels.original {t : SwitchArm.Facts} (goes : t.travels)
    (net : RustTime.image.SimulationImage) : (t.original net).travels := by
  unfold Facts.original
  split
  · rfl
  · exact goes

/-- **The records of a call that queues packets** are those of its event `t`, and keep the CE bits.
    `echoed` and `parent` say that the event records the bit of an echo and of its own packet. -/
theorem Seats.reports (E : Seats sentBits x y place R N j echoes seq sends) {n : NodeDescriptor} {e : DaysExecutor.Event}
    {t : TransitionResult (family (Role Kept)) n.kind} {es : List Ledger.Entry} (reports : Reports x before)
    (wf : MachineWellFormed image before) (booked : Ledger.Booked kindOf before.observedPackets es t.notes)
    (wrote : Completion.Wrote es x y)
    (unused : ∀ p ∈ j.fresh ++ j.later, ∀ b ∈ before.pending, b.kind = .txComplete → b.payload ≠ p)
    (calm : ∀ c ∈ t.children, c.kind ≠ .txComplete)
    (echoed : echoes = true → ∀ p ∈ j.echo, ∃ q ∈ t.observedPackets, q.id = p ∧ q.ecnMarked = true)
    (parent : ∀ q ∈ t.observedPackets, q.id ∉ j.fresh ++ j.later → ∀ e, packets y q.id = some e →
      e.descriptor.ecn_marked = true → ∃ r ∈ t.observedPackets, r.id = q.id ∧ r.ecnMarked = true) :
    Reports y (materializeScalarResult image n e t before) := by
  refine reports.step wf booked wrote (fun p e' now => ?_) fun c mem is => absurd is (calm c mem)
  by_cases new : p ∈ j.fresh ++ j.later
  · obtain ⟨e, stored, bit, _⟩ := E.enter p new
    obtain rfl := Option.some.inj (stored.symm.trans now)
    by_cases on : e.descriptor.ecn_marked = true
    · rw [on] at bit
      have both := Bool.and_eq_true_iff.mp bit.symm
      exact .inr (.inl (echoed both.1 p (by simpa using both.2)))
    · exact .inr (.inr ⟨fun h => absurd h on, .inr ⟨by simpa using on, unused p new⟩⟩)
  · obtain ⟨e, was, _, bit, _⟩ := E.kept p new e' now
    by_cases on : e'.descriptor.ecn_marked = true ∧ ∃ q ∈ t.observedPackets, q.id = p
    · obtain ⟨on, q, mem, rfl⟩ := on
      exact .inr (.inl (parent q mem new e' now on))
    · exact .inr (.inr ⟨fun h q mem is => on ⟨h, q, mem, is⟩, .inl ⟨e, was, bit.symm⟩⟩)

/-- **What follows from `Seats` for the run**, whatever the body of the arm reports. -/
structure Settled (sentBits : SentBits) (image : SimulationImage (family (Role Kept))) (course : Course)
    (reads' : DispatchProof.Reads (family (Role Kept)) Rust SwitchArm.Facts SideRecords (Option spray.DecodedPath))
    (x y : Rust) (before : MachineState (family (Role Kept))) (n : NodeDescriptor) (a : Raw) (mark : Bool)
    (R : Row Kept) (N : Row (Role Kept n.kind)) (j : Join) (rows : List Recorded)
    (r : TransitionResult (family (Role Kept)) n.kind) : Prop where
  joins : Model.Joins image n a mark (counters payloads (before.localState n)) (counters payloads r.nextState)
    R.queue R.busy ((before.localState n).marked) j rows
  wrote : Model.Wrote (hostStorage sentBits) x y n N
  written : decode (R := Role Kept) ((hostStorage sentBits).table y) N = r.nextState
  real : Real (hostStorage sentBits) y
  keeps : Keeps image before n (wire a mark) r
  moves : Moves image (counters payloads) course before n (wire a mark) r
  stores : Stores image course reads' x y before n (wire a mark) r
  /-- The packet that leaves has no CE bit. -/
  plain : ∀ row ∈ rows, j.Leaves image a row → ∃ u, content y row.event.payload.val = some u ∧ u.2.ecn_marked = false

/-- The state of the host after the call. `t` is the packet table then. -/
def hostAfter (old : RoleState (family (Role Kept)) .host) (t : Nat → Option Model.Resident) (a : Raw) (mark : Bool)
    (R N : Row Kept) (j : Join) : RoleState (family (Role Kept)) .host :=
  ⟨{ old.privateState with
      wake := N.wake, cursor := N.cursor, waiting := j.queue.map fun p => (t p).map Resident.seen, rest := N.rest },
    j.queue, R.busy.toList, j.marks a mark R.busy old.marked⟩

/-- A stored packet that has not ended shows its content. -/
theorem content_alive {z : Rust} {p : Nat} {e : StoreSpec.Entry RustTime.image.PacketDescriptor} (stored : packets z p = some e)
    (alive : e.resident.terminal = false) : content z p ≠ none := by
  simp [content, stored, alive]

/-- A host sends no completion. -/
theorem own_calm {j : Join} {a : Raw} {r : Recorded} (own : j.Own image a r) : r.wire.kind ≠ .txComplete := by
  intro is
  change kind r.event.kind = _ at is
  rcases own with ⟨_, _, k | ⟨k, _⟩ | k | ⟨k, _⟩⟩ | leaves
  all_goals first | (rw [k] at is; cases is) | (rw [leaves.kind] at is; cases is)

/-- **What a call that queues packets leaves for a later run.** `now` says that a wake is due at once, `holds`
    that the packet of the event is over unless it waits here or an event of the call has it, and `logs`
    what the table of sent segments takes (`Seats.logs`). -/
theorem Seats.resides {a : Raw} {mark : Bool} {rows : List Recorded} {marks : List Nat} {SPRAY : Bool}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {r : TransitionResult (family (Role Kept)) .host}
    (E : Seats sentBits x y place R N j mark seq sends) (apart : Apart sentBits image x y before j)
    (joins : Model.Joins image ⟨id, .host, place⟩ a mark R.rest.payloads N.rest.payloads R.queue R.busy marks j rows)
    (here : (before.localState ⟨id, .host, place⟩).serviceQueue = R.queue ∧
      (before.localState ⟨id, .host, place⟩).committedService = R.busy.toList)
    (after : r.nextState.serviceQueue = j.queue ∧ r.nextState.committedService = R.busy.toList)
    (sent : r.children = rows.map Recorded.wire) (kind' : a.kind ≠ .TxComplete)
    (tables : ∀ p ∈ R.queue, (hostStorage sentBits).table y p = (hostStorage sentBits).table x p)
    (arrives : j.stays = true → ∃ e, packets y a.payload.val = some e ∧ e.resident.terminal = false)
    (laters : ∀ r ∈ rows, r.event.kind = .PacingTimer → r.event.payload.val ∈ j.later →
      Deferred (image.packetIdentity r.event.payload.val).kind)
    (now : ∀ r ∈ rows, r.event.kind = .TxReady → r.event.key.time_ns = a.key.time_ns)
    (holds : j.stays = false → Arrives (wire a mark) ∨ Books image (wire a mark) → content y a.payload.val ≠ none →
      ∃ r ∈ rows, (r.event.kind = .RemoteArrival ∨ Books image r.wire) ∧ r.event.payload.val = a.payload.val)
    (logs : HostArm.SentOnce x → (∀ p, HostArm.SentHas x p → Below image (counters payloads) before p) →
      HostArm.SentOnce y ∧ ∀ p, HostArm.SentHas y p → HostArm.SentHas x p ∨ p ∈ j.queue) :
    Resides image (reads (H := Kept) SPRAY net fits payloads) x y before ⟨id, .host, place⟩ (wire a mark) r := by
  have old : ∀ p ∈ R.queue, p ∉ j.fresh ++ j.later := fun p waits new =>
    (joins.unused p new).1 (List.mem_append_left _ waits)
  have child : ∀ c ∈ r.children, ∃ row ∈ rows, row.wire = c := fun c mem => List.mem_map.mp (sent ▸ mem)
  refine
    { waits := fun all p waits => ?_, ends := fun p came now' => ?_, serves := fun p serves => .inl ⟨?_, fun done => ?_⟩
      pairs := fun c mem done => ?_, wakes := fun c mem wake => ?_, logs := fun once below => (logs once below).imp_right fun from' p has => (from' p has).imp_right (⟨after.1 ▸ ·, rfl⟩) }
  · rw [after.1] at waits
    change content y p ≠ none
    rcases joins.mem.mp waits with waiting | own | fresh
    · have was : content x p ≠ none := all p (here.1 ▸ waiting)
      obtain ⟨u, was⟩ := Option.ne_none_iff_exists'.mp was
      obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp was
      have same : (packets y p).map resident = (packets x p).map resident := tables p waiting
      rw [stored] at same
      obtain ⟨e', stored', _⟩ := Option.map_eq_some_iff.mp same
      refine content_alive stored' (Bool.eq_false_iff.mpr fun gone => ?_)
      rcases apart.ended p e' (old p waiting) stored' gone with ⟨e0, was0, gone0⟩ | ⟨off, _⟩
      · obtain rfl := Option.some.inj (stored.symm.trans was0)
        rw [gone0] at is; cases is
      · exact off waits
    · obtain ⟨on, rfl⟩ := Join.of_own own
      obtain ⟨e, stored, alive⟩ := arrives on
      exact content_alive stored alive
    · obtain ⟨e, stored, _, alive, _⟩ := E.enter p (List.mem_append_left _ fresh)
      exact content_alive stored alive
  · rw [after.1]
    rcases came with waiting | ⟨comes, rfl⟩ | gone
    · exact .inl (joins.mem.mpr (.inl (here.1 ▸ waiting)))
    · cases on : j.stays with
      | true => exact .inl (joins.mem.mpr (.inr (.inl (by simp [Join.own, on, wire]))))
      | false =>
        obtain ⟨row, there, how, same⟩ := holds on comes now'
        exact .inr ⟨row.wire, sent ▸ List.mem_map_of_mem there, how.imp_left fun k => .inl (by change kind row.event.kind = _; rw [k]; rfl), same⟩
    · by_cases new : p ∈ j.fresh ++ j.later
      · rcases List.mem_append.mp new with fresh | later
        · exact .inl (joins.mem.mpr (.inr (.inr fresh)))
        · obtain ⟨row, there, brings⟩ := List.mem_filterMap.mp (joins.brought.symm ▸ later)
          unfold Join.brings at brings
          split at brings
          · rename_i k
            exact .inr ⟨row.wire, sent ▸ List.mem_map_of_mem there, .inl (.inr (by change kind row.event.kind = _; rw [k]; rfl)), Option.some.inj brings⟩
          · rename_i k
            split at brings
            · rename_i inside
              exact .inr ⟨row.wire, sent ▸ List.mem_map_of_mem there, .inr ⟨by change kind row.event.kind = _; rw [k]; rfl, laters row there k inside⟩,
                Option.some.inj brings⟩
            · cases brings
          · cases brings
      · exact absurd (apart.over p new gone) now'
  · rw [after.2] at serves; exact here.2.symm ▸ serves
  · have : kind a.kind = .txComplete := done.1
    cases k : a.kind <;> rw [k] at this <;> first | exact kind' k | cases this
  · obtain ⟨row, there, rfl⟩ := child c mem
    exact absurd done (own_calm (joins.children row there))
  · obtain ⟨row, there, rfl⟩ := child c mem
    have wake : kind row.event.kind = .txReady := wake
    exact congrArg (·.val) (now row there (by cases k : row.event.kind <;> rw [k] at wake <;> first | rfl | cases wake))

/-- **From rows to the machine.** `arrives` says that a packet that comes to wait is
    alive and that the event has the bit that the store has for it. -/
theorem Seats.settles {a : Raw} {mark : Bool} {course : Course} {rows : List Recorded}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {r : TransitionResult (family (Role Kept)) .host}
    (E : Seats sentBits x y place R N j mark seq sends) (apart : Apart sentBits image x y before j)
    (real : Real (hostStorage sentBits) x) (filled : Filled sentBits image x)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (canonical : CanonicalPending before.pending)
    (read : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m))
    (sound : Sound image before) (on : OnCourse image course before)
    (issued : Issued image (counters payloads) before) (booked : Booked image (counters payloads) before)
    (carried : ∀ b ∈ before.pending, Books image b → ∃ u, content x b.payload = some u ∧ ForLater u)
    (mem : (⟨id, .host, place⟩ : NodeDescriptor) ∈ image.nodes) (owner : id = a.target.val)
    (live : wire a mark ∈ before.pending) (event : EventMarkValid image (wire a mark))
    (kind' : a.kind ≠ .TxComplete) (stays : j.stays = true → a.kind = .PacketArrival ∨ Books image (wire a false))
    (arrives : j.stays = true → (∃ e, packets y a.payload.val = some e ∧ e.resident.terminal = false) ∧
      ((hostStorage sentBits).table x a.payload.val).any Resident.marked = mark)
    (order : j.queue.Perm (R.queue ++ j.own a ++ j.fresh)) (grows : R.rest.payloads ≤ N.rest.payloads)
    (new : (j.fresh ++ j.later).Nodup)
    (counted : ∀ p ∈ j.fresh ++ j.later, p % image.nodes.length = id ∧
      R.rest.payloads ≤ p / image.nodes.length ∧ p / image.nodes.length < N.rest.payloads)
    (echo : ∀ p ∈ j.echo, p ∈ j.fresh ∧ a.kind = .RemoteArrival ∧
      (image.packetIdentity a.payload.val).kind = .data ∧ (image.packetIdentity p).kind = .feedback ∧
      (image.packetIdentity p).flow = (image.packetIdentity a.payload.val).flow)
    (brought : rows.filterMap j.brings = j.later)
    (children : ∀ r ∈ rows, j.Own image a r)
    (again : ∀ r ∈ rows, ∀ r' ∈ rows, Books image r.wire → Books image r'.wire →
      r.event.payload.val = a.payload.val → r'.event.payload.val = a.payload.val → r = r')
    (phases : ∀ row ∈ rows, row.event.key.phase.val = eventPhase (kind row.event.kind))
    (heads : ∀ row ∈ rows, row.event.kind = .PacketArrival →
      (image.packetIdentity row.event.payload.val).kind = .data ∧ (course row.event.payload.val).head? = some id)
    (starts : ∀ p ∈ j.fresh ++ j.later, id ∈ course p)
    (home : j.stays = true → Books image (wire a mark) → id ∈ course a.payload.val)
    (onward : Onward image course a rows)
    (after : r.nextState = hostAfter (before.localState ⟨id, .host, place⟩) ((hostStorage sentBits).table y) a mark R N j)
    (sent : r.children = rows.map Recorded.wire)
    (still : (reads (H := Kept) SPRAY net fits payloads).still x) (paths : PreservesPaths x y)
    (noted : ∀ p, Noted y p → Noted x p ∨ p ∈ j.queue)
    (renewed : Renewed R.rest N.rest) (flag : y.has_selective_roce = x.has_selective_roce)
    (form : tabled y.hosts = tabled x.hosts)
    (segments : Segments net y.tcp_sent_segments)
    (shows : ∀ p, p ∉ j.fresh ++ j.later → content y p = content x p ∨ p ∈ R.queue ∨
      Arrives (wire a mark) ∧ a.payload.val = p ∨ ¬Below image (counters payloads) before p ∨
      (j.stays = true ∨ Books image (wire a false) ∧
        ∀ r ∈ rows, r.event.kind = .RemoteArrival ∨ Books image r.wire → r.event.payload.val ≠ p) ∧ a.payload.val = p)
    (fit : ∀ p ∈ j.fresh ++ j.later, ∀ e, packets y p = some e → fits (factsOf e.descriptor))
    (laters : ∀ r ∈ rows, r.event.kind = .PacingTimer → r.event.payload.val ∈ j.later →
      Deferred (image.packetIdentity r.event.payload.val).kind ∧
        ∀ e, packets y r.event.payload.val = some e → e.descriptor.kind = .Data ∨ e.descriptor.kind = .StageNotify)
    (queued : ∀ p ∈ j.own a ++ j.fresh, (∃ e, packets y p = some e ∧ (factsOf e.descriptor).travels) ∧
      chosenPath SPRAY y p ≠ none)
    (records : ∀ m ∈ image.nodes, ∀ p, HostArm.held y m p = HostArm.held x m p ∨
      m = ⟨id, .host, place⟩ ∧ (p ∈ j.queue ++ R.busy.toList ∨ Arrives (wire a mark) ∧ a.payload.val = p))
    (now : ∀ r ∈ rows, r.event.kind = .TxReady → r.event.key.time_ns = a.key.time_ns)
    (holds : j.stays = false → Arrives (wire a mark) ∨ Books image (wire a mark) → content y a.payload.val ≠ none →
      ∃ r ∈ rows, (r.event.kind = .RemoteArrival ∨ Books image r.wire) ∧ r.event.payload.val = a.payload.val)
    (logs : HostArm.SentOnce x → (∀ p, HostArm.SentHas x p → Below image (counters payloads) before p) →
      HostArm.SentOnce y ∧ ∀ p, HostArm.SentHas y p → HostArm.SentHas x p ∨ p ∈ j.queue) :
    Settled sentBits image course (reads SPRAY net fits payloads) x y before ⟨id, .host, place⟩ a mark R N j rows r := by
  let mid : NodeDescriptor := ⟨id, .host, place⟩
  have here : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := by
    have := read mid mem
    have old := E.old
    change ((hostStorage sentBits).rows x .host)[place]?.map _ = _ at this
    rw [old] at this
    exact (Option.some.inj this).symm
  have held : (before.localState mid).wireCopies = R.queue ++ R.busy.toList := by rw [here, decode_host (host_layout E.old)]; rfl
  have once : (R.queue ++ R.busy.toList).Nodup := held ▸ sound.copies mid mem
  have start' : R.rest.payloads = counters payloads (before.localState mid) := by rw [here]; rfl
  have stop : N.rest.payloads = counters payloads r.nextState := by rw [after]; rfl
  have joins : Model.Joins image mid a mark R.rest.payloads N.rest.payloads R.queue R.busy
      ((before.localState mid).marked) j rows :=
    .of issued booked on mem live owner held start' event kind' stays order grows new counted echo brought children again
  have around : j.Around mid a mark R.queue ((before.localState mid).marked) R.busy rows before
      (before.localState mid).privateState r.nextState.privateState r := by
    refine ⟨?_, by rw [after]; rfl, sent⟩
    rw [here, decode_host (host_layout E.old)]
  have unissued := joins.unissued issued mem start'
  have moves := joins.moves issued booked on distinct canonical ids mem live owner around once start' stop starts home onward heads phases
  have keeps := joins.keeps around on distinct mem once (fun p mem => (unissued p mem).2) (booked.unused _ live) phases
    moves.travels
  -- A new packet is in no row, and a packet that changed is in no row.
  have nowhere : ∀ p ∈ j.fresh ++ j.later, ∀ (k : NodeKind) (i : Nat) (r : Row (Role Kept k)),
      ((hostStorage sentBits).rows x k)[i]? = some r → p ∉ r.wire := by
    intro p fresh k i r at'
    obtain ⟨m, declared, _, _, _, wires⟩ := filled.at_node owned read at'
    exact fun inside => (unissued p fresh).2.1 m declared ((wires p).mp inside)
  have tableAt : ∀ (k : NodeKind) (i : Nat) (r : Row (Role Kept k)),
      ((hostStorage sentBits).rows x k)[i]? = some r → ∀ p ∈ r.wire,
      (hostStorage sentBits).table y p = (hostStorage sentBits).table x p := by
    intro k i r at' p inside
    have old : p ∉ j.fresh ++ j.later := fun fresh => nowhere p fresh k i r at' inside
    obtain ⟨m, declared, _, _, _, wires⟩ := filled.at_node owned read at'
    exact (apart.moved p old).resolve_right fun gone => gone m declared ((wires p).mp inside)
  have wrote : Model.Wrote (hostStorage sentBits) x y mid N :=
    { own := E.own
      kinds := by
        intro k ne
        cases k with
        | host => exact absurd rfl ne
        | switch => exact E.switches
      others := fun k i r at' _ => .of (fun p inside => tableAt k i r at' p inside) fun p serves =>
        serving_stored (E.lengths p) (tableAt k i r at' p (List.mem_append_right _ serves)) }
  have busyN : N.busy = R.busy := by rw [E.same]; rfl
  have queueN : N.queue = j.queue := by rw [E.same]; rfl
  have marksR : ∀ p, p ∈ (before.localState mid).marked ↔
      (p ∈ R.queue ∧ ((hostStorage sentBits).table x p).any Resident.marked = true) ∨
      (p ∈ R.busy.toList ∧ R.sent = true) := by
    intro p; rw [here, decode_host (host_layout E.old)]; simp [and_comm]
  obtain ⟨waits, _, two⟩ := List.nodup_append.mp once
  have bits : ∀ p ∈ j.queue, ((hostStorage sentBits).table y p).any Resident.marked =
      j.bit a mark ((before.localState mid).marked) p := by
    intro p inside
    rw [Bool.eq_iff_iff, Join.bit_iff, marksR]
    rcases joins.mem.mp inside with waiting | own | fresh
    · have wired : p ∈ R.wire := List.mem_append_left _ waiting
      have old : p ∉ j.fresh ++ j.later := fun fresh => nowhere p fresh .host place R E.old wired
      rw [tableAt .host place R E.old p wired]
      constructor
      · exact fun bit => .inl (.inl ⟨waiting, bit⟩)
      · rintro ((⟨_, bit⟩ | ⟨serves, _⟩) | ⟨on', own | echoed⟩)
        · exact bit
        · exact absurd rfl (two p waiting p serves)
        · obtain ⟨_, rfl⟩ := Join.of_own own
          exact absurd (List.mem_append_left _ waiting) (joins.absent (.inr (.inl on')))
        · exact absurd (List.mem_append_left _ (echo p echoed).1) old
    · obtain ⟨on', rfl⟩ := Join.of_own own
      obtain ⟨⟨e, stored, _⟩, bit⟩ := arrives on'
      have gone := joins.absent (.inl on')
      have old : a.payload.val ∉ j.fresh ++ j.later := fun fresh =>
        (joins.unused _ fresh).2 (.inl on') rfl
      rw [E.bit old (by rw [stored]; simp), bit]
      constructor
      · exact fun is => .inr ⟨is, .inl own⟩
      · rintro ((⟨waiting, _⟩ | ⟨serves, _⟩) | ⟨is, _⟩)
        · exact absurd (List.mem_append_left _ waiting) gone
        · exact absurd (List.mem_append_right _ serves) gone
        · exact is
    · have inNew := List.mem_append_left j.later fresh
      have gone := (joins.unused p inNew).1
      rw [E.table inNew, Bool.and_eq_true, List.contains_iff_mem]
      constructor
      · exact fun is => .inr ⟨is.1, .inr is.2⟩
      · rintro ((⟨waiting, _⟩ | ⟨serves, _⟩) | ⟨is, own | echoed⟩)
        · exact absurd (List.mem_append_left _ waiting) gone
        · exact absurd (List.mem_append_right _ serves) gone
        · obtain ⟨on', rfl⟩ := Join.of_own own
          exact absurd rfl ((joins.unused _ inNew).2 (.inl on'))
        · exact ⟨is, echoed⟩
  have written : decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table y) N = r.nextState := by
    rw [after]
    have front : j.queue.filter (fun p => ((hostStorage sentBits).table y p).any Resident.marked) =
        j.queue.filter (j.bit a mark ((before.localState mid).marked)) :=
      List.filter_congr bits
    have back : (R.busy.toList.filter fun _ => R.sent) =
        R.busy.toList.filter ((before.localState mid).marked.contains) := by
      refine List.filter_congr fun p serves => ?_
      rw [Bool.eq_iff_iff, List.contains_iff_mem, marksR]
      constructor
      · exact fun bit => .inr ⟨serves, bit⟩
      · rintro (⟨waiting, _⟩ | ⟨_, bit⟩)
        · exact absurd rfl (two p waiting p serves)
        · exact bit
    have cursor : N.cursor = seq.val + sends := by rw [E.same]; rfl
    have departed : N.departed = R.departed := by rw [E.same]; rfl
    have bit : N.sent = R.sent := by rw [E.same]; rfl
    have served : R.busy.toList.map ((hostStorage sentBits).table y).serving =
        (before.localState mid).privateState.serving := by
      rw [here, decode_host (host_layout E.old)]
      exact List.map_congr_left fun p serves =>
        serving_stored (E.lengths p) (tableAt .host place R E.old p
          (List.mem_append_right _ (show p ∈ R.committed by rwa [R.committed_one (host_layout E.old)])))
    have left' : R.departed = (before.localState mid).privateState.departed := by rw [here]; rfl
    rw [decode_host (R := N) (by rw [E.same]; rfl)]
    simp only [hostAfter, queueN, busyN, departed, bit, front, back, Join.marks, served, left']
    have layout : (before.localState mid).privateState.layout = none := by rw [here]; exact host_layout E.old
    erw [layout]
  have real' : Real (hostStorage sentBits) y := by
    have countN : ∀ p, serving (hostStorage sentBits) y p = serving (hostStorage sentBits) x p := by
      intro p
      have count := host_serving E.old E.own E.switches p
      rw [busyN] at count
      exact Nat.add_right_cancel count
    refine ⟨E.whole.trans real.whole, E.single, E.store, ?_, ?_, ?_⟩
    · intro p e' stored
      rw [countN]
      by_cases fresh : p ∈ j.fresh ++ j.later
      · have none : serving (hostStorage sentBits) x p = 0 := by
          exact no_transmissions (nowhere p fresh)
        obtain ⟨e, now, _, _, idle⟩ := E.enter p fresh
        rw [stored] at now
        obtain rfl := Option.some.inj now
        rw [none, idle]
      · obtain ⟨e, was, _, _, same⟩ := E.kept p fresh e' stored
        rw [same]; exact real.counted p e was
    · intro p e' stored gone k r inside
      by_cases fresh : p ∈ j.fresh ++ j.later
      · obtain ⟨e, now, _, alive, _⟩ := E.enter p fresh
        rw [stored] at now
        obtain rfl := Option.some.inj now
        rw [alive] at gone; cases gone
      · have rowsX : ∀ r', r' ∈ (hostStorage sentBits).rows x k → p ∉ r'.queue := by
          intro r' old'
          rcases apart.ended p e' fresh stored gone with ⟨e, was, dead⟩ | ⟨_, off, _⟩
          · exact real.idle p e was dead k r' old'
          · obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp old'
            obtain ⟨m, declared, _, _, queues, _⟩ := filled.at_node owned read at'
            exact fun waiting => off m declared ((queues p).mp waiting)
        cases k with
        | switch => exact rowsX r (E.switches ▸ inside)
        | host =>
          rw [E.own] at inside
          rcases List.mem_or_eq_of_mem_set inside with old' | rfl
          · exact rowsX r old'
          · change p ∉ r.queue
            erw [queueN]
            rcases apart.ended p e' fresh stored gone with ⟨e, was, dead⟩ | ⟨off, _⟩
            · intro waiting
              rcases joins.mem.mp waiting with waited | own | new'
              · exact rowsX R (List.mem_of_getElem? E.old) waited
              · obtain ⟨on', rfl⟩ := Join.of_own own
                obtain ⟨⟨e2, now, alive⟩, _⟩ := arrives on'
                rw [stored] at now
                obtain rfl := Option.some.inj now
                rw [alive] at gone; cases gone
              · exact fresh (List.mem_append_left _ new')
            · exact off
    · intro p e' stored gone
      by_cases fresh : p ∈ j.fresh ++ j.later
      · obtain ⟨e, now, _, alive, _⟩ := E.enter p fresh
        rw [stored] at now
        obtain rfl := Option.some.inj now
        rw [alive] at gone; cases gone
      · rcases apart.ended p e' fresh stored gone with ⟨e, was, dead⟩ | ⟨_, _, stays⟩
        · obtain ⟨e2, was2, _, _, same⟩ := E.kept p fresh e' stored
          obtain rfl := Option.some.inj (was.symm.trans was2)
          rw [same]; exact real.leaves p e was dead
        · exact stays
  have low : (reads (H := Kept) SPRAY net fits payloads).counter (before.localState mid) = R.rest.payloads :=
    start'.symm
  have high : (reads (H := Kept) SPRAY net fits payloads).counter r.nextState = N.rest.payloads := stop.symm
  -- The packet of a timer stays as it is if it leaves, or if a timer carries it again.
  have unchanged : Books image (wire a mark) → j.stays = false → ∀ r ∈ rows, r.event.kind = .RemoteArrival ∨ Books image r.wire →
      r.event.payload.val = a.payload.val → content y a.payload.val = content x a.payload.val := by
    intro tick off r inside sends eq
    have old : a.payload.val ∉ j.fresh ++ j.later := fun fresh => (unissued _ fresh).1 (booked.issued _ live tick)
    have waits := booked.unused _ live tick
    rcases shows _ old with same | waiting | ⟨came, _⟩ | new' | ⟨on', _⟩
    · exact same
    · exact absurd (List.mem_append_left _ (by rw [here]; exact waiting)) (waits.1 _ mem)
    · exact absurd rfl (waits.2 _ live came)
    · exact absurd (booked.issued _ live tick) new'
    · rcases on' with on' | ⟨_, other⟩
      · rw [off] at on'; cases on'
      · exact absurd eq (other r inside sends)
  refine ⟨start' ▸ stop ▸ joins, wrote, written, real', keeps, moves, ?_, fun row there leaves => ?plain⟩
  case plain =>
    obtain ⟨u, now, bare⟩ := carried _ live leaves.books
    exact ⟨u, by rw [leaves.carries, unchanged leaves.books leaves.gone row there (.inl leaves.kind) leaves.carries]; exact now, bare.1⟩
  refine
    { grows := by rw [low, high]; exact grows
      kept := fun p t now => ?_
      still := still.set (bits := sentBits) E.net paths.toAddsPaths E.old E.own renewed grows flag form
        (switches_kept (bits := sentBits) (hosts := hosts sentBits) (.inl E.switches)) segments
      chosen := fun p w chose stored => ?_
      noted := fun p now => (noted p now).imp_right fun waits => .inl (by rw [after]; exact waits)
      spent := spent_kept paths.toAddsPaths still.choosing
      queued := fun p inside => ?_
      records := fun m declared p => (records m declared p).imp_right fun ⟨eq, how⟩ => .inl ⟨eq, ?_⟩
      content := fun p => ?_
      sends := fun c inside came => ?_
      carries := fun c inside books => ?_
      flies := fun c inside is => ?_
      resides := E.resides apart joins (by rw [here, decode_host (host_layout E.old)]; exact ⟨rfl, rfl⟩) (by rw [after]; exact ⟨rfl, rfl⟩) sent kind'
        (fun p waits => tableAt .host place R E.old p (List.mem_append_left _ waits))
        (fun on => (arrives on).1) (fun r there tick later => (laters r there tick later).1) now holds logs
      unchanged := fun p was here => ?_
      shortened := fun p now => .inl ?_
      portUse := nofun }
  · obtain ⟨e', stored, rfl⟩ := Option.map_eq_some_iff.mp now
    by_cases fresh : p ∈ j.fresh ++ j.later
    · obtain ⟨home, above, below⟩ := counted p fresh
      refine .inr ⟨home, ?_, ?_, by
        rw [Facts.intact fun cut => E.intact p fresh ⟨e', stored, cut⟩]; exact fit p fresh e' stored⟩
      · rw [low]; exact above
      · rw [high]; exact below
    · obtain ⟨e, was, alike, _⟩ := E.kept p fresh e' stored
      exact .inl (Option.map_eq_some_iff.mpr ⟨e, was, congrArg (Facts.original net) alike.facts.symm⟩)
  · obtain ⟨t, now⟩ := Option.ne_none_iff_exists'.mp stored
    obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp now
    by_cases fresh : p ∈ j.fresh ++ j.later
    · have gone := E.absent p fresh
      change chosenPath SPRAY x p = _ at chose
      simp [chosenPath, gone] at chose
    · obtain ⟨e, was, alike, _⟩ := E.kept p fresh e' now
      exact .inl (chosen_stays E.net still.choosing paths E.store was now alike chose)
  · rw [after] at inside
    rcases joins.mem.mp inside with waiting | new'
    · exact .inl (by rw [here]; exact waiting)
    · obtain ⟨⟨e, stored, goes⟩, chosen⟩ := queued p (List.mem_append.mpr new')
      refine .inr ⟨⟨(factsOf e.descriptor).original net, ?_, goes.original net⟩, chosen, .inl rfl⟩
      exact Option.map_eq_some_iff.mpr ⟨e, stored, rfl⟩
  · by_cases fresh : p ∈ j.fresh ++ j.later
    · exact .inr (.inr (.inr (.inl (unissued p fresh).1)))
    · rcases shows p fresh with same | waiting | came | new' | ⟨on', eq⟩
      · exact .inl same
      · exact .inr (.inl (by rw [here]; exact waiting))
      · exact .inr (.inr (.inl came))
      · exact .inr (.inr (.inr (.inl new')))
      · rcases on'.elim stays (.inr ·.1) with came | is
        · exact .inr (.inr (.inl ⟨.inr (by simp [wire, kind, came]), eq⟩))
        · exact .inr (.inr (.inr (.inr ⟨is, eq⟩)))
  · -- An arrival of the call brings a new packet, or the timer's packet. Neither has ended.
    rw [sent] at inside
    obtain ⟨row, there, rfl⟩ := List.mem_map.mp inside
    rcases children row there with ⟨_, _, k | ⟨k, _⟩ | k | ⟨_, later⟩⟩ | leaves
    · simp [Arrives, Recorded.wire, wire, kind, k] at came
    · simp [Arrives, Recorded.wire, wire, kind, k] at came
    · simp [Arrives, Recorded.wire, wire, kind, k] at came
    · obtain ⟨e, stored, _, alive, _⟩ := E.enter _ (List.mem_append_right j.fresh later)
      change content y row.event.payload.val ≠ none
      simp [content, stored, alive]
    · change content y row.event.payload.val ≠ none
      have tick : Books image (wire a mark) := leaves.books
      obtain ⟨u, now, _⟩ := carried _ live tick
      rw [leaves.carries, unchanged tick leaves.gone row there (.inl leaves.kind) leaves.carries]
      exact fun gone => Option.some_ne_none u (now.symm.trans gone)
  · -- A timer of the call carries a new packet, or the packet of the event once more.
    rw [sent] at inside
    obtain ⟨row, there, rfl⟩ := List.mem_map.mp inside
    have unmarked : row.event.kind = .PacingTimer → row.event.payload.val ∈ j.later →
        ∃ u, content y row.event.payload.val = some u ∧ ForLater u := by
      intro tick later
      obtain ⟨e, stored, bit, alive, _⟩ := E.enter _ (List.mem_append_right _ later)
      have silent : j.echo.contains row.event.payload.val = false := by
        rw [Bool.eq_false_iff]
        intro is
        exact (List.nodup_append.mp new).2.2 _ (echo _ (List.contains_iff_mem.mp is)).1 _ later rfl
      exact ⟨(e.sourceTime, e.descriptor), by simp [content, stored, alive], by simp only [bit, silent, Bool.and_false],
        (laters row there tick later).2 e stored⟩
    -- A new packet is not the one of the event.
    have away : ∀ p ∈ j.later, Books image (wire a mark) → p = a.payload.val → content x a.payload.val = content y p :=
      fun p later tick eq => absurd (eq ▸ booked.issued _ live tick) (unissued p (List.mem_append_right _ later)).1
    rcases children row there with ⟨_, _, k | ⟨k, how⟩ | k | ⟨k, _⟩⟩ | leaves
    · have := books.1; simp [Recorded.wire, wire, kind, k] at this
    · rcases (how.resolve_left fun token => not_deferred token books.2).2 with later | ⟨off, tick, eq⟩
      · obtain ⟨u, now, bare⟩ := unmarked k later
        exact ⟨u, now, bare, fun tick eq => (away _ later tick eq).trans now⟩
      · change ∃ u, content y row.event.payload.val = some u ∧ _
        obtain ⟨u, before', bare⟩ := carried _ live tick
        rw [eq]
        exact ⟨u, (unchanged tick off row there (.inr books) eq).trans before', bare, fun _ _ => before'⟩
    · have := books.1; simp [Recorded.wire, wire, kind, k] at this
    · have := books.1; simp [Recorded.wire, wire, kind, k] at this
    · have := books.1; simp [Recorded.wire, wire, kind, leaves.kind] at this
  · -- Only a stage message leaves over a link, and it does not take the service lane.
    rw [sent] at inside
    obtain ⟨row, there, rfl⟩ := List.mem_map.mp inside
    have is : kind row.event.kind = .remoteArrival := is
    rcases children row there with ⟨_, _, k | ⟨k, _⟩ | k | ⟨k, _⟩⟩ | leaves
    · rw [k] at is; cases is
    · rw [k] at is; cases is
    · rw [k] at is; cases is
    · rw [k] at is; cases is
    · refine .inl (.inr ?_)
      change (image.packetIdentity row.event.payload.val).kind.deliveryLane ≠ _
      rw [leaves.carries, leaves.notice]; simp [PacketKind.deliveryLane]
  · obtain ⟨t, now⟩ := Option.ne_none_iff_exists'.mp here
    obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp now
    exact (E.header_kept (by rw [now]; simp)).mpr was
  · have at' := now
    obtain ⟨e', stored, _⟩ := at'
    exact (E.header_kept (by rw [stored]; simp)).mp now
  · refine how.imp_left fun inside => ?_
    rw [after]; exact inside

/-- The keys of a batch come from its LP, from the first free sequence number on, and
    after the parent. -/
theorem keyed {a : Raw} : ∀ (rows : List Recorded) (start : Nat), Keys a start rows → ∀ row ∈ rows,
    row.event.key.origin_node.val = a.target.val ∧ start ≤ row.event.key.origin_seq.val ∧
      key a.key < key row.event.key
  | [], _, _, _, mem => by cases mem
  | r :: rs, start, keys, row, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨keys.1.1, keys.1.2.1.ge, keys.1.2.2.2⟩
    · obtain ⟨node, low, less⟩ := keyed rs _ keys.2 row mem
      exact ⟨node, by omega, less⟩

/-- The records of packets that a host injects, in the model. -/
theorem notes_sourced {classify : Trace.Classify} : ∀ ds : List RustTime.image.PacketDescriptor,
    Ledger.notes classify (ds.map .sourced) =
      { summary := injected (ds.map (Trace.descriptor classify)), packets := ds.map (Trace.descriptor classify) }
  | [] => rfl
  | d :: ds => by
    have := notes_sourced (classify := classify) ds
    unfold Ledger.notes at this ⊢
    rw [List.map_cons, List.foldr_cons, this]; rfl

/-- **The descriptors that a call records are those of the model.** `ds` are the packets that join, the run fixed
    their identities, and each has the CE bit that the model gives it. -/
theorem joined_same {image : SimulationImage (family (Role Kept))} {identity : Nat → Option SwitchArm.Facts}
    (listed : Listed image identity) {j : Join} {a : Raw} {mark : Bool} {marks : List Nat} {ds : List RustTime.image.PacketDescriptor}
    (ids : ds.map (·.id.val) = j.own a ++ j.fresh)
    (each : ∀ d ∈ ds, identity d.id.val = some (factsOf d) ∧ d.ecn_marked = j.bit a mark marks d.id.val) :
    ds.map (Trace.descriptor kindOf) = j.sourced image a mark marks := by
  unfold Join.sourced
  rw [← ids, List.map_map]
  refine List.map_congr_left fun d inside => ?_
  obtain ⟨known, bit⟩ := each d inside
  simp only [Function.comp, recordOf, ← bit, listed.packet known, Trace.descriptor, PacketIdentity.toDescriptor, factsOf]

/-- **The descriptors that the call records are those of the model.** `ds` are the packets that
    join, and the run fixed their identities. An event without a CE bit gives none to them. -/
theorem sourced_same {image : SimulationImage (family (Role Kept))} {identity : Nat → Option SwitchArm.Facts}
    (listed : Listed image identity) {j : Join} {a : Raw} {marks : List Nat} {ds : List RustTime.image.PacketDescriptor}
    (ids : ds.map (·.id.val) = j.own a ++ j.fresh)
    (each : ∀ d ∈ ds, identity d.id.val = some (factsOf d) ∧ d.ecn_marked = false ∧ d.id.val ∉ marks) :
    ds.map (Trace.descriptor kindOf) = j.sourced image a false marks := by
  refine joined_same listed ids fun d inside => ?_
  obtain ⟨known, plain, away⟩ := each d inside
  exact ⟨known, by simp [Join.bit, away, plain]⟩

/-- The wakes of the plan are due at once, and so are those among the records. -/
theorem wakes_now {a : Raw} {seq : Nat} {rows : List Recorded} {ops : List scalar.ChildEmission}
    (wires : rows.map Recorded.wire = emits a seq ops) (now : ∀ o ∈ ops, o.kind = .TxReady → o.time_ns = a.key.time_ns) :
    ∀ r ∈ rows, r.event.kind = .TxReady → r.event.key.time_ns = a.key.time_ns := by
  intro row inside is
  have there : row.wire ∈ emits a seq ops := wires ▸ List.mem_map_of_mem inside
  obtain ⟨i, _, eq⟩ := List.mem_mapIdx.mp there
  have time := congrArg (fun e : DaysExecutor.Event => e.key.timeNs) eq
  have same := congrArg (fun e : DaysExecutor.Event => e.kind) eq
  change _ = row.event.key.time_ns.val at time
  change kind _ = kind row.event.kind at same
  rw [is] at same
  refine (UScalar.eq_of_val_eq (time.symm.trans (congrArg (·.val) (now _ (List.getElem_mem _) ?_))))
  generalize (ops[i]).kind = k at same
  cases k <;> first | rfl | cases same

/-- If no row is a wake, no operation is one. -/
theorem wakeless {a : Raw} {seq : Nat} {rows : List Recorded} {ops : List scalar.ChildEmission}
    (wires : rows.map Recorded.wire = emits a seq ops) (none' : ∀ r ∈ rows, r.event.kind ≠ .TxReady) :
    ∀ o ∈ ops, o.kind ≠ .TxReady := by
  intro o inside is
  obtain ⟨i, fits, rfl⟩ := List.mem_iff_getElem.mp inside
  have there : _ ∈ emits a seq ops := List.mem_mapIdx.mpr ⟨i, fits, rfl⟩
  rw [← wires] at there
  obtain ⟨row, mem, eq⟩ := List.mem_map.mp there
  have same := congrArg (fun e : DaysExecutor.Event => e.kind) eq
  change kind row.event.kind = kind (ops[i]).kind at same
  rw [is] at same
  refine absurd ?_ (none' row mem)
  generalize row.event.kind = k at same
  cases k <;> first | rfl | cases same

/-- A plan without a wake, if no record is one. -/
theorem no_wakes {a : Raw} {seq : Nat} {rows : List Recorded} {ops : List scalar.ChildEmission}
    (wires : rows.map Recorded.wire = emits a seq ops) (none' : ∀ r ∈ rows, r.event.kind ≠ .TxReady) {now : U64} :
    ∀ o ∈ ops, o.kind = .TxReady → o.time_ns = now := fun o inside is => absurd is (wakeless wires none' o inside)

/-- The packets that the wakes of the plan name are those that the records name. -/
theorem wakes_name {a : Raw} {seq : Nat} {rows : List Recorded} {ops : List scalar.ChildEmission} {named : Nat → Prop}
    (wires : rows.map Recorded.wire = emits a seq ops) (names : ∀ o ∈ ops, o.kind = .TxReady → named o.payload.val) :
    ∀ r ∈ rows, r.event.kind = .TxReady → named r.event.payload.val := by
  intro row inside is
  have there : row.wire ∈ emits a seq ops := wires ▸ List.mem_map_of_mem inside
  obtain ⟨i, fits, eq⟩ := List.mem_mapIdx.mp there
  have which := congrArg (fun e : DaysExecutor.Event => e.payload) eq
  have same := congrArg (fun e : DaysExecutor.Event => e.kind) eq
  change _ = row.event.payload.val at which
  change kind _ = kind row.event.kind at same
  rw [is] at same
  exact which ▸ names _ (List.getElem_mem fits) (kind_injective same)

/-- **What the run knows of the cuts at a call of the host `n`**, on the shipped state. `InRun.cuts` supplies it. -/
abbrev Uncut (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) (course : Course)
    (source : Nat → Option CutSource) (x y : Rust) (before : MachineState (family (Role Kept))) (n : NodeDescriptor)
    (marks : Mark) (a : Raw) (children : Children) : Prop :=
  CutCall image course source before n (project marks a) (children.val.map (project marks)) (IsHeader x) (IsHeader y)
    fun p => (packets x p).map (fun e => (factsOf e.descriptor).original net) ≠ none ∨
      ¬Below image (counters payloads) before p

/-- **The new packets come before their cut**, and so do the packets that the events of the call name. -/
theorem Seats.order {a : Raw} {marks : Mark} {course : Course} {source : Nat → Option CutSource} {children : Children}
    {rows : List Recorded} {net : RustTime.image.SimulationImage} {from' to' : Nat} {bits : List Nat} {start : Nat}
    (E : Seats sentBits x y place R N j echoes seq sends)
    (call : Uncut image net course source x y before ⟨id, .host, place⟩ marks a children)
    (ids : UniqueNodeIds image) (mem : (⟨id, .host, place⟩ : NodeDescriptor) ∈ image.nodes)
    (owner : id = a.target.val) (on : OnCourse image course before) (issued : Issued image (counters payloads) before)
    (here : (before.localState ⟨id, .host, place⟩).serviceQueue = R.queue)
    (joins : Model.Joins image ⟨id, .host, place⟩ a (marks a) from' to' R.queue R.busy bits j rows)
    (unissued : ∀ p ∈ j.fresh ++ j.later, ¬Below image (counters payloads) before p)
    (carried : ∀ b ∈ before.pending, Books image b → ∃ u, content x b.payload = some u ∧ ForLater u)
    (arrives : j.stays = true → packets y a.payload.val ≠ none)
    (grown : children.val = rows.map Recorded.event) (marked : ∀ row ∈ rows, marks row.event = row.marked)
    (keys : Keys a start rows)
    (names : ∀ row ∈ rows, row.event.kind = .TxReady →
      row.event.payload.val ∈ j.queue ∨ (image.packetIdentity row.event.payload.val).kind ≠ .data) :
    JoinOrder image ⟨id, .host, place⟩ a (marks a) j rows := by
  have sent : children.val.map (project marks) = rows.map Recorded.wire := by
    rw [grown, List.map_map]
    exact List.map_congr_left fun row inside => by simp only [Function.comp, project, marked row inside]; rfl
  unfold Uncut at call
  rw [sent] at call
  refine .of_call call ids mem rfl on issued (here ▸ joins) (fun p plain cut => ?_)
    (fun p new => ⟨fun ⟨_, was, _⟩ => ?_, unissued p new, .inr (unissued p new)⟩) (fun how => .inl fun gone => ?_)
    (fun row inside => (keyed rows start keys row inside).1.trans owner.symm) names
  · have at' := cut
    obtain ⟨e, stored, _⟩ := at'
    exact plain ((E.header_kept (by rw [stored]; simp)).mp cut)
  · rw [E.absent p new] at was; cases was
  · rw [Option.map_eq_none_iff] at gone
    rcases how with stays | books
    · obtain ⟨e', now⟩ := Option.ne_none_iff_exists'.mp (arrives stays)
      have old : a.payload.val ∉ j.fresh ++ j.later := fun new => (joins.unused _ new).2 (.inl stays) rfl
      obtain ⟨e, was, _⟩ := E.kept _ old e' now
      rw [gone] at was; cases was
    · obtain ⟨u, now, _⟩ := carried _ call.pending books
      change content x a.payload.val = some u at now
      simp [content, gone] at now

/-- **The packets on the wire stay as they were sent.** -/
theorem Seats.copied {e : DaysExecutor.Event} {n : NodeDescriptor} {r : TransitionResult (family (Role Kept)) n.kind}
    (E : Seats sentBits x y place R N j echoes seq sends)
    (copies : SavedCopies image x before) (canonical : CanonicalPending before.pending) (live : e ∈ before.pending)
    (idle : e.kind ≠ .txComplete) (late : ∀ c ∈ r.children, e.key.timeNs ≤ c.key.timeNs)
    (quiet : ∀ c ∈ r.children, c.kind ≠ .txComplete)
    (free : ∀ p ∈ j.fresh ++ j.later, ∀ b ∈ before.pending, b.kind = .txComplete → b.payload ≠ p) :
    SavedCopies image y (materializeScalarResult image n e r before) := by
  refine copies.kept canonical live idle late quiet E.lengths fun p e now => ?_
  by_cases new : p ∈ j.fresh ++ j.later
  · exact .inr ⟨E.absent p new, fun cut => E.intact p new ⟨e, now, cut⟩, free p new⟩
  · obtain ⟨v, was, alike, _, count⟩ := E.kept p new e now
    exact .inl ⟨v, was, alike, count⟩

/-- **From `Seats` to D1g's interface**, for a body that queues packets, and that can withdraw a timer. `into` makes the body of the arm
    from the body `Queues`. A protocol adds its own
    step `does`, what its packets are, and what it adds to the run's record. `books` says that
    the call records the packets that join, with their CE bits. -/
theorem Seats.placed {A Y : Type} {d : Driver A Rust Y} {plans : Plans (Role Kept)}
    {good : SwitchArm.Kept → Prop} {marks : Mark} {course : Course} {reached : Reached Kept}
    {h : model.TransitionHandler} {a : Raw} {children blank : Children} {last : U64} {rows : List Recorded}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {plan : Plan Kept}
    {body : Body (family (Role Kept))} {req : Option scalar.SupersededTimer} {timer : Option ArmedTimer}
    (E : Seats sentBits x y place R N plan.join (marks a) seq plan.ops.length)
    (apart : Apart sentBits image x y before plan.join) (filled : Filled sentBits image x)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (quiet : ∀ e : Raw, e.kind ≠ .TxComplete → e.kind ≠ .RemoteArrival → e.kind ≠ .PacketArrival → marks e = false)
    (told : (∀ e ∈ children.val, e.key.origin_node.val = id ∧ before.nextOriginSeq id ≤ e.key.origin_seq.val) →
      ∀ e ∈ children.val, marks e = (reads (H := Kept) SPRAY net fits payloads).bit y e)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before)
    (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending)
    (mem : (⟨id, .host, place⟩ : NodeDescriptor) ∈ image.nodes) (owner : id = a.target.val)
    (role : handler h = (.host, kind a.kind)) (event : EventMarkValid image (wire a (marks a)))
    (ready : a.kind ≠ .TxReady) (completes : a.kind ≠ .TxComplete) (remote : a.kind ≠ .RemoteArrival)
    (stays : plan.join.stays = true → a.kind = .PacketArrival ∨ Books image (wire a false))
    (arrives : plan.join.stays = true → (∃ e, packets y a.payload.val = some e ∧ e.resident.terminal = false) ∧
      ((hostStorage sentBits).table x a.payload.val).any Resident.marked = marks a)
    (order : plan.join.queue.Perm (R.queue ++ plan.join.own a ++ plan.join.fresh))
    (grows : R.rest.payloads ≤ N.rest.payloads) (new : (plan.join.fresh ++ plan.join.later).Nodup)
    (counted : ∀ p ∈ plan.join.fresh ++ plan.join.later, p % image.nodes.length = id ∧
      R.rest.payloads ≤ p / image.nodes.length ∧ p / image.nodes.length < N.rest.payloads)
    (echo : plan.join.echo = [])
    (brought : rows.filterMap plan.join.brings = plan.join.later)
    (own : ∀ r ∈ rows, plan.join.Own image a r)
    (again : ∀ r ∈ rows, ∀ r' ∈ rows, Books image r.wire → Books image r'.wire →
      r.event.payload.val = a.payload.val → r'.event.payload.val = a.payload.val → r = r')
    (starts : ∀ p ∈ plan.join.fresh ++ plan.join.later, id ∈ course p)
    (heads : ∀ row ∈ rows, row.event.kind = .PacketArrival →
      (image.packetIdentity row.event.payload.val).kind = .data ∧ (course row.event.payload.val).head? = some id)
    (home : plan.join.stays = true → Books image (wire a (marks a)) → id ∈ course a.payload.val)
    (onward : Onward image course a rows)
    (booked : Booked image (counters payloads) before)
    (carried : ∀ b ∈ before.pending, Books image b → ∃ u, content x b.payload = some u ∧ ForLater u)
    (empty : blank.val = []) (batch : Batch a seq blank rows last children)
    (wires : rows.map Recorded.wire = emits a seq.val plan.ops)
    (does : plans .host (before.localState ⟨id, .host, place⟩) a plan)
    (wake : N.wake = plan.wake) (rest : N.rest = plan.rest)
    (waiting : plan.waiting = plan.join.queue.map fun p => ((hostStorage sentBits).table y p).map Resident.seen)
    (timers : y.superseded_timers.val = x.superseded_timers.val ++ req.toList)
    (into : ∀ {seq rows r}, Queues image plans h ⟨id, .host, place⟩ a (marks a) (before.localState ⟨id, .host, place⟩) seq rows none r →
      body h ⟨id, .host, place⟩ a (marks a) (before.localState ⟨id, .host, place⟩) seq rows req { r with supersededTimer := timer })
    (still : (reads (H := Kept) SPRAY net fits payloads).still x) (paths : PreservesPaths x y)
    (noted : ∀ p, Noted y p → Noted x p ∨ p ∈ plan.join.queue)
    (renewed : Renewed R.rest N.rest) (flag : y.has_selective_roce = x.has_selective_roce)
    (form : tabled y.hosts = tabled x.hosts)
    (segments : Segments net y.tcp_sent_segments)
    (shows : ∀ p, p ∉ plan.join.fresh ++ plan.join.later → content y p = content x p ∨ p ∈ R.queue ∨
      Arrives (wire a (marks a)) ∧ a.payload.val = p ∨ ¬Below image (counters payloads) before p ∨
      (plan.join.stays = true ∨ Books image (wire a false) ∧
        ∀ r ∈ rows, r.event.kind = .RemoteArrival ∨ Books image r.wire → r.event.payload.val ≠ p) ∧ a.payload.val = p)
    (fit : ∀ p ∈ plan.join.fresh ++ plan.join.later, ∀ e, packets y p = some e → fits (factsOf e.descriptor))
    (laters : ∀ r ∈ rows, r.event.kind = .PacingTimer → r.event.payload.val ∈ plan.join.later →
      Deferred (image.packetIdentity r.event.payload.val).kind ∧
        ∀ e, packets y r.event.payload.val = some e → e.descriptor.kind = .Data ∨ e.descriptor.kind = .StageNotify)
    (queued' : ∀ p ∈ plan.join.own a ++ plan.join.fresh,
      (∃ e, packets y p = some e ∧ (factsOf e.descriptor).travels) ∧ chosenPath SPRAY y p ≠ none)
    (records : ∀ m ∈ image.nodes, ∀ p, HostArm.held y m p = HostArm.held x m p ∨
      m = ⟨id, .host, place⟩ ∧
        (p ∈ plan.join.queue ++ R.busy.toList ∨ Arrives (wire a (marks a)) ∧ a.payload.val = p))
    (now : ∀ o ∈ plan.ops, o.kind = .TxReady → o.time_ns = a.key.time_ns)
    (holds : plan.join.stays = false → Arrives (wire a (marks a)) ∨ Books image (wire a (marks a)) → content y a.payload.val ≠ none →
      ∃ r ∈ rows, (r.event.kind = .RemoteArrival ∨ Books image r.wire) ∧ r.event.payload.val = a.payload.val)
    (logs : HostArm.SentOnce x → (∀ p, HostArm.SentHas x p → Below image (counters payloads) before p) →
      HostArm.SentOnce y ∧ ∀ p, HostArm.SentHas y p → HostArm.SentHas x p ∨ p ∈ plan.join.queue)
    (stays' : ∀ {seq rows req r}, body h ⟨id, .host, place⟩ a (marks a)
      (before.localState ⟨id, .host, place⟩) seq rows req r →
      seq.val = before.nextOriginSeq id → children.val = rows.map Recorded.event →
      (∀ row ∈ rows, marks row.event = row.marked) → (hostStorage sentBits).timers y = req.toList →
      Stores image course (reads SPRAY net fits payloads) x y before ⟨id, .host, place⟩ (project marks a) r →
      Moves image (counters payloads) course before ⟨id, .host, place⟩ (project marks a) r →
      reached y (materializeScalarResult image ⟨id, .host, place⟩ (project marks a) r before))
    {source : Nat → Option CutSource}
    (call : Uncut image net course source x y before ⟨id, .host, place⟩ marks a children)
    (names : ∀ o ∈ plan.ops, o.kind = .TxReady →
      o.payload.val ∈ plan.join.queue ∨ (image.packetIdentity o.payload.val).kind ≠ .data)
    (mode : (reads (H := Kept) SPRAY net fits payloads).mode)
    (books : ∃ ds : List RustTime.image.PacketDescriptor, Completion.Wrote (ds.map .sourced) x y ∧
      ds.map (Trace.descriptor kindOf) = plan.join.sourced image a (marks a) ((before.localState ⟨id, .host, place⟩).marked) ∧
      SwitchArm.Drives SPRAY x y a.payload ds) :
    ∃ seq rows req r, Shown buf image body marks before x y ⟨id, .host, place⟩ h a children
      seq rows req r := by
  obtain ⟨_, range, real, fine, sound, on, ticking, issued, ⟨lining, copies⟩, _⟩ := sync.valid
  let mid : NodeDescriptor := ⟨id, .host, place⟩
  obtain rfl : blank = noChildren := alloc.vec.Vec.ext _ _ empty
  have count : rows.length = plan.ops.length := by
    have := congrArg List.length wires
    simpa [emits] using this
  have grown : children.val = rows.map Recorded.event := by
    rw [(batch_result batch).2.2]; rfl
  have read : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m) := by
    intro m declared
    have := sync.arena m declared
    change (((hostStorage sentBits).rows x m.kind).map _)[m.stateSlot]? = _ at this
    rwa [List.getElem?_map] at this
  have here : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := by
    have := read mid mem
    change ((hostStorage sentBits).rows x .host)[place]?.map _ = _ at this
    rw [E.old] at this
    exact (Option.some.inj this).symm
  let result := { queued image (n := mid) a (marks a) seq.val (before.localState mid).privateState R.busy
    ((before.localState mid).marked) plan with supersededTimer := timer }
  have after : result.nextState =
      hostAfter (before.localState mid) ((hostStorage sentBits).table y) a (marks a) R N plan.join := by
    have cursor : N.cursor = seq.val + plan.ops.length := by rw [E.same]; rfl
    simp only [result, queued, hostAfter, waiting, wake, rest, cursor]
  have phases : ∀ row ∈ rows, row.event.key.phase.val = eventPhase (kind row.event.kind) := by
    intro row inside
    have there : row.wire ∈ emits a seq.val plan.ops := wires ▸ List.mem_map_of_mem inside
    obtain ⟨i, fits', eq⟩ := List.mem_mapIdx.mp there
    have one := congrArg (fun e : DaysExecutor.Event => e.key.phase) eq
    have two := congrArg (fun e : DaysExecutor.Event => e.kind) eq
    change eventPhase _ = row.event.key.phase.val at one
    change kind _ = kind row.event.kind at two
    rw [← one, two]
  have settled := E.settles (SPRAY := SPRAY) (net := net) (fits := fits) (r := result) (course := course)
    (rows := rows) (image := image) apart real filled owned ids distinct wf.1 read sound on issued booked carried mem owner
    live.1 event completes stays arrives order grows new counted (by simp [echo]) brought own again phases heads starts home onward after
    wires.symm still paths noted renewed flag form segments shows fit laters queued' records (wakes_now wires now) holds logs
  have start : seq.val = cursorAt (hostStorage sentBits) image x id := by
    refine Eq.trans ?_ (cursorAt_declared (S := hostStorage sentBits) ids range mem).symm
    have at3 := E.old
    rw [List.getElem?_eq_getElem (range _ mem)] at at3
    rw [Option.some.inj at3, E.start]
  have first : seq.val = before.nextOriginSeq id := start.trans (congrFun sync.cursor id)
  have later : ∀ row ∈ rows, a.key.time_ns.val ≤ row.event.key.time_ns.val ∧
      row.event.key.origin_node.val = id ∧ seq.val ≤ row.event.key.origin_seq.val := by
    intro row inside
    obtain ⟨node, low, less⟩ := keyed rows seq.val (batch_result batch).1 row inside
    refine ⟨?_, node.trans owner.symm, low⟩
    rcases less with less | ⟨same, _⟩
    · exact Nat.le_of_lt less
    · exact Nat.le_of_eq same
  have marked' : ∀ row ∈ rows, marks row.event = row.marked := by
    intro row inside
    have bit (row : Recorded) (inside : row ∈ rows) := told (fun e there => by
        rw [grown] at there
        obtain ⟨row', inside', rfl⟩ := List.mem_map.mp there
        exact ⟨(later row' inside').2.1, first ▸ (later row' inside').2.2⟩) row.event
        (grown ▸ List.mem_map_of_mem inside)
    rcases own row inside with ⟨_, unmarked, how⟩ | leaves
    case inr =>
      rw [leaves.plain, bit row inside]
      obtain ⟨u, now, plain⟩ := settled.plain row inside leaves
      obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
      split at is <;> cases is
      simp only [Reads.bit, leaves.kind]
      change (packets y row.event.payload.val).any _ = false
      rw [stored]; exact plain
    rw [unmarked]
    rcases how with k | ⟨k, _⟩ | k | ⟨k, brings⟩
    · exact quiet _ (by simp [k]) (by simp [k]) (by simp [k])
    · exact quiet _ (by simp [k]) (by simp [k]) (by simp [k])
    · exact quiet _ (by simp [k]) (by simp [k]) (by simp [k])
    · rw [bit row inside]
      obtain ⟨e, stored, bit, _⟩ := E.enter _ (List.mem_append_right _ brings)
      simp only [Reads.bit, k]
      change (packets y row.event.payload.val).any _ = false
      rw [stored, Option.any_some, bit, echo]; simp
  have unissued : ∀ p ∈ plan.join.fresh ++ plan.join.later, ¬Below image (counters payloads) before p := by
    refine fun p new below => ?_
    have := below mid mem (counted p new).1.symm
    rw [here] at this
    exact absurd this (Nat.not_lt.mpr (counted p new).2.1)
  have order' := E.order call ids mem owner on issued (by rw [here]; rfl) settled.joins unissued carried
    (fun on => by obtain ⟨e, now, _⟩ := (arrives on).1; rw [now]; simp) grown marked' (batch_result batch).1
    (wakes_name (named := fun p => p ∈ plan.join.queue ∨ (image.packetIdentity p).kind ≠ .data) wires names)
  have call : Queues image plans h mid a (marks a) (before.localState mid) seq rows none (queued image (n := mid) a (marks a) seq.val
      (before.localState mid).privateState R.busy ((before.localState mid).marked) plan) :=
    ⟨(before.localState mid).privateState, R.queue, R.busy, (before.localState mid).marked, _, _, plan,
      { member := mem, owner := owner, host := rfl, branch := role, ready := ready, completes := completes, remote := remote
        timer := rfl, event := event, read := by rw [here, decode_host (host_layout E.old)]
        once := by
          have := sound.copies mid mem
          rw [here, decode_host (host_layout E.old)] at this; exact this
        valid := sound.marks mid mem, does := does, joins := settled.joins, copies := order'
        sent := ⟨last, children, batch⟩, wires := wires, result := rfl }⟩
  refine ⟨seq, rows, req, result, ⟨into call, start, grown, marked', ?_, ?_, ?_, ?_, fun sees => ?_, ?_⟩⟩
  rotate_right
  · obtain ⟨ds, wrote, same, drives⟩ := books
    change SwitchArm.Drew x y _ (plan.join.sourced image a (marks a) _)
    rw [← same]
    refine drives.drew (front := []) rfl (fun live => mode (still.sprays ▸ live)) nofun (fun kind => ?_)
      fun k => absurd (kind_injective (show kind a.kind = kind .TxReady from k)) ready
    rcases kind with k | k
    · have k : kind a.kind = kind .RemoteArrival := k
      exact absurd (kind_injective k) remote
    · have k : kind a.kind = kind .TxComplete := k
      exact absurd (kind_injective k) completes
  rotate_right
  · obtain ⟨ds, wrote, same, _⟩ := books
    refine E.reports (e := project marks a) sees wf (.of ?_) wrote (fun p inside => ?_) (fun c inside is => ?_) (by simp [echo])
      fun q inside old e' now on => ?_
    · rw [notes_sourced, same]; rfl
    · exact unissued_free wf sound issued (unissued p inside)
    · rw [show result.children = rows.map Recorded.wire from wires.symm] at inside
      obtain ⟨row, there, rfl⟩ := List.mem_map.mp inside
      exact own_calm (own row there) is
    · obtain ⟨p, which, rfl⟩ := List.mem_map.mp inside
      have mine : p ∈ plan.join.own a := (List.mem_append.mp which).resolve_right fun new => old (List.mem_append_left _ new)
      obtain ⟨stays', rfl⟩ : plan.join.stays = true ∧ p = a.payload.val := by
        unfold Join.own at mine; split at mine <;> simp_all
      have bit := (arrives stays').2
      obtain ⟨e0, was, _, stays'', _⟩ := E.kept _ old e' now
      change ((packets x a.payload.val).map resident).any Resident.marked = marks a at bit
      rw [show packets x a.payload.val = some e0 from was] at bit
      have bit : marks a = true := bit.symm.trans (stays''.symm.trans on)
      exact ⟨_, inside, rfl, by simp [recordOf, PacketIdentity.toDescriptor, Join.bit, bit, mine]⟩
  · rw [held]
    exact timers
  · change Model.arena (hostStorage sentBits) y = _
    rw [settled.wrote.arena, settled.written]; rfl
  · refine settled.wrote.cursor owned ids range mem ?_
    rw [E.same, count]; rfl
  · rw [rest']
    have late : ∀ c ∈ result.children, a.key.time_ns.val ≤ c.key.timeNs := fun c inside => by
      rw [show result.children = rows.map Recorded.wire from wires.symm] at inside
      obtain ⟨row, there, rfl⟩ := List.mem_map.mp inside
      exact (later row there).1
    have quiet' : ∀ c ∈ result.children, c.kind ≠ .txComplete := fun c inside => by
      rw [show result.children = rows.map Recorded.wire from wires.symm] at inside
      obtain ⟨row, there, rfl⟩ := List.mem_map.mp inside
      exact own_calm (own row there)
    refine ⟨settled.wrote.range range, settled.real, ?_, ?_, settled.moves.course, ?_, settled.moves.issued,
      ⟨lining.step trivial, E.copied copies wf.1 live.1 (fun is => completes (kind_injective is)) late quiet'
        fun p new => unissued_free wf sound issued (unissued p new)⟩, stays' (into call) first grown marked'
        (timers.trans (by
          have idle : x.superseded_timers.val = [] := sync.valid.1
          rw [idle, List.nil_append])) settled.stores settled.moves⟩
    · intro r inside; exact fine r (E.switches ▸ inside)
    · exact sound.step wf.1 ids mem live.1 owner (call.effects before).wire settled.keeps
    · refine ticking.step wf.1 mem live.1 (least_first live) ⟨trivial, trivial, late⟩

/-- **From `Seats` to D1g's interface**, for the body `Queues`. A protocol adds its own
    step `does`, what its packets are, and what it adds to the run's record. `books` says that
    the call records the packets that join, with their CE bits. -/
theorem Seats.shown {A Y : Type} {d : Driver A Rust Y} {plans : Plans (Role Kept)}
    {good : SwitchArm.Kept → Prop} {marks : Mark} {course : Course} {reached : Reached Kept}
    {h : model.TransitionHandler} {a : Raw} {children blank : Children} {last : U64} {rows : List Recorded}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop} {plan : Plan Kept}
    (E : Seats sentBits x y place R N plan.join (marks a) seq plan.ops.length)
    (apart : Apart sentBits image x y before plan.join) (filled : Filled sentBits image x)
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (quiet : ∀ e : Raw, e.kind ≠ .TxComplete → e.kind ≠ .RemoteArrival → e.kind ≠ .PacketArrival → marks e = false)
    (told : (∀ e ∈ children.val, e.key.origin_node.val = id ∧ before.nextOriginSeq id ≤ e.key.origin_seq.val) →
      ∀ e ∈ children.val, marks e = (reads (H := Kept) SPRAY net fits payloads).bit y e)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before)
    (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending)
    (mem : (⟨id, .host, place⟩ : NodeDescriptor) ∈ image.nodes) (owner : id = a.target.val)
    (role : handler h = (.host, kind a.kind)) (event : EventMarkValid image (wire a (marks a)))
    (ready : a.kind ≠ .TxReady) (completes : a.kind ≠ .TxComplete) (remote : a.kind ≠ .RemoteArrival)
    (stays : plan.join.stays = true → a.kind = .PacketArrival ∨ Books image (wire a false))
    (arrives : plan.join.stays = true → (∃ e, packets y a.payload.val = some e ∧ e.resident.terminal = false) ∧
      ((hostStorage sentBits).table x a.payload.val).any Resident.marked = marks a)
    (order : plan.join.queue.Perm (R.queue ++ plan.join.own a ++ plan.join.fresh))
    (grows : R.rest.payloads ≤ N.rest.payloads) (new : (plan.join.fresh ++ plan.join.later).Nodup)
    (counted : ∀ p ∈ plan.join.fresh ++ plan.join.later, p % image.nodes.length = id ∧
      R.rest.payloads ≤ p / image.nodes.length ∧ p / image.nodes.length < N.rest.payloads)
    (echo : plan.join.echo = [])
    (brought : rows.filterMap plan.join.brings = plan.join.later)
    (own : ∀ r ∈ rows, plan.join.Own image a r)
    (again : ∀ r ∈ rows, ∀ r' ∈ rows, Books image r.wire → Books image r'.wire →
      r.event.payload.val = a.payload.val → r'.event.payload.val = a.payload.val → r = r')
    (starts : ∀ p ∈ plan.join.fresh ++ plan.join.later, id ∈ course p)
    (heads : ∀ row ∈ rows, row.event.kind = .PacketArrival →
      (image.packetIdentity row.event.payload.val).kind = .data ∧ (course row.event.payload.val).head? = some id)
    (home : plan.join.stays = true → Books image (wire a (marks a)) → id ∈ course a.payload.val)
    (onward : Onward image course a rows)
    (booked : Booked image (counters payloads) before)
    (carried : ∀ b ∈ before.pending, Books image b → ∃ u, content x b.payload = some u ∧ ForLater u)
    (empty : blank.val = []) (batch : Batch a seq blank rows last children)
    (wires : rows.map Recorded.wire = emits a seq.val plan.ops)
    (does : plans .host (before.localState ⟨id, .host, place⟩) a plan)
    (wake : N.wake = plan.wake) (rest : N.rest = plan.rest)
    (waiting : plan.waiting = plan.join.queue.map fun p => ((hostStorage sentBits).table y p).map Resident.seen)
    (timers : y.superseded_timers = x.superseded_timers)
    (still : (reads (H := Kept) SPRAY net fits payloads).still x) (paths : PreservesPaths x y)
    (noted : ∀ p, Noted y p → Noted x p ∨ p ∈ plan.join.queue)
    (renewed : Renewed R.rest N.rest) (flag : y.has_selective_roce = x.has_selective_roce)
    (form : tabled y.hosts = tabled x.hosts)
    (segments : Segments net y.tcp_sent_segments)
    (shows : ∀ p, p ∉ plan.join.fresh ++ plan.join.later → content y p = content x p ∨ p ∈ R.queue ∨
      Arrives (wire a (marks a)) ∧ a.payload.val = p ∨ ¬Below image (counters payloads) before p ∨
      (plan.join.stays = true ∨ Books image (wire a false) ∧
        ∀ r ∈ rows, r.event.kind = .RemoteArrival ∨ Books image r.wire → r.event.payload.val ≠ p) ∧ a.payload.val = p)
    (fit : ∀ p ∈ plan.join.fresh ++ plan.join.later, ∀ e, packets y p = some e → fits (factsOf e.descriptor))
    (laters : ∀ r ∈ rows, r.event.kind = .PacingTimer → r.event.payload.val ∈ plan.join.later →
      Deferred (image.packetIdentity r.event.payload.val).kind ∧
        ∀ e, packets y r.event.payload.val = some e → e.descriptor.kind = .Data ∨ e.descriptor.kind = .StageNotify)
    (queued' : ∀ p ∈ plan.join.own a ++ plan.join.fresh,
      (∃ e, packets y p = some e ∧ (factsOf e.descriptor).travels) ∧ chosenPath SPRAY y p ≠ none)
    (records : ∀ m ∈ image.nodes, ∀ p, HostArm.held y m p = HostArm.held x m p ∨
      m = ⟨id, .host, place⟩ ∧
        (p ∈ plan.join.queue ++ R.busy.toList ∨ Arrives (wire a (marks a)) ∧ a.payload.val = p))
    (now : ∀ o ∈ plan.ops, o.kind = .TxReady → o.time_ns = a.key.time_ns)
    (holds : plan.join.stays = false → Arrives (wire a (marks a)) ∨ Books image (wire a (marks a)) → content y a.payload.val ≠ none →
      ∃ r ∈ rows, (r.event.kind = .RemoteArrival ∨ Books image r.wire) ∧ r.event.payload.val = a.payload.val)
    (logs : HostArm.SentOnce x → (∀ p, HostArm.SentHas x p → Below image (counters payloads) before p) →
      HostArm.SentOnce y ∧ ∀ p, HostArm.SentHas y p → HostArm.SentHas x p ∨ p ∈ plan.join.queue)
    (stays' : ∀ {seq rows req r}, Queues image plans h ⟨id, .host, place⟩ a (marks a)
      (before.localState ⟨id, .host, place⟩) seq rows req r →
      seq.val = before.nextOriginSeq id → children.val = rows.map Recorded.event →
      (∀ row ∈ rows, marks row.event = row.marked) → (hostStorage sentBits).timers y = req.toList →
      Stores image course (reads SPRAY net fits payloads) x y before ⟨id, .host, place⟩ (project marks a) r →
      Moves image (counters payloads) course before ⟨id, .host, place⟩ (project marks a) r →
      reached y (materializeScalarResult image ⟨id, .host, place⟩ (project marks a) r before))
    {source : Nat → Option CutSource}
    (call : Uncut image net course source x y before ⟨id, .host, place⟩ marks a children)
    (names : ∀ o ∈ plan.ops, o.kind = .TxReady →
      o.payload.val ∈ plan.join.queue ∨ (image.packetIdentity o.payload.val).kind ≠ .data)
    (mode : (reads (H := Kept) SPRAY net fits payloads).mode)
    (books : ∃ ds : List RustTime.image.PacketDescriptor, Completion.Wrote (ds.map .sourced) x y ∧
      ds.map (Trace.descriptor kindOf) = plan.join.sourced image a (marks a) ((before.localState ⟨id, .host, place⟩).marked) ∧
      SwitchArm.Drives SPRAY x y a.payload ds) :
    ∃ seq rows req r, Shown buf image (Queues image plans) marks before x y ⟨id, .host, place⟩ h a children
      seq rows req r := by
  obtain ⟨seq, rows, req, r, S⟩ := Seats.placed (body := Queues image plans) (req := none) (timer := none) E apart filled owned ids distinct quiet told buf held rest' sync wf live mem owner role event ready completes remote stays arrives order grows new counted echo brought own again starts heads home onward booked carried empty batch wires does wake rest waiting (by rw [timers]; simp) (fun call => by
    obtain ⟨_, _, _, _, _, _, _, call⟩ := call
    have eq := call.result
    subst eq
    exact ⟨_, _, _, _, _, _, _, call⟩) still paths noted renewed flag form segments shows fit laters queued' records now holds logs stays' call names mode books
  exact ⟨seq, rows, req, r, S⟩

end DispatchProof.HostArm
