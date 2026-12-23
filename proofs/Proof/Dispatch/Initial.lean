import Proof.Dispatch.Arms

/-! # The cursor of a decoded view: initial value, pinning and one call

Rust keeps each LP's origin cursor in its own role state
(`next_origin_seq` of `HostState` and `SwitchState`, `executor/src/image.rs`).
`TransitionState::new` (`executor/src/scalar.rs`) clones the image's host
and switch tables unchanged and sets `local_node = None`. For a view that
decodes the cursor from the stored role states (`Decoded`):

* `Decoded.initial`: the `cursor` premise of `production` follows from
  its `arena` premise and the image fact `OriginsStored`;
* `Decoded.read`, `Implements.pinned_decoded`: on a synchronized state
  the decoded cursor is the machine's cursor, so D1d's pinning needs no
  separate `CursorLinked` invariant;
* `Decoded.step`: the handler's `cursor` field follows from its `write`
  field and `Advances`, by unique slot ownership.

`production_decoded` composes the first two with `Arms.binding`;
`Decoded.step` is standalone. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {H M A X Y : Type} {S : StateFamily} {c : Containers H M A} {d : Driver A X Y}
    {v : View S X} {image : SimulationImage S} {body : Body S} {marks : Mark}
    {cursor : ∀ {k : NodeKind}, RoleState S k → Nat} {x next : X}

/-- The initial cursor is decoded from the image's own tables. -/
theorem Decoded.initial (dec : Decoded image v cursor x) (arena : v.arena x = image.stateArena)
    (origins : OriginsStored image cursor) : v.cursor x = image.initialNextOriginSeq := by
  funext id
  by_cases declared : ∃ n ∈ image.nodes, n.id = id
  · obtain ⟨n, mem, rfl⟩ := declared
    obtain ⟨st, slot, eq⟩ := dec.stored n mem
    obtain ⟨st', slot', eq'⟩ := origins n mem
    rw [arena, slot'] at slot
    obtain rfl := Option.some.inj slot
    exact eq.trans eq'
  · exact dec.ghost id fun n mem same => declared ⟨n, mem, same⟩

/-- On a synchronized state the decoded cursor of each declared LP is
    the machine's cursor. -/
theorem Decoded.read {s : MachineState S} (dec : Decoded image v cursor x)
    (sync : Synced image v x s) {n : NodeDescriptor} (mem : n ∈ image.nodes) :
    cursor (s.localState n) = s.nextOriginSeq n.id := by
  obtain ⟨st, slot, eq⟩ := dec.stored n mem
  rw [sync.arena n mem] at slot
  obtain rfl := Option.some.inj slot
  rw [← eq, sync.cursor]

/-- D1d's `Implements.pinned` with `CursorLinked` replaced by a decoded view. -/
theorem Implements.pinned_decoded (impl : Implements image body marks v d)
    (dec : ∀ x s, v.valid x s → Decoded image v cursor x) :
    Implements image (DispatchProof.pinned body cursor) marks v d := by
  intro x shown next before n h a old children previous timers slot
    sync wf live declared id branch call read ran taken
  obtain ⟨seq, rows, req, r, pub⟩ := impl sync wf live declared id branch call read ran taken
  exact ⟨seq, rows, req, r,
    ⟨⟨pub.op, pub.start.trans ((congrFun sync.cursor _).trans
        ((dec x before sync.valid).read sync declared).symm)⟩,
      pub.start, pub.batch, pub.marked, pub.requests, pub.write, pub.cursor, pub.valid, pub.books, pub.tells⟩⟩

/-- One call on a decoded view: the written role state determines the
    new cursor, and every other LP keeps its own. -/
theorem Decoded.step (owned : ExactStateOwnership image) (dec : Decoded image v cursor x)
    (after : Decoded image v cursor next) {n : NodeDescriptor} (mem : n ∈ image.nodes)
    {r : TransitionResult S n.kind} {seq rows : Nat} (advances : cursor r.nextState = seq + rows)
    (written : v.arena next = write (v.arena x) n r.nextState) :
    v.cursor next = fun id => if id = n.id then seq + rows else v.cursor x id := by
  funext id
  by_cases same : id = n.id
  · subst id
    obtain ⟨st, slot, eq⟩ := after.stored n mem
    obtain ⟨old, present, _⟩ := dec.stored n mem
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp present
    have stored : (v.arena next n.kind)[n.stateSlot]? = some r.nextState := by
      simp [written, write, bound]
    rw [stored] at slot
    obtain rfl := Option.some.inj slot
    simp only [ite_true]
    exact eq.trans advances
  · simp only [same, ite_false]
    by_cases declared : ∃ m ∈ image.nodes, m.id = id
    · obtain ⟨m, member, rfl⟩ := declared
      have other : m ≠ n := fun eq => same (congrArg NodeDescriptor.id eq)
      obtain ⟨st, slot, eq⟩ := after.stored m member
      obtain ⟨st', slot', eq'⟩ := dec.stored m member
      have kept : (v.arena next m.kind)[m.stateSlot]? = (v.arena x m.kind)[m.stateSlot]? := by
        rw [written]
        by_cases role : n.kind = m.kind
        · have dif : n.stateSlot ≠ m.stateSlot :=
            fun eq => other (private_slot owned member mem role.symm eq.symm)
          simp [write, role, List.getElem?_set_ne dif]
        · simp [write, role]
      rw [kept, slot'] at slot
      obtain rfl := Option.some.inj slot
      exact eq.trans eq'.symm
    · have undeclared : ∀ m ∈ image.nodes, m.id ≠ id := fun m mem eq => declared ⟨m, mem, eq⟩
      rw [after.ghost id undeclared, dec.ghost id undeclared]

/-- D1c's `Binding` of the union, pinned on a decoded view. -/
theorem Arms.binding_decoded (buf : TimerBuffer d v)
    {arms : model.TransitionHandler → Body S}
    (each : ∀ h, Arm buf image (arms h) c.marks h)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (static : StaticImageWellFormed image)
    (dec : ∀ x s, v.valid x s → Decoded image v cursor x) :
    Binding c d image (pinned (Dispatched arms) cursor) v :=
  let b := Arms.binding buf each nodes stop static
  ⟨b.nodes, b.stop, b.slots, b.protocol.pinned, Implements.pinned_decoded b.handlers dec⟩

/-- `production` for the union of the arms on a decoded view: the
    initial cursor and the pinning come from the decoding. -/
theorem production_decoded {q last : Queue H M} {x final : X} {y : Y}
    (buf : TimerBuffer d v) {arms : model.TransitionHandler → Body S}
    (each : ∀ h, Arm buf image (arms h) c.marks h)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (dec : ∀ x s, v.valid x s → Decoded image v cursor x)
    (origins : OriginsStored image cursor)
    (static : StaticImageWellFormed image) (roles : InitialEventsRoleCorrect image)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind)
    (arena : v.arena x = image.stateArena)
    (empty : buf.held x = []) (rest : buf.rest x (prepared image fallback))
    (startup : Startup c image q) (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log frames after, InitialMachine image (prepared image fallback) ∧
      Execution c d image (pinned (Dispatched arms) cursor) v q (prepared image fallback)
        x y last final log frames after :=
  have valid := buf.initial empty rest
  production (Arms.binding_decoded buf each nodes stop static dec) static roles fallback arena
    ((dec x _ valid).initial arena origins) valid startup memory ran

end DispatchProof
