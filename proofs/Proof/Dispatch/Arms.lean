import Proof.Dispatch.ArmSpec

/-! # The union of the nine arms at D1c's `Binding` and `production`

`dispatch_selected` (`executor/src/scalar.rs`) matches on the handler
and runs exactly one arm. `Handles.dispatched` assembles D1e's `Handles`
of the union from one `HandlesAt` per arm, and `Arms.binding` assembles
D1c's `Binding` from one `Arm` per handler together with the static
image facts. `production_arms` runs D1d's cursor-pinned `production`
from these: each protocol row then owes exactly its own `Arm`. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {H M A X Y : Type} {S : StateFamily} {c : Containers H M A} {d : Driver A X Y}
    {v : View S X} {image : SimulationImage S} {body : Body S} {marks : Mark}
    {arms : model.TransitionHandler → Body S}

/-- A body that handles every call handles the calls of any one arm. -/
theorem HandlesAt.of_handles {buf : TimerBuffer d v} (handles : Handles buf image body marks)
    (arm : model.TransitionHandler) : HandlesAt buf image body marks arm :=
  fun _ sync wf live mem id role call read ran => handles sync wf live mem id role call read ran

/-- The union handles every call when each arm handles the calls routed to it. -/
theorem Handles.dispatched (buf : TimerBuffer d v)
    (each : ∀ h, HandlesAt buf image (arms h) marks h) :
    Handles buf image (Dispatched arms) marks := by
  intro x shown before n h a old children slot sync wf live mem id role call read ran
  obtain ⟨seq, rows, req, r, arm⟩ := each h rfl sync wf live mem id role call read ran
  exact ⟨seq, rows, req, r,
    { op := arm.op, start := arm.start, batch := arm.batch, marked := arm.marked,
      pushed := arm.pushed, write := arm.write, cursor := arm.cursor, rest := arm.rest, books := arm.books, tells := arm.tells }⟩

/-- D1c's `Binding` of the union from one `Arm` per handler. Slot
    ownership comes from the static admission facts. -/
theorem Arms.binding (buf : TimerBuffer d v)
    (each : ∀ h, Arm buf image (arms h) c.marks h)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (static : StaticImageWellFormed image) : Binding c d image (Dispatched arms) v :=
  ⟨nodes, stop, static.2.1, Protocol.dispatched fun h => (each h).protocol,
    implements_of_handles buf (Handles.dispatched buf fun h => (each h).handles)⟩

/-- D1d's cursor-pinned `production` for the union of the nine arms. -/
theorem production_arms {q last : Queue H M} {x final : X} {y : Y}
    {cursor : ∀ {k : NodeKind}, RoleState S k → Nat} (buf : TimerBuffer d v)
    (each : ∀ h, Arm buf image (arms h) c.marks h)
    (nodes : d.nodes.val.map descriptor = image.nodes) (stop : d.stop.val = image.stopTimeNs)
    (link : CursorLinked image v cursor)
    (static : StaticImageWellFormed image) (roles : InitialEventsRoleCorrect image)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind)
    (arena : v.arena x = image.stateArena) (start : v.cursor x = image.initialNextOriginSeq)
    (empty : buf.held x = []) (rest : buf.rest x (prepared image fallback))
    (startup : Startup c image q) (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log frames after, InitialMachine image (prepared image fallback) ∧
      Execution c d image (pinned (Dispatched arms) cursor) v q (prepared image fallback)
        x y last final log frames after :=
  production_pinned (Arms.binding buf each nodes stop static) link static roles fallback arena
    start (buf.initial empty rest) startup memory ran

end DispatchProof
