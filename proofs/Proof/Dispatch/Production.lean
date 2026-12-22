import Proof.Dispatch.Binding
import Proof.Dispatch.Scheduling

/-! # The extracted run from the prepared image to the first failed guard -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {H M A X Y : Type} {S : StateFamily}
    {c : Containers H M A} {d : Driver A X Y} {v : View S X}
    {image : SimulationImage S} {body : Body S} {before after : MachineState S}
    {q popped mid last : Queue H M} {x final : X} {y : Y}
    {old : Children} {ts : Timers} {log : List (Visit H M X)}

/-- Storage obligations only on the queues reached by this invocation.
    The heap, bins, timers and live vector share an address space. -/
structure StorageOK (c : Containers H M A) (visit : Visit H M X) : Prop where
  pull : Configured c visit.queue
  fits : ∀ layout, c.store.view c.marks visit.residual layout →
    layout.contents.length + visit.children.val.length ≤ Usize.max

/-- Queue-space arithmetic at the publication point. The storage limit
    applies to physical entries after removal, not to logical frames. -/
theorem publication_space {a : Raw} {b : Reply} {f : Frame S} {cut : Option Nat}
    (initial : Represents c image q before) (guard : Check c q image.stopTimeNs cut true)
    (setup : Configured c q) (pop : Pop c q a popped)
    (call : Called image body c.marks before a b f) (effects : Effects image before f)
    (removed : Retire c popped b.request mid)
    (space : ∀ layout, c.store.view c.marks mid layout →
      layout.contents.length + b.output.val.length ≤ Usize.max) :
    (dispatchResidue f.parent f.result.supersededTimer before.pending).length +
      b.output.val.length ≤ Usize.max := by
  obtain ⟨head, _, _, view, good, _⟩ :=
    selected c setup initial.model initial.size guard pop
  rw [← call.parent] at head
  have request := call.returned.request
  change Request b.request (project c.marks a) f.result.supersededTimer at request
  rw [← call.parent] at request
  have timers := effects.timers
  rw [head] at timers
  obtain ⟨_, present, later⟩ := timers
  obtain ⟨_, layout, same, seen, valid, _⟩ :=
    retire c view good request present later
  cases same.unique removed
  have bound := space layout seen
  have residue : Rep layout (dispatchResidue f.parent f.result.supersededTimer before.pending) := by
    rw [head]
    exact valid
  rw [residue.perm.length_eq] at bound
  exact bound

/-- **The machine effects of a call in a run.** A released timer is pending because
    the driver removed it. -/
theorem Called.effects {a : Raw} {b : Reply} {f : Frame S} {cut : Option Nat}
    (call : Called image body c.marks before a b f) (protocol : Protocol image body)
    (initial : Represents c image q before) (guard : Check c q image.stopTimeNs cut true)
    (setup : Configured c q) (pop : Pop c q a popped) (removed : Retire c popped b.request mid) :
    Effects image before f := by
  obtain ⟨head, live, _, view, good, _⟩ := selected c setup initial.model initial.size guard pop
  rw [← call.parent] at head live
  have tr : graph body f.node f.parent f.input f.result := call.input ▸ call.transition
  have update := protocol.timers tr
  have request := call.returned.request
  change Request b.request (project c.marks a) f.result.supersededTimer at request
  rw [← call.parent] at request
  have pending := released c ⟨_, view, good⟩ (head ▸ initial.machine.1) request
    (feedback_only update) removed
  rw [← head] at pending
  exact protocol.effects tr before initial.machine live.1 call.input ⟨update, pending⟩

/-- The image and handler facts needed independently of the queue
    implementation or the number of invocations. -/
structure Binding (c : Containers H M A) (d : Driver A X Y)
    (image : SimulationImage S) (body : Body S) (v : View S X) : Prop where
  nodes : d.nodes.val.map descriptor = image.nodes
  stop : d.stop.val = image.stopTimeNs
  slots : ExactStateOwnership image
  protocol : Protocol image body
  handlers : Implements image body c.marks v d

theorem assemble (binding : Binding c d image body v)
    (calls : Calls c d q x y old ts log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit)
    (start : Represents c image q before) (sync : Synced image v x before) :
    ∃ frames after, Loop c image body d.cut q before frames last after ∧
      log.map (Visit.view c) = frames.map Frame.observation ∧ Synced image v final after ∧
      ((∀ h, recording (handler h) = true) → v.sees x before → v.sees final after) := by
  induction calls generalizing before with
  | done guard =>
    rw [binding.stop] at guard
    exact ⟨[], before, .stop guard, rfl, sync, fun _ sees => sees⟩
  | @step q x y old ts a popped n h shown children y' next requests mid out rest last final
      guard pop select invoke observe take retire insert tail ih =>
    rw [binding.stop] at guard
    have storage := memory _ List.mem_cons_self
    have setup : Configured c q := storage.pull
    obtain ⟨_, live, _⟩ := selected c setup start.model start.size guard pop
    obtain ⟨b, f, call, output, timers, valid, booked⟩ :=
      bind_handler binding.protocol binding.slots binding.nodes binding.handlers sync start.machine
        live select invoke take
    have removed := retire.one timers
    have effects := call.effects binding.protocol start guard setup pop removed
    have tick : Dispatch c image body d.cut q before a popped b f :=
      ⟨guard, setup, pop, call, effects,
        publication_space start guard setup pop call effects removed (by rw [output]; exact storage.fits)⟩
    rw [← output] at insert
    have after := (iteration binding.protocol.laws start tick removed insert).2
    obtain ⟨frames, finish, suffix, callbacks, related, later⟩ :=
      ih (fun visit mem => memory visit (List.mem_cons_of_mem _ mem)) after valid
    refine ⟨f :: frames, finish, .next tick removed insert suffix, ?_, related, fun all sees => later all (booked (all h) sees)⟩
    rw [List.map_cons, List.map_cons, callbacks]
    simp only [Visit.view, Frame.observation, call.parent, ← output, call.output.1]

/-- A returned drive invocation determines a real sequence of callbacks,
    its dispatch log, final arena and final queue. -/
structure Execution (c : Containers H M A) (d : Driver A X Y) (image : SimulationImage S)
    (body : Body S) (v : View S X) (q : Queue H M) (before : MachineState S) (x : X) (y : Y)
    (last : Queue H M) (final : X) (log : List (Visit H M X))
    (frames : List (Frame S)) (after : MachineState S) : Prop where
  start : Represents c image q before
  protocol : Protocol image body
  calls : Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer)
    log last final
  observed : Observed d y (log.map Visit.args)
  batches : log.map (Visit.view c) = frames.map Frame.observation
  loop : Loop c image body d.cut q before frames last after
  serial : Run image (graph body) d.cut before frames after
  pending : Represents c image last after
  synced : Synced image v final after
  /-- If each handler is known to record what its event records, the run has recorded what the
      model has. -/
  sees : (∀ h, recording (handler h) = true) → v.sees x before → v.sees final after

def LiveStorage (c : Containers H M A) (d : Driver A X Y) (q : Queue H M)
    (x : X) (y : Y) (last : Queue H M) (final : X) : Prop :=
  ∀ log, Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer)
    log last final → ∀ visit ∈ log, StorageOK c visit

theorem execute_run (binding : Binding c d image body v)
    (start : Represents c image q before) (sync : Synced image v x before)
    (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log frames after, Execution c d image body v q before x y last final log frames after := by
  obtain ⟨log, calls⟩ := recover c d ran
  obtain ⟨frames, after, loop, same, related, sees⟩ :=
    assemble binding calls (memory _ calls) start sync
  obtain ⟨serial, pending⟩ := run binding.protocol.laws start loop
  exact ⟨log, frames, after, start, binding.protocol, calls, calls.observed, same, loop, serial, pending, related, sees⟩

/-- Bind the actual loader inputs. The size of the initial event list
    comes from the source slice, not a separate machine assumption. -/
structure Startup (c : Containers H M A) (image : SimulationImage S) (q : Queue H M) where
  I : Type
  F : Type
  Q : Type
  B : Type
  loader : Loader I F Q B c.store c.marks
  it : I
  seen : F
  emptyQueue : Q
  loaded : Q
  events : Slice Raw
  input : loader.source it = events.val
  same : events.val.map (project c.marks) = image.initialEvents
  view : c.store.view c.marks (loader.queue emptyQueue) (empty (loader.source it).length)
  blank : loader.seen seen = []
  load : scalar.load_events loader.next loader.fresh loader.put it seen emptyQueue =
    ok (.Ok (), loaded)
  queue : loader.queue loaded = q

theorem Startup.represents (startup : Startup c image q) (init : InitialMachine image before) :
    Represents c image q before := by
  obtain ⟨loaded, ok, result⟩ := DispatchProof.load (c := c) startup.loader startup.it startup.seen
    startup.emptyQueue startup.view startup.blank (by rw [startup.input]; exact startup.events.property)
    (by rw [startup.input, startup.same]) init
  cases ok_injective (ok.symm.trans startup.load)
  rw [← startup.queue]
  exact result

/-- From an admitted prepared image, the extracted loader and the
    actual returned loop. No input machine invariant, logical queue
    representation, loop, or list of frames is supplied by the caller. -/
theorem production (binding : Binding c d image body v)
    (static : StaticImageWellFormed image) (roles : InitialEventsRoleCorrect image)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind)
    (arena : v.arena x = image.stateArena) (cursor : v.cursor x = image.initialNextOriginSeq)
    (valid : v.valid x (prepared image fallback)) (startup : Startup c image q)
    (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log frames after, InitialMachine image (prepared image fallback) ∧
      Execution c d image body v q (prepared image fallback) x y last final log frames after := by
  obtain ⟨init, agree⟩ := prepare static roles fallback
  have sync : Synced image v x (prepared image fallback) :=
    ⟨by rw [arena]; exact agree, cursor, valid⟩
  obtain ⟨log, frames, after, executed⟩ :=
    execute_run binding (startup.represents init) sync memory ran
  exact ⟨log, frames, after, init, executed⟩

end DispatchProof
