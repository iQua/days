import Proof.Dispatch.Scope
import Proof.Dispatch.OnSpec.Through

/-! # Access to earlier calls

A handler may need the history of a sender to identify its live deadline.
Strengthen the invariant of the driver's binding by the actual prefix of
dispatches. At a call, the pop, retirement and publication of that call
extend the prefix by one. The public execution has the usual view. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

theorem Through.snoc {S : StateFamily} {R : MachineState S → Frame S → MachineState S → Prop}
    {s t u : MachineState S} {fs : List (Frame S)} {f : Frame S}
    (tr : Through R s fs t) (step : R t f u) : Through R s (fs ++ [f]) u := by
  induction tr with
  | done => exact .next step (.done _)
  | next head _ ih => exact .next head (ih step)

namespace Assembly

open Model Completion SwitchArm HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {m : Machine r} {choice : Choice Rows}
    {arms : model.TransitionHandler → Body Rows}

def Prior (r : Setting H M A Y) (arms : model.TransitionHandler → Body Rows) (s : MachineState Rows) : Prop :=
  Protocol r.image (pinned (Dispatched arms) origin) ∧
    ∃ i fs, InitialMachine r.image i ∧ Synced r.image r.shape r.x₀ i ∧
    Through (Across r.image (pinned (Dispatched arms) origin) r.shape r.d.cut) i fs s

noncomputable def protectedView (r : Setting H M A Y) (arms : model.TransitionHandler → Body Rows) : View Rows Rust :=
  { r.shape with valid := fun x s => r.shape.valid x s ∧ Prior r arms s }

structure Guarded (m : Machine r) (choice : Choice Rows) (arms : model.TransitionHandler → Body Rows)
    (arm : model.TransitionHandler) : Prop where
  protocol : Protocol r.image (arms arm)
  lawful : Lawful r.image choice (arms arm)
  handles : InRun r.d r.image r.facts r.course r.values arm (arms arm) r.During →
    HandlesFrom m.buffer r.image (arms arm) r.values.marks arm (Prior r arms)

theorem Guarded.of_proves {h : model.TransitionHandler} (p : Proves m choice h (arms h)) :
    Guarded m choice arms h := ⟨p.protocol, p.lawful, fun run => HandlesAt.from_any (p.handles run)⟩

private theorem extend (m : Machine r) {x shown next : Rust} {s : MachineState Rows} {n : image.NodeDescriptor}
    {h : model.TransitionHandler} {a : Raw} {old out : Children} {timers : Timers}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {z : TransitionResult Rows (descriptor n).kind}
    (hist : Prior r arms s) (sync : Synced r.image r.shape x s)
    (call : Call r.d r.image r.c.marks r.facts.timers x shown s n h a old out)
    (pushed : r.facts.timers shown = req.toList)
    (protocol : Protocol r.image (pinned (Dispatched arms) origin))
    (pub : Publication r.image (pinned (Dispatched arms) origin) r.c.marks r.shape s x next
      (descriptor n) h a out timers seq rows req z) :
    Prior r arms (materializeScalarResult r.image (descriptor n) (project r.c.marks a) z s) := by
  have stage : r.During x s := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨_, _, q, popped, mid, after', _, _, _, _, guard, pop,
    ⟨_, taken, retire, _⟩, insert, rep, storage, _⟩ := stage.found m.reuse m.nodes m.stop m.ids call
  obtain ⟨blank, stopSeq, output, ret⟩ := protocol.emit pub.op
  let b : Reply :=
    { handler := h, start := seq, initial := blank, records := rows, last := stopSeq,
      output := output, request := req }
  let f : Frame Rows :=
    { node := descriptor n, parent := project r.c.marks a,
      input := s.localState (descriptor n), result := z }
  have called : Called r.image (pinned (Dispatched arms) origin) r.c.marks s a b f :=
    ⟨call.node, rfl, rfl, pub.start.trans (congrFun sync.cursor _), ret, pub.marked⟩
  obtain ⟨_, inc, written⟩ := batch_result ret.batch
  change stopSeq.val = seq.val + rows.length at inc
  have written : output.val = out.val := by
    change output.val = blank.val ++ rows.map Recorded.event at written
    have empty : blank.val = [] := ret.empty
    rw [written, empty, List.nil_append, pub.batch]
  have removed : Retire r.c popped b.request mid := retire.one (taken.trans pushed)
  have effects := called.effects protocol rep guard pop removed
  have tick : Dispatch r.c r.image (pinned (Dispatched arms) origin) r.d.cut q s a popped b f :=
    ⟨guard, pop, called, effects,
      publication_space rep guard pop called effects removed (by
        change ∀ layout, r.c.store.view r.c.marks mid layout → _ + output.val.length ≤ _
        rw [written]; exact storage.fits)⟩
  have publish : Drain r.c mid b.output.val after' := by change Drain r.c mid output.val after'; rw [written]; exact insert
  have step := (iteration protocol.laws rep tick removed publish).1
  have post : Synced r.image r.shape next (commit r.image s b f) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [pub.write]
      exact sync.arena.store m.owned called.member b
    · rw [pub.cursor, sync.cursor, ← inc]
      rfl
    · rw [committed called]
      exact pub.valid
  obtain ⟨_, i, fs, init, first, past⟩ := hist
  rw [committed called] at step post
  exact ⟨protocol, i, fs ++ [f], init, first, past.snoc ⟨step, call.wf, ⟨_, sync⟩, ⟨_, post⟩,
    by simp [f, materializeScalarResult], fun n ne => by simp only [f] at ne; simp [materializeScalarResult, ne]⟩⟩

theorem Guarded.binding (each : ∀ h, Guarded m choice arms h) :
    Binding r.c r.d r.image (pinned (Dispatched arms) origin) (protectedView r arms) := by
  have protocol : Protocol r.image (pinned (Dispatched arms) origin) :=
    (Protocol.dispatched fun h => (each h).protocol).pinned
  refine ⟨m.nodes, m.stop, m.owned, protocol, ?_⟩
  intro x shown next before n h a old children previous timers slot
    related wf live mem id role call read ran taken
  have prior := related.valid.2
  have sync : Synced r.image r.shape x before := ⟨related.arena, related.cursor, related.valid.1⟩
  have handles : HandlesFrom m.buffer r.image (arms h) r.c.marks h (Prior r arms) := by
    rw [m.marks]
    exact (each h).handles (Stage.inRun m.reuse m.nodes m.stop (each h).protocol m.owned
      m.distinct (sent_ready (each h).lawful) m.marks m.mode h)
  obtain ⟨seq, rows, req, z, S⟩ := handles prior rfl trivial sync wf live mem id role call read ran
  have empty : m.buffer.held x = [] := sync.valid.1
  obtain ⟨pub, _⟩ := S.publication m.buffer empty taken
  have op : pinned (Dispatched arms) origin h (descriptor n) a (r.c.marks a)
      (before.localState (descriptor n)) seq rows req z :=
    ⟨pub.op, pub.start.trans ((congrFun sync.cursor _).trans
      ((valid_decoded m.ids x before sync.valid).read sync mem).symm)⟩
  have new := extend (next := next) (timers := timers) (seq := seq) (req := req) (rows := rows) (z := z)
    (n := n) (a := a) (h := h) (out := children) (old := old) (shown := shown) m prior sync
    ⟨wf, sync.valid.1, live, mem, id, role, ran⟩ (by change m.buffer.held shown = _; rw [S.pushed, empty, List.nil_append]) protocol
    ⟨op, pub.start, pub.batch, pub.marked, pub.requests, pub.write, pub.cursor, pub.valid, pub.books, pub.tells⟩
  exact ⟨seq, rows, req, z, op, pub.start, pub.batch, pub.marked, pub.requests, pub.write, pub.cursor,
    ⟨pub.valid, new⟩, pub.books, pub.tells⟩

private theorem begin_run {s : MachineState Rows}
    (protocol : Protocol r.image (pinned (Dispatched arms) origin)) (init : InitialMachine r.image s)
    (sync : Synced r.image r.shape r.x₀ s) : Synced r.image (protectedView r arms) r.x₀ s :=
  ⟨sync.arena, sync.cursor, sync.valid, protocol, s, [], init, sync, .done _⟩

theorem Guarded.plain {s : MachineState Rows} {x : Rust}
    (sync : Synced r.image (protectedView r arms) x s) : Synced r.image r.shape x s :=
  ⟨sync.arena, sync.cursor, sync.valid.1⟩

variable {q last : Queue H M} {y : Y} {final : Rust} {before after : MachineState Rows} {frames : List (Frame Rows)}

/-- The caller supplies only the initial cut. -/
theorem Guarded.assembled (each : ∀ h, Guarded m choice arms h)
    (init : InitialMachine r.image before) (w : Whole r q last y final before) :
    Lawful r.image choice (Dispatched arms) ∧
      ∃ frames after, Execution r.c r.d r.image (pinned (Dispatched arms) origin) r.shape q before r.x₀ y last final
        r.log frames after := by
  have binding := Guarded.binding each
  obtain ⟨fs, s, loop, same, related, sees, told, shown⟩ :=
    assemble binding w.calls w.memory w.start (begin_run binding.protocol init w.sync)
  obtain ⟨serial, pending⟩ := run binding.protocol.laws w.start loop
  refine ⟨.dispatched fun h => (each h).lawful, fs, s, w.start, w.sync, binding.protocol, w.calls,
    w.calls.observed, same, loop, serial, pending, Guarded.plain related, sees, ?_, ?_⟩
  · intro i f mem
    obtain ⟨x, y, t, a, b, sync, live, input, observes⟩ := told i f mem
    exact ⟨x, y, t, a, b, Guarded.plain sync, live, input, observes⟩
  · intro f mem
    obtain ⟨x, t, sync, live, input⟩ := shown f mem
    exact ⟨x, t, Guarded.plain sync, live, input⟩

private theorem forget_prefix (all : Through (Across r.image (pinned (Dispatched arms) origin)
    (protectedView r arms) r.d.cut) before frames after) :
    Through (Across r.image (pinned (Dispatched arms) origin) r.shape r.d.cut) before frames after := by
  induction all with
  | done => exact .done _
  | next step _ tail =>
    obtain ⟨x, start⟩ := step.source
    obtain ⟨y, finish⟩ := step.result
    exact .next ⟨step.step, step.valid, ⟨x, Guarded.plain start⟩, ⟨y, Guarded.plain finish⟩, step.here, step.away⟩ tail

theorem Guarded.through (each : ∀ h, Guarded m choice arms h) (init : InitialMachine r.image before)
    (exec : Execution r.c r.d r.image (pinned (Dispatched arms) origin) r.shape q before r.x₀ y last final r.log frames after) :
    Through (Across r.image (pinned (Dispatched arms) origin) r.shape r.d.cut) before frames after := by
  have laws : Lawful r.image choice (Dispatched arms) := .dispatched fun h => (each h).lawful
  exact forget_prefix (exec.loop.through (Guarded.binding each) (graph_deterministic (Functional.pinned laws.determinate))
    exec.start exec.calls (begin_run exec.protocol init exec.began))

end Assembly
end DispatchProof
