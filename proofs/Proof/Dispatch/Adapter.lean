import Proof.Dispatch.Contracts

/-! # The timer adapter: identities and zero or one retirement

`ScalarDispatch::take_timers_into` (`executor/src/scalar.rs`) clears the
driver's reused vector and appends the state's own buffer, which leaves
that buffer empty. `TransitionState::new` starts with an empty buffer, so
it is empty on entry to every dispatch. A handler that pushes exactly
`req.toList` onto it (zero or one `SupersededTimer`) therefore hands the
driver exactly `req.toList`. That is `Publication.requests`, which D1c's
loop uses for its one optional retirement before inserting children.
The handler's own obligation `Handles` stops at its return. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {H M A X Y : Type} {S : StateFamily} {d : Driver A X Y} {v : View S X}
    {image : SimulationImage S} {body : Body S} {marks : Mark}

/-- One call: the handler's push and the adapter's hand-over give the
    publication D1c needs, and the buffer is empty again. -/
theorem Shown.publication (buf : TimerBuffer d v) {before : MachineState S} {x shown next : X}
    {n : NodeDescriptor} {h : model.TransitionHandler} {a : Raw} {children : Children}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {r : TransitionResult S n.kind} {previous timers : Timers}
    (empty : buf.held x = [])
    (call : Shown buf image body marks before x shown n h a children seq rows req r)
    (taken : d.ops.take_timers_into shown previous = ok (next, timers)) :
    Publication image body marks v before x next n h a children timers seq rows req r ∧
      buf.held next = [] := by
  obtain ⟨handed, cleared, arena, cursor, rest, sees, tells⟩ := buf.take taken
  refine ⟨{ op := call.op, start := call.start, batch := call.batch, marked := call.marked,
            requests := ?_, write := ?_, cursor := ?_, valid := ?_, books := fun old => (sees _).mpr (call.books old), tells := tells _ _ _ call.tells }, cleared⟩
  · rw [handed, call.pushed, empty, List.nil_append]
  · rw [arena, call.write]
  · rw [cursor, call.cursor]
  · exact (buf.valid _ _).mpr ⟨cleared, (rest _).mpr call.rest⟩

/-- D1c's `Implements` from the handler obligation alone. -/
theorem implements_of_handles (buf : TimerBuffer d v)
    (handles : Handles buf image body marks) : Implements image body marks v d := by
  intro x shown next before n h a old children previous timers slot
    sync wf live mem id role call read ran taken
  have empty : buf.held x = [] := ((buf.valid x before).mp sync.valid).1
  obtain ⟨seq, rows, req, r, shownCall⟩ := handles sync wf live mem id role call read ran
  exact ⟨seq, rows, req, r, (shownCall.publication buf empty taken).1⟩

/-- The initial state: an empty buffer and the remaining invariant give
    the `valid` premise of `production`. -/
theorem TimerBuffer.initial (buf : TimerBuffer d v) {x : X} {s : MachineState S}
    (empty : buf.held x = []) (rest : buf.rest x s) : v.valid x s :=
  (buf.valid x s).mpr ⟨empty, rest⟩

/-- A driver whose `take_timers_into` never hands over a timer and keeps
    its state, such as the projected FIFO port of `Port.lean`. -/
def TimerBuffer.idle (d : Driver A X Y) (v : View S X)
    (take : ∀ y prev, d.ops.take_timers_into y prev = ok (y, alloc.vec.Vec.new _)) :
    TimerBuffer d v where
  held _ := []
  rest := v.valid
  valid _ _ := by simp
  take {y prev next z} call := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective (call.symm.trans (take y prev)))
    exact ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ => id⟩

/-- On such a driver `Handles` is no stronger than `Implements`: the
    factorization loses nothing. -/
theorem handles_of_implements
    (take : ∀ y prev, d.ops.take_timers_into y prev = ok (y, alloc.vec.Vec.new _))
    (impl : Implements image body marks v d) :
    Handles (TimerBuffer.idle d v take) image body marks := by
  intro x shown before n h a old children slot sync wf live mem id role call read ran
  obtain ⟨seq, rows, req, r, pub⟩ :=
    impl sync wf live mem id role call read ran (take shown (alloc.vec.Vec.new _))
  have none : req.toList = [] := pub.requests.symm
  exact ⟨seq, rows, req, r,
    { op := pub.op, start := pub.start, batch := pub.batch, marked := pub.marked,
      pushed := by simp only [TimerBuffer.idle]; rw [none]; rfl,
      write := pub.write, cursor := pub.cursor, rest := pub.valid, books := pub.books, tells := pub.tells }⟩

end DispatchProof
