import Proof.Dispatch.CompletionArm
import Proof.Dispatch.InRun

/-! # What the shipped dispatcher does around an arm

`dispatch_into` clears the children buffer and calls `dispatch_selected`, which
notes the dispatch and calls the arm of the handler. `take_timers_into` clears
its buffer and moves the superseded timers into it. The arms take these facts
as `Routes` and `Reuses`. This file proves them.

The two methods belong to one `impl`, which extracts only when all nine arms do.
Until then `Enters` and `Takes` state their bodies, and `through` and `pass` are
what their proofs need. `ASSUMPTIONS.md` lists both. A run with Swift calls
`dispatch_swift_selected` instead, so it has another `Enters`. -/

namespace DispatchProof.Into

open Aeneas Aeneas.Std Result RustTime
open Completion SwitchArm

/-- The timer buffer of a state. -/
def held (x : Rust) : List scalar.SupersededTimer := x.superseded_timers.val

/-- The state with an empty timer buffer. -/
def emptied (x : Rust) : Rust := { x with superseded_timers := alloc.vec.Vec.new _ }

theorem vec_empty {α : Type} {v : alloc.vec.Vec α} (none' : v.val = []) : v = alloc.vec.Vec.new α := by
  rw [alloc.vec.Vec.eq_iff]
  simpa using none'

theorem idle {x : Rust} (none' : held x = []) : emptied x = x := by
  simp only [emptied, ← vec_empty none']

theorem cleared (y : Rust) : held (emptied y) = [] := rfl

/-- **`take_superseded_timers` hands over the timers** and leaves none. -/
theorem take {y z : Rust} {next : alloc.vec.Vec scalar.SupersededTimer}
    (run : scalar.TransitionState.take_superseded_timers y (alloc.vec.Vec.new _) = ok (z, next)) :
    z = emptied y ∧ next.val = held y := by
  obtain ⟨⟨joined, left⟩, append, run⟩ := bound run
  cases same run
  obtain ⟨slice, made, append⟩ := bound append
  cases same append
  unfold sliceOf at made
  split at made
  · cases same made
    exact ⟨rfl, (alloc.vec.Vec.from_val _ _).trans rfl⟩
  · simp at made

/-- The type of `dispatch_selected`, without the telemetry of HPCC. -/
abbrev Selected := Rust → image.NodeDescriptor → model.TransitionHandler → event.Event →
  alloc.vec.Vec event.Event →
  Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)

/-- **`dispatch_into` starts from a cleared buffer.** -/
def Enters {A Y : Type} (d : Driver A Rust Y) (selected : Selected) : Prop :=
  ∀ x n h a old, d.ops.dispatch_into x n h a old = selected x n h a (alloc.vec.Vec.new _)

variable {A Y : Type} {d : Driver A Rust Y} {selected : Selected}

/-- The arm of one handler, as `dispatch_selected` calls it. -/
theorem routes {arm : model.TransitionHandler}
    {step : Rust → image.NodeDescriptor → event.Event → alloc.vec.Vec event.Event →
      Result (core.result.Result Unit scalar.ExecutionError × Rust × alloc.vec.Vec event.Event)}
    (enters : Enters d selected)
    (calls : ∀ x n a blank, selected x n arm a blank = step x n a blank) : Routes d arm step :=
  fun {x n a old _ _} run => ⟨alloc.vec.Vec.new _, rfl, by rw [← calls, ← enters x n arm a old]; exact run⟩

/-- **`take_timers_into` starts from a cleared buffer** as well. -/
def Takes {A Y : Type} (d : Driver A Rust Y) : Prop :=
  ∀ y prev, d.ops.take_timers_into y prev =
    scalar.TransitionState.take_superseded_timers y (alloc.vec.Vec.new _)

/-- **The premise `Reuses` of every arm.** -/
theorem reuses (enters : Enters d selected) (takes : Takes d) : Reuses d held emptied where
  dispatch one two := by
    rw [enters] at one two
    cases same (one.symm.trans two)
    exact ⟨rfl, rfl⟩
  take run := take (takes _ _ ▸ run)
  idle := idle
  cleared := cleared

/-- Reading a pair and returning it again changes nothing. -/
theorem pass {R C : Type} {m : Result (R × C)} : (do let (r, out) ← m; ok (r, out)) = m := by
  cases m with
  | ret a => obtain ⟨r, out⟩ := a; simp
  | vis e k => cases e; simp only [bind_vis]; congr 1; funext x; cases x
  | div => simp

/-- `dispatch_selected` returns what an arm without the HPCC list returned. -/
theorem through {R C T : Type} {m : Result (R × Rust × C)} {list : T} :
    (do let (r, y, out, _) ← (do let (r, y, out) ← m; ok (r, y, out, list)); ok (r, y, out)) = m := by
  cases m with
  | ret a => obtain ⟨r, y, out⟩ := a; simp
  | vis e k => cases e; simp only [bind_vis]; congr 1; funext x; cases x
  | div => simp

end DispatchProof.Into
