import Proof.Dispatch.InRun
import Proof.Dispatch.Lawful
import Proof.Dispatch.ArmSpec

/-! # One arm from two

A handler that serves two kinds of event has one arm for each. `p` says which events
the first arm takes. `Driver.only` is the driver restricted to these events, so each
arm keeps its own theorem, and `Arm.split` puts the two together. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {S : StateFamily} {A X Y T V W : Type} {d : Driver A X Y} {v : View S X}
  {image : SimulationImage S} {p : Raw → Prop} {yes no : Body S} {arm : model.TransitionHandler}

open Classical in
/-- The driver for the events that `p` selects. It fails on any other event. -/
noncomputable def Driver.only (d : Driver A X Y) (p : Raw → Prop) : Driver A X Y :=
  { d with ops := { d.ops with
      dispatch_into := fun x n h a old => if p a then d.ops.dispatch_into x n h a old else fail .panic } }

theorem Driver.only_ran {x y : X} {n h a old out} (run : (d.only p).ops.dispatch_into x n h a old = ok (.Ok (), y, out)) :
    p a ∧ d.ops.dispatch_into x n h a old = ok (.Ok (), y, out) := by
  simp only [Driver.only] at run
  split at run
  · exact ⟨‹_›, run⟩
  · simp at run

theorem Driver.only_runs {x y : X} {n h a old out} (on : p a)
    (run : d.ops.dispatch_into x n h a old = ok (.Ok (), y, out)) :
    (d.only p).ops.dispatch_into x n h a old = ok (.Ok (), y, out) := by
  simp only [Driver.only, if_pos on]; exact run

/-- The first body for the events of `p`, the second for the others. -/
def Split (p : Raw → Prop) (yes no : Body S) : Body S := fun h n a mark input seq rows req r =>
  p a ∧ yes h n a mark input seq rows req r ∨ ¬p a ∧ no h n a mark input seq rows req r

/-- The same timer buffer, for the restricted driver. -/
def TimerBuffer.only (buf : TimerBuffer d v) (p : Raw → Prop) : TimerBuffer (d.only p) v :=
  ⟨buf.held, buf.rest, buf.valid, buf.take⟩

theorem Split.graph {n e input r} (tr : graph (Split p yes no) n e input r) :
    DispatchProof.graph yes n e input r ∨ DispatchProof.graph no n e input r := by
  obtain ⟨a, mark, b, eq, ret⟩ := tr
  rcases ret.called with ⟨_, call⟩ | ⟨_, call⟩
  · exact .inl ⟨a, mark, b, eq, { ret with called := call }⟩
  · exact .inr ⟨a, mark, b, eq, { ret with called := call }⟩

theorem Protocol.split (one : Protocol image yes) (two : Protocol image no) : Protocol image (Split p yes no) where
  laws :=
    { ids := one.laws.ids, oracle := one.laws.oracle
      targets := fun _ _ _ _ tr => (Split.graph tr).elim (one.laws.targets _ _ _ _) (two.laws.targets _ _ _ _)
      descriptors := fun _ _ _ _ tr =>
        (Split.graph tr).elim (one.laws.descriptors _ _ _ _) (two.laws.descriptors _ _ _ _) }
  emit call := by
    rcases call with ⟨on, call⟩ | ⟨off, call⟩
    · obtain ⟨blank, last, out, ret⟩ := one.emit call
      exact ⟨blank, last, out, { ret with called := .inl ⟨on, ret.called⟩ }⟩
    · obtain ⟨blank, last, out, ret⟩ := two.emit call
      exact ⟨blank, last, out, { ret with called := .inr ⟨off, ret.called⟩ }⟩
  timers tr := (Split.graph tr).elim one.timers two.timers
  effects tr := (Split.graph tr).elim one.effects two.effects

theorem Lawful.split {choice : Choice S} (one : Lawful image choice yes) (two : Lawful image choice no) :
    Lawful image choice (Split p yes no) where
  determinate := by
    rintro h n a mark input seq rows rows' req req' r r' (⟨on, c⟩ | ⟨off, c⟩) (⟨on', c'⟩ | ⟨off', c'⟩)
    · exact one.determinate c c'
    · exact absurd on off'
    · exact absurd on' off
    · exact two.determinate c c'
  keys call := call.elim (fun c => one.keys c.2) fun c => two.keys c.2
  channels call := call.elim (fun c => one.channels c.2) fun c => two.channels c.2
  starts call := call.elim (fun c => one.starts c.2) fun c => two.starts c.2

theorem Call.whole {marks : Mark} {held : X → List scalar.SupersededTimer} {x y : X} {s : MachineState S} {n h a old out}
    (c : Call (d.only p) image marks held x y s n h a old out) : p a ∧ Call d image marks held x y s n h a old out :=
  ⟨(Driver.only_ran c.ran).1, { c with ran := (Driver.only_ran c.ran).2, least := c.least }⟩

/-- The facts of the run, for one of the two arms. -/
theorem InRun.only {reads : Reads S X T V W} {course : Course} {fix : Fixed T V W} {body part : Body S}
    {reached : X → MachineState S → Prop} (run : InRun d image reads course fix arm body reached)
    (into : ∀ {h n a mark input seq rows req r}, p a → part h n a mark input seq rows req r →
      body h n a mark input seq rows req r) : InRun (d.only p) image reads course fix arm part reached :=
    { known := run.known, made := fun r c => run.made r c.whole.2, released := fun r c => run.released r c.whole.2
      still := run.still, opening := run.opening, booked := run.booked, fits := run.fits, waits := run.waits, chosen := run.chosen, flying := run.flying
      marked := fun r c => run.marked r c.whole.2, quiet := run.quiet, sent := fun r c => run.sent r c.whole.2
      hands := fun r c => run.hands r c.whole.2
      comes := run.comes, carries := run.carries, begins := run.begins
      tokens := run.tokens, blank := run.blank, bare := run.bare, valid := run.valid, arrived := run.arrived
      unnoted := run.unnoted
      brings := fun r c => run.brings r c.whole.2
      begun := fun r c call => run.begun r c.whole.2 (into c.whole.1 call)
      next := fun r c call => run.next r c.whole.2 (into c.whole.1 call) }

/-- **Two arms make one.** -/
theorem Arm.split {buf : TimerBuffer d v} {marks : Mark} (one : Arm (buf.only p) image yes marks arm)
    (two : Arm (buf.only fun a => ¬p a) image no marks arm) : Arm buf image (Split p yes no) marks arm := by
  refine ⟨one.protocol.split two.protocol, ?_⟩
  intro x shown before n h a old children slot eq sync wf live mem owner role call read ran
  by_cases on : p a
  · obtain ⟨seq, rows, req, r, S⟩ := one.handles eq sync wf live mem owner role call read (Driver.only_runs on ran)
    exact ⟨seq, rows, req, r, .inl ⟨on, S.op⟩, S.start, S.batch, S.marked, S.pushed, S.write, S.cursor, S.rest, S.books⟩
  · obtain ⟨seq, rows, req, r, S⟩ := two.handles eq sync wf live mem owner role call read
      (Driver.only_runs (p := fun a => ¬p a) on ran)
    exact ⟨seq, rows, req, r, .inr ⟨on, S.op⟩, S.start, S.batch, S.marked, S.pushed, S.write, S.cursor, S.rest, S.books⟩

end DispatchProof
