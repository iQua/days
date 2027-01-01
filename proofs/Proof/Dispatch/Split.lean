import Proof.Dispatch.InRun
import Proof.Dispatch.Lawful
import Proof.Dispatch.ArmSpec

/-! # One arm from two

Some handlers do one of two things. `p` says from the event and the state of the LP when the
first body applies. `Driver.only` is the driver restricted to some calls, so each
arm keeps its own theorem, and `Arm.split` puts the two together.

`HandlesCase` is an arm for some of its calls. `HandlesAt.of_cases` and `HandlesCase.or` put the cases of one arm
together, and `HandlesAt.part` makes a case from an arm of the restricted driver. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {S : StateFamily} {A X Y T V W : Type} {d : Driver A X Y} {v : View S X}
  {image : SimulationImage S} {on : X → RustTime.image.NodeDescriptor → Raw → Prop}
  {p : (n : NodeDescriptor) → Raw → RoleState S n.kind → Prop} {yes no : Body S}
  {arm : model.TransitionHandler}

open Classical in
/-- The driver for the calls that `on` selects. It fails on any other call. -/
noncomputable def Driver.only (d : Driver A X Y) (on : X → RustTime.image.NodeDescriptor → Raw → Prop) : Driver A X Y :=
  { d with ops := { d.ops with
      dispatch_into := fun x n h a old => if on x n a then d.ops.dispatch_into x n h a old else fail .panic } }

theorem Driver.only_ran {x y : X} {n h a old out} (run : (d.only on).ops.dispatch_into x n h a old = ok (.Ok (), y, out)) :
    on x n a ∧ d.ops.dispatch_into x n h a old = ok (.Ok (), y, out) := by
  simp only [Driver.only] at run
  split at run
  · exact ⟨‹_›, run⟩
  · simp at run

theorem Driver.only_runs {x y : X} {n h a old out} (is : on x n a)
    (run : d.ops.dispatch_into x n h a old = ok (.Ok (), y, out)) :
    (d.only on).ops.dispatch_into x n h a old = ok (.Ok (), y, out) := by
  simp only [Driver.only, if_pos is]; exact run

/-- The first body for the calls of `p`, the second for the others. -/
def Split (p : (n : NodeDescriptor) → Raw → RoleState S n.kind → Prop) (yes no : Body S) : Body S :=
  fun h n a mark input seq rows req r =>
    p n a input ∧ yes h n a mark input seq rows req r ∨ ¬p n a input ∧ no h n a mark input seq rows req r

/-- The same timer buffer, for the restricted driver. -/
def TimerBuffer.only (buf : TimerBuffer d v) (on : X → RustTime.image.NodeDescriptor → Raw → Prop) : TimerBuffer (d.only on) v :=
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
    (c : Call (d.only on) image marks held x y s n h a old out) : on x n a ∧ Call d image marks held x y s n h a old out :=
  ⟨(Driver.only_ran c.ran).1, { c with ran := (Driver.only_ran c.ran).2, least := c.least }⟩

/-- The facts of the run, for one of the two arms. `into` puts its body into the body of the whole arm, for a call
    of the run that meets the restriction, at the state that the LP has there. -/
theorem InRun.only {reads : Reads S X T V W} {course : Course} {fix : Fixed T V W} {body part : Body S}
    {reached : X → MachineState S → Prop} (run : InRun d image reads course fix arm body reached)
    (into : ∀ {x y s m a old out seq rows req r}, reached x s → Call d image fix.marks reads.timers x y s m arm a old out →
      on x m a → part arm (descriptor m) a (fix.marks a) (s.localState (descriptor m)) seq rows req r →
      body arm (descriptor m) a (fix.marks a) (s.localState (descriptor m)) seq rows req r) : InRun (d.only on) image reads course fix arm part reached :=
    { mode := run.mode, observe := fun r c => run.observe r c.whole.2, cuts := fun r c => run.cuts r c.whole.2, known := run.known, made := fun r c => run.made r c.whole.2, drew := fun r c => run.drew r c.whole.2, released := fun r c => run.released r c.whole.2
      still := run.still, opening := run.opening, booked := run.booked, fits := run.fits, waits := run.waits, chosen := run.chosen, flying := run.flying
      marked := fun r c => run.marked r c.whole.2, quiet := run.quiet, sent := fun r c => run.sent r c.whole.2
      hands := fun r c => run.hands r c.whole.2
      comes := run.comes, carries := run.carries, begins := run.begins
      tokens := run.tokens, blank := run.blank, bare := run.bare, valid := run.valid, arrived := run.arrived, incoming := run.incoming, spent := run.spent
      unnoted := run.unnoted
      brings := fun r c => run.brings r c.whole.2
      begun := fun r c call => run.begun r c.whole.2 (into r c.whole.2 c.whole.1 call)
      next := fun r c call => run.next r c.whole.2 (into r c.whole.2 c.whole.1 call) }

/-- What a call of the restricted driver leaves is what the call of the driver leaves. The body may be a larger one. -/
theorem Shown.whole {buf : TimerBuffer d v} {part body : Body S} {marks : Mark} {before : MachineState S} {x shown : X}
    {n h a children seq rows req r} (one : Shown (buf.only on) image part marks before x shown n h a children seq rows req r)
    (op : body h n a (marks a) (before.localState n) seq rows req r) :
    Shown buf image body marks before x shown n h a children seq rows req r :=
  { one with op := op, start := one.start, rest := one.rest }

/-- **Two arms make one.** `on` says for the runtime state what `p` says for the state of the LP. -/
theorem Arm.split {buf : TimerBuffer d v} {marks : Mark}
    (agrees : ∀ {x before n a}, Synced image v x before → project marks a ∈ before.pending → descriptor n ∈ image.nodes →
      handler arm = ((descriptor n).kind, kind a.kind) →
      (on x n a ↔ p (descriptor n) a (before.localState (descriptor n))))
    (one : Arm (buf.only on) image yes marks arm)
    (two : Arm (buf.only fun x n a => ¬on x n a) image no marks arm) : Arm buf image (Split p yes no) marks arm := by
  refine ⟨one.protocol.split two.protocol, ?_⟩
  intro x shown before n h a old children slot eq sync wf live mem owner role call read ran
  subst eq
  have same := agrees sync live.1 mem role
  by_cases is : on x n a
  · obtain ⟨seq, rows, req, r, S⟩ := one.handles rfl sync wf live mem owner role call read (Driver.only_runs is ran)
    exact ⟨seq, rows, req, r, S.whole (.inl ⟨same.mp is, S.op⟩)⟩
  · obtain ⟨seq, rows, req, r, S⟩ := two.handles rfl sync wf live mem owner role call read
      (Driver.only_runs (on := fun x n a => ¬on x n a) is ran)
    exact ⟨seq, rows, req, r, S.whole (.inr ⟨fun yes => is (same.mpr yes), S.op⟩)⟩

/-! ## The cases of one arm -/

/-- `HandlesAt` for the calls that meet `case`. -/
def HandlesCase (buf : TimerBuffer d v) (image : SimulationImage S) (body : Body S)
    (marks : Mark) (arm : model.TransitionHandler)
    (case : X → RustTime.image.NodeDescriptor → Raw → Prop) : Prop :=
  ∀ {x shown before n h a old children slot}, h = arm → case x n a →
    Synced image v x before → MachineWellFormed image before →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending →
    descriptor n ∈ image.nodes → (descriptor n).id = a.target.val →
    handler h = ((descriptor n).kind, kind a.kind) →
    scalar.state_slot none n = Aeneas.Std.Result.ok (.Ok slot) →
    (v.arena x (descriptor n).kind)[slot.val]? = some (before.localState (descriptor n)) →
    d.ops.dispatch_into x n h a old = Aeneas.Std.Result.ok (.Ok (), shown, children) →
    ∃ seq rows req r, Shown buf image body marks before x shown (descriptor n) h a
      children seq rows req r

/-- Cases that cover every call of the arm give the arm. -/
theorem HandlesAt.of_cases {buf : TimerBuffer d v} {image : SimulationImage S} {body : Body S}
    {marks : Mark} {arm : model.TransitionHandler} {ι : Type} {case : ι → X → RustTime.image.NodeDescriptor → Raw → Prop}
    (each : ∀ i, HandlesCase buf image body marks arm (case i))
    (all : ∀ {x n a old y out}, d.ops.dispatch_into x n arm a old = Aeneas.Std.Result.ok (.Ok (), y, out) →
      ∃ i, case i x n a) : HandlesAt buf image body marks arm := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨i, here⟩ := all ran
  exact each i rfl here sync wf live mem owner role call read ran

/-- **An arm of the restricted driver is a case of the arm.** It has the calls that meet the restriction. `into` puts
    its body into the body of the arm. -/
theorem HandlesAt.part {buf : TimerBuffer d v} {image : SimulationImage S} {part body : Body S} {marks : Mark}
    {arm : model.TransitionHandler} {on : X → RustTime.image.NodeDescriptor → Raw → Prop}
    (one : HandlesAt (buf.only on) image part marks arm)
    (into : ∀ {x before n a h m mark input seq rows req r}, Synced image v x before → project marks a ∈ before.pending →
      handler arm = ((descriptor n).kind, kind a.kind) → on x n a → part h m a mark input seq rows req r →
      body h m a mark input seq rows req r) : HandlesCase buf image body marks arm on := by
  intro x shown before n h a old children slot this is sync wf live mem owner role call read ran
  subst this
  obtain ⟨seq, rows, req, r, S⟩ := one rfl sync wf live mem owner role call read (Driver.only_runs is ran)
  exact ⟨seq, rows, req, r, S.whole (into sync live.1 role is S.op)⟩

/-- **Every call meets the case**, so the case is the arm. -/
theorem HandlesCase.all {buf : TimerBuffer d v} {image : SimulationImage S} {body : Body S} {marks : Mark}
    {arm : model.TransitionHandler} {case : X → RustTime.image.NodeDescriptor → Raw → Prop}
    (one : HandlesCase buf image body marks arm case)
    (every : ∀ {x before n a}, Synced image v x before → project marks a ∈ before.pending → descriptor n ∈ image.nodes →
      handler arm = ((descriptor n).kind, kind a.kind) → case x n a) : HandlesAt buf image body marks arm := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  exact one rfl (every sync live.1 mem role) sync wf live mem owner role call read ran

/-- Two cases that together have every call make the arm. -/
theorem HandlesCase.or {buf : TimerBuffer d v} {image : SimulationImage S} {body : Body S} {marks : Mark}
    {arm : model.TransitionHandler} {case other : X → RustTime.image.NodeDescriptor → Raw → Prop}
    (one : HandlesCase buf image body marks arm case) (two : HandlesCase buf image body marks arm other) :
    HandlesCase buf image body marks arm fun x n a => case x n a ∨ other x n a :=
  fun this is => is.elim (one this) (two this)

/-! ## An arm with only the second body -/

/-- The facts of the run for the second body, if `p` holds in no call of the arm. -/
theorem InRun.second {reads : Reads S X T V W} {course : Course} {fix : Fixed T V W} {reached : X → MachineState S → Prop}
    (run : InRun d image reads course fix arm (Split p yes no) reached)
    (never : ∀ {n a s}, handler arm = (NodeDescriptor.kind n, kind a.kind) → ¬p n a s) : InRun d image reads course fix arm no reached :=
  { run with
    begun := fun there called call => run.begun there called (.inr ⟨never called.role, call⟩)
    next := fun there called call => run.next there called (.inr ⟨never called.role, call⟩) }

theorem HandlesAt.second {buf : TimerBuffer d v} {marks : Mark} (one : HandlesAt buf image no marks arm)
    (never : ∀ {n a s}, handler arm = (NodeDescriptor.kind n, kind a.kind) → ¬p n a s) : HandlesAt buf image (Split p yes no) marks arm := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  obtain ⟨seq, rows, req, r, S⟩ := one this sync wf live mem owner role call read ran
  exact ⟨seq, rows, req, r, { S with op := .inr ⟨never (this ▸ role), S.op⟩ }⟩

/-! ## The packet that goes into service -/

open Classical in
/-- The first choice for the calls of `p`, the second for the others. -/
noncomputable def Split.choice (p : (n : NodeDescriptor) → Raw → RoleState S n.kind → Prop) (one two : Choice S) : Choice S :=
  fun n a s => if p n a s then one n a s else two n a s

/-- `Lawful.split`, when each body has a choice of its own. -/
theorem Lawful.choose {one two : Choice S} (yes' : Lawful image one yes) (no' : Lawful image two no) :
    Lawful image (Split.choice p one two) (Split p yes no) where
  determinate := by
    rintro h n a mark input seq rows rows' req req' r r' (⟨on, c⟩ | ⟨off, c⟩) (⟨on', c'⟩ | ⟨off', c'⟩)
    · exact yes'.determinate c c'
    · exact absurd on off'
    · exact absurd on' off
    · exact no'.determinate c c'
  keys call := call.elim (fun c => yes'.keys c.2) fun c => no'.keys c.2
  channels call := call.elim (fun c => yes'.channels c.2) fun c => no'.channels c.2
  starts {h n a mark input seq rows req r} call := by
    rcases call with ⟨on, c⟩ | ⟨off, c⟩
    · have starts := yes'.starts c
      have same : Split.choice p one two n a input = one n a input := if_pos on
      exact ⟨fun k => same ▸ starts.ready k, starts.done, starts.other, starts.quiet⟩
    · have starts := no'.starts c
      have same : Split.choice p one two n a input = two n a input := if_neg off
      exact ⟨fun k => same ▸ starts.ready k, starts.done, starts.other, starts.quiet⟩

end DispatchProof
