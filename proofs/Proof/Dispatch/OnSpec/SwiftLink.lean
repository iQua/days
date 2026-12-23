import Proof.Dispatch.OnSpec.SwiftStates
import Proof.Dispatch.OnSpec.SwiftResume
import Proof.Dispatch.OnSpec.HostControl

/-! # The link of a host in a run with Swift

A pause frame or a credit return first goes through the handler that all transports share, and then parked Swift senders
may start again. `swift_reopened` says that the first part is the step of the specification of PFC or of credits, as in a
run without Swift, and that the second part is the one of `SwiftResume`. It needs `swift_linked`: in every state of a run
with Swift, the Go-back-N pairs in the waiting set of a class are those that wait for the link. `swift_recovering` says the
same of the pairs with selective records. A Swift sender has its own flag for this instead of a place in a set. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {h : model.TransitionHandler} {id slot : Nat} {a : Raw} {mark : Bool}
  {input : RoleState Rows .host} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {res : TransitionResult Rows .host}

/-- The restarts of Swift senders move no Go-back-N pair. -/
theorem revived_quiet {test : Test} {now stop : U64} {places l l' ticks} (all : Revives test now stop places l l' ticks) :
    Path Quiet l l' := by
  induction all with
  | done => exact .refl _
  | stays _ _ _ ih => exact ih
  | restarts here _ _ _ _ _ ih => exact (Path.set here (.none fun r is => by cases is)).trans ih

/-- **Each step of a host in a run with Swift keeps its link in a good state.** -/
theorem Linked.swift_step (flat : Unstaged r.net) (off : r.HPCC = false) (now : OccursAt r.net slot input.privateState.rest)
    (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind)) (call : SwiftCall r h id slot a mark input seq rows req res)
    (senders : Senders r.net ⟨id, .host, slot⟩ input) (old : Linked r.net ⟨id, .host, slot⟩ input) :
    Linked r.net ⟨id, .host, slot⟩ res.nextState := by
  cases call with
  | common call => exact Linked.step flat off now phase call senders old
  | sends call => exact fun s₀ first => After.serves (old s₀ first) call
  | data _ does follows =>
    intro s₀ first
    change After r.net s₀ _
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does
    exact After.still (old s₀ first) _ rfl rfl
  | feedback _ does follows =>
    intro s₀ first
    change After r.net s₀ _
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, made⟩ := step
    exact After.moves (old s₀ first) _ (Path.at at' (.none fun r is => by rw [made] at is; cases is)) rfl
  | reopens remote does follows =>
    intro s₀ first
    change After r.net s₀ _
    rw [follows.rest]
    obtain ⟨packet, plan, gens, ticks, _, base, opens, rfl⟩ := does
    rw [← off] at base
    have shared := After.replies flat off now remote (by rw [phase, remote]; rfl) senders first (old s₀ first) base
    refine After.moves shared _ ?_ rfl
    unfold Reopens at opens
    split at opens
    · split at opens
      exacts [revived_quiet opens, opens.1 ▸ .refl _]
    · split at opens
      exacts [revived_quiet opens, opens.1 ▸ .refl _]
    · exact opens.elim
  | drain _ does follows =>
    intro s₀ first
    change After r.net s₀ _
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    exact After.still (old s₀ first) _ rfl rfl
  | alarm _ _ _ does follows =>
    intro s₀ first
    change After r.net s₀ _
    rw [follows.rest]
    exact After.expires (old s₀ first) does

/-- **The link of each host is in a good state in every state of a run with Swift.** -/
theorem swift_linked {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (vetted : Vetted im) (flat : Unstaged im) (own : r.net = im)
    (hpcc : r.HPCC = false) (stop : r.image.stopTimeNs = im.stop_time_ns.val) (fits : r.fits = Edges.Fits r.net) {q last : Queue HeapT M}
    {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)}
    (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Linked im f.node f.input := by
  have all := healthy p checked vetted own hpcc stop fits start run
  subst own
  refine (run.loop.always (Linked r.net) (Linked.start checked start run) ?_).1
  intro f mem old
  have all := all f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent called pending eq all
  subst parent eq
  cases role with
  | switch => trivial
  | host => exact Linked.swift_step flat hpcc (occurs sync member) (phased sync pending) (swift_call hpcc called) (all.2.2.1 flat) old

theorem revived_carry {test : Test} {now stop : U64} {places l l' ticks} (all : Revives test now stop places l l' ticks) :
    Path Carry l l' := by
  induction all with
  | done => exact .refl _
  | stays _ _ _ ih => exact ih
  | restarts here _ _ _ _ _ ih => exact (Path.set here (.none fun r is => by cases is)).trans ih

/-- **Each step of a host in a run with Swift keeps its pairs with selective records in a good state.** -/
theorem Recovering.swift_step (flat : Unstaged r.net) (off : r.HPCC = false) (one : OneSender r.net) (separate : Edges.Separate r.net)
    (now : OccursAt r.net slot input.privateState.rest) (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (senders : Senders r.net ⟨id, .host, slot⟩ input)
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f)
    (call : SwiftCall r h id slot a mark input seq rows req res) (old : Recovering false r.net ⟨id, .host, slot⟩ input) :
    Recovering false r.net ⟨id, .host, slot⟩ res.nextState := by
  cases call with
  | common call => exact off ▸ Recovering.step flat one separate now told senders flowed call (off.symm ▸ old)
  | sends call => exact Recovered.serves old call
  | data _ does follows =>
    change Recovered false r.net _
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does
    exact Recovered.still old _ rfl rfl rfl
  | feedback _ does follows =>
    change Recovered false r.net _
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, made⟩ := step
    exact Recovered.moves old _ (Path.at at' (.none fun r is => by rw [made] at is; cases is)) rfl fun _ l' is => ⟨l', is, rfl⟩
  | reopens remote does follows =>
    change Recovered false r.net _
    rw [follows.rest]
    obtain ⟨packet, plan, gens, ticks, _, base, opens, rfl⟩ := does
    rw [← off] at base old
    have shared := Recovered.replies flat one separate now (told remote) senders old base
    rw [off] at shared
    refine Recovered.moves shared _ ?_ rfl fun _ l' is => ⟨l', is, rfl⟩
    unfold Reopens at opens
    split at opens
    · split at opens
      exacts [revived_carry opens, opens.1 ▸ .refl _]
    · split at opens
      exacts [revived_carry opens, opens.1 ▸ .refl _]
    · exact opens.elim
  | drain _ does follows =>
    change Recovered false r.net _
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    exact Recovered.still old _ rfl rfl rfl
  | alarm _ _ _ does follows =>
    change Recovered false r.net _
    rw [follows.rest]
    exact Recovered.expires old does

/-- **The pairs with selective records of each host are in a good state in every state of a run with Swift.** -/
theorem swift_recovering {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (vetted : Vetted im) (recovery : Recovery im)
    (separate : Edges.Separate im) (flat : Unstaged im) (own : r.net = im)
    (hpcc : r.HPCC = false) (stop : r.image.stopTimeNs = im.stop_time_ns.val) (fits : r.fits = Edges.Fits r.net) {q last : Queue HeapT M}
    {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)}
    (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Recovering false im f.node f.input := by
  have all := healthy p checked vetted own hpcc stop fits start run
  subst own
  refine (run.loop.always (Recovering false r.net) (Recovering.start p checked recovery flat start run) ?_).1
  intro f mem old
  have all := all f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent called pending eq all
  subst parent eq
  cases role with
  | switch => trivial
  | host =>
    exact Recovering.swift_step flat hpcc p.single separate (occurs sync member)
      (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl))) (all.2.2.1 flat) (Start.Passed.flow_of p)
      (swift_call hpcc called) old

/-- **What the first part of a pause frame or of a credit return does in a run with Swift**: the step of PFC or of credits, and the
    restarts of the queue pairs. `mid` is the host after this part. -/
def Reopened (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  ∃ (first : Plan HostArm.Kept) (mid : TransitionResult Rows .host), Follows a seq first mid ∧
    (HostCommanded content a seq input mid ∨ HostRefunded content a seq input mid) ∧ SwiftResume net content a seq input res first

/-- **Each pause frame and each credit return in a run with Swift is on its specification**, or a sender with HPCC
    waits for the link. -/
theorem swift_reopened (flat : Unstaged r.net) (classes : SwitchArrive.Classed r.net)
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f)
    (now : OccursAt r.net slot input.privateState.rest) (remote : a.kind = .RemoteArrival)
    (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind)) (senders : Senders r.net ⟨id, .host, slot⟩ input)
    (linked : Linked r.net ⟨id, .host, slot⟩ input) (recovers : Recovering false r.net ⟨id, .host, slot⟩ input) {first : Plan HostArm.Kept} {timer : Option ArmedTimer}
    (base : hostReplies false r.values.content r.values.carried .host input a first timer)
    (row : SwiftResume r.net r.values.content a seq input res first) :
    Reopened r.net r.values.content a seq input res ∨ OtherWaits input.privateState.rest := by
  have row' := row
  obtain ⟨packet, _, _, came, link, _⟩ := row'
  let mid : TransitionResult Rows .host := { res with
    children := emits a seq.val first.ops
    nextState := { input with
      privateState := { input.privateState with rest := first.rest, wake := first.wake, waiting := first.waiting }
      serviceQueue := first.join.queue } }
  have follows : Follows a seq first mid := ⟨rfl, rfl, rfl⟩
  obtain ⟨k, does⟩ := base
  obtain ⟨p, came', takes⟩ := Kind.brings does
  cases came.once came'
  rcases link with ⟨h, is⟩ | ⟨h, is⟩
  · obtain rfl : k = .pause := Kind.takes_once (HPCC := false) takes ⟨h, is⟩
    exact (host_commanded flat linked senders recovers now remote (by rw [phase, remote]; rfl) does follows rfl rfl rfl).imp_left
      fun row1 => ⟨first, mid, follows, .inl row1, row⟩
  · obtain rfl : k = .credit := Kind.takes_once (HPCC := false) takes ⟨h, is⟩
    exact (host_refunded flat classes flowed linked senders recovers now does follows rfl rfl rfl).imp_left
      fun row1 => ⟨first, mid, follows, .inr row1, row⟩

end DispatchProof.OnSpec
