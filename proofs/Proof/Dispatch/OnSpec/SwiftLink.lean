import Proof.Dispatch.OnSpec.SwiftStates
import Proof.Dispatch.OnSpec.SwiftResume
import Proof.Dispatch.OnSpec.HostControl

/-! # The link of a host in a run with Swift

A pause frame or a credit return first goes through the handler that all transports share, and then parked Swift senders
may start again. `swift_reopened` says that the first part is the step of the specification of PFC or of credits, as in a
run without Swift, and that the second part is the one of `SwiftResume`. It needs `swift_linking`: in every state of a run
with Swift, the queue pairs in the waiting set of a class are those whose stage has started and that wait for the link. A
Swift sender has its own flag for this instead of a place in a set. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {h : model.TransitionHandler} {id slot : Nat} {a : Raw} {mark : Bool}
  {input : RoleState Rows .host} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
  {res : TransitionResult Rows .host}

/-- The restarts of Swift senders move no queue pair. -/
theorem revived_unmoved {test : Test} {now stop : U64} {places l l' ticks} (all : Revives test now stop places l l' ticks) :
    Path Unmoved l l' := by
  induction all with
  | done => exact .refl _
  | stays _ _ _ ih => exact ih
  | restarts here _ _ _ _ _ ih => exact (Path.set here (.none fun r is => by cases is)).trans ih

/-- **Each step of a host in a run with Swift keeps its link in a good state.** -/
theorem LinkSide.swift_step {s₀ : image.HostState} (off : r.HPCC = false) (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net)
    (joined : Joined r.net) (all : Controlled r.net) (staffed : Staffed r.net) (separate : Edges.Separate r.net)
    (first : r.net.host_states.val[slot]? = some s₀) (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind))
    (call : SwiftCall r h id slot a mark input seq rows req res) (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f)
    (side : Sided r.net s₀ input.privateState.rest) (old : LinkSide r.net s₀ input.privateState.rest) :
    LinkSide r.net s₀ res.nextState.privateState.rest := by
  cases call with
  | common call => exact old.step rfl off now one joined all staffed separate first phase call told flowed side
  | sends call => exact old.serves (write := stamped) call
  | data _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does
    exact old.still _ rfl rfl rfl rfl
  | feedback _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, made⟩ := step
    exact old.moves _ (Path.at at' (.none fun r is => by rw [made] at is; cases is)) rfl rfl rfl
  | reopens remote does follows =>
    rw [follows.rest]
    obtain ⟨packet, plan, gens, ticks, _, base, opens, rfl⟩ := does
    have shared := old.replies now one joined all (told remote) separate first remote (by rw [phase, remote]; rfl) side base
    refine shared.moves _ ?_ rfl rfl rfl
    unfold Reopens at opens
    split at opens
    · split at opens
      exacts [revived_unmoved opens, opens.1 ▸ .refl _]
    · split at opens
      exacts [revived_unmoved opens, opens.1 ▸ .refl _]
    · exact opens.elim
  | drain _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    exact old.still _ rfl rfl rfl rfl
  | alarm _ _ _ does follows =>
    rw [follows.rest]
    exact old.expires does

/-- **The link of each host is in a good state in every state of a run with Swift**, with stages. `sided` is the state of the senders
    (`swift_sided`). -/
theorem swift_linking {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (p : Start.Passed im via) (bound : Start.Bound im) (recovery : Recovery im) (separate : Edges.Separate im)
    (stages : Startable im) (hpcc : r.HPCC = false) (own : r.net = im) (fits : r.fits = Edges.Fits r.net) {q last : Queue HeapT M}
    {before after : MachineState Rows} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)}
    (sided : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → ∃ s₀, im.host_states.val[slot]? = some s₀ ∧ Sided im s₀ input.privateState.rest)
    (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, HostLinks im f.node f.input := by
  subst own
  exact host_links p bound recovery rfl sided start run fits fun now first phase called told side =>
    LinkSide.swift_step hpcc now p.single stages.joined bound.controlled stages.staffed separate first phase (swift_call hpcc called) told
      (Start.Passed.flow_of p) side

/-- **What the first part of a pause frame or of a credit return does in a run with Swift**: the step of PFC or of credits, and the
    restarts of the queue pairs. `mid` is the host after this part. -/
def Reopened (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (seq : U64) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  ∃ (first : Plan HostArm.Kept) (mid : TransitionResult Rows .host), Follows a seq first mid ∧
    (HostCommanded content a seq input mid ∨ HostRefunded content a seq input mid) ∧ SwiftResume net content a seq input res first

/-- **Each pause frame and each credit return in a run with Swift is on its specification**, or a sender with HPCC
    waits for the link. -/
theorem swift_reopened {s₀ : image.HostState} (classes : SwitchArrive.Classed r.net)
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f)
    (now : OccursAt r.net slot input.privateState.rest) (remote : a.kind = .RemoteArrival)
    (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind)) (at₀ : r.net.host_states.val[slot]? = some s₀)
    (side : Sided r.net s₀ input.privateState.rest) (links : LinkSide r.net s₀ input.privateState.rest) {first : Plan HostArm.Kept} {timer : Option ArmedTimer}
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
    exact (host_commanded at₀ side links now remote (by rw [phase, remote]; rfl) does follows rfl rfl rfl).imp_left
      fun row1 => ⟨first, mid, follows, .inl row1, row⟩
  · obtain rfl : k = .credit := Kind.takes_once (HPCC := false) takes ⟨h, is⟩
    exact (host_refunded classes flowed at₀ side links now does follows rfl rfl rfl).imp_left
      fun row1 => ⟨first, mid, follows, .inr row1, row⟩

end DispatchProof.OnSpec
