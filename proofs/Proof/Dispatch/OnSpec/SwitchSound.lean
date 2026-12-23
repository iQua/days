import Proof.Dispatch.OnSpec.SwitchCredits
import Proof.Dispatch.StartArms
import Proof.Dispatch.Frames

/-! # The PFC state of the switches of a run

Every PFC port of a run has valid monitors and ordered sets of controllers (`PauseSound`): the ports of the image have them, and
each step of a switch keeps them. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive Assembly
open HostArm (Paths flowOf)

/-- **The PFC state of a switch LP is sound.** -/
def Monitored (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, _⟩, _ => True
  | ⟨_, .switch, _⟩, input => input.privateState.rest.net = net ∧
      ∀ q p, input.privateState.rest.queues = [q] → pfcOf q.pfc = some p → PauseSound p

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
  {h : model.TransitionHandler}

/-- A service changes the scheduler and no link control. -/
theorem Chosen.pfc {q after : image.SwitchQueueState} {allowed : image.PacketDescriptor → Bool} {waiting : List Seen} {id : Nat}
    (chosen : Chosen q allowed waiting id after) : after.pfc = q.pfc := by
  unfold Chosen at chosen
  split at chosen <;> first
    | rw [chosen.2]
    | (obtain ⟨_, _, _, _, _, rfl⟩ := chosen; rfl)

/-- An arrival changes the scheduler and no link control. -/
theorem Placed.pfc {net : image.SimulationImage} {q after : image.SwitchQueueState} {waiting : List Seen}
    {packet : image.PacketDescriptor} {now : U64} {place : Nat} (placed : Placed net q after waiting packet now place) :
    after.pfc = q.pfc := by
  unfold Placed at placed
  split at placed <;> first
    | rw [placed.2]
    | (obtain ⟨_, _, _, rfl, _⟩ := placed; rfl)

/-- The kinds of a port. -/
theorem kinds (off : r.HPCC = false) (kept : Kept) : Plain r.HPCC kept ∨ Metered r.HPCC kept ∨ Funded r.HPCC kept := by
  unfold Plain Metered Funded
  cases onCredit kept <;> cases SwitchReady.paused kept <;> simp [off]

section
variable {net : image.SimulationImage} (old : Monitored net ⟨id, .switch, slot⟩ input)
include old

/-- The state is the same in what `Monitored` reads. -/
theorem Monitored.same (rest : res.nextState.privateState.rest.net = input.privateState.rest.net)
    (queues : ∀ q', res.nextState.privateState.rest.queues = [q'] →
      ∃ q, input.privateState.rest.queues = [q] ∧ ∀ p', pfcOf q'.pfc = some p' → ∃ p, pfcOf q.pfc = some p ∧ (PauseSound p → PauseSound p')) :
    Monitored net ⟨id, .switch, slot⟩ res.nextState := by
  refine ⟨rest.trans old.1, fun q' p' one' which' => ?_⟩
  obtain ⟨q, one, moves⟩ := queues q' one'
  obtain ⟨p, which, keeps⟩ := moves p' which'
  exact keeps (old.2 q p one which)

theorem Monitored.rests (same : res.nextState.privateState.rest = input.privateState.rest) :
    Monitored net ⟨id, .switch, slot⟩ res.nextState := by
  exact ⟨(congrArg SwitchArm.Kept.net same).trans old.1, fun q p one => old.2 q p ((congrArg SwitchArm.Kept.queues same).symm.trans one)⟩
end

/-- **Each step of a switch keeps its PFC state sound.** -/
theorem Monitored.step {net : image.SimulationImage} (off : r.HPCC = false) (port : OnSpec.Port a.key.time_ns.val input)
    (phase : a.key.phase.val = eventPhase (kind a.kind)) (classes : Classed net)
    (call : bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Monitored net ⟨id, .switch, slot⟩ input) : Monitored net ⟨id, .switch, slot⟩ res.nextState := by
  have classes : Classed input.privateState.rest.net := old.1 ▸ classes
  have serve : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Monitored net ⟨id, .switch, slot⟩ res.nextState := fun call => by
    rcases kinds off input.privateState.rest with plain | plain | plain
    · rcases switch_sends port plain call with ⟨q, after, i, _, one, chosen, _, _, _, eq⟩ | ⟨_, same⟩
      · refine old.same (by rw [eq]; rfl) fun q' one' => ⟨q, one, fun p' is => ⟨p', ?_, fun good => good⟩⟩
        rw [eq] at one'
        obtain rfl := List.singleton_inj.mp one'
        rwa [chosen.pfc] at is
      · exact old.rests same
    · rcases metered_sends port plain classes old.2 call with
        ⟨q, p, after, _, _, _, _, _, _, _, small, _, _, p', one, which, _, _, _, _, _, _, moved, _, _, _, eq⟩ | ⟨_, same⟩
      · refine old.same (by rw [eq]; rfl) fun q' one' => ⟨q, one, fun p1 is => ⟨p, which, fun good => ?_⟩⟩
        rw [eq] at one'
        obtain rfl := List.singleton_inj.mp one'
        obtain rfl := Option.some.inj ((pfcOf_with _ _).symm.trans is)
        exact moved.sound good
      · exact old.rests same
    · rcases credit_sends port plain call with
        ⟨q, c, c', after, _, _, _, _, _, _, _, _, one, which, _, _, _, _, _, _, _, _, _, _, eq⟩ | ⟨_, same⟩
      · refine old.same (by rw [eq]; rfl) fun q' one' => ⟨q, one, fun p1 is => ?_⟩
        rw [eq] at one'
        obtain rfl := List.singleton_inj.mp one'
        have := pfcOf_withCredit c' (by rw [is]; rfl)
        rw [uncontrolled which] at this
        cases this
      · exact old.rests same
  have complete : Completes r.image (ports (HostArm.finishing r.HPCC)) h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Monitored net ⟨id, .switch, slot⟩ res.nextState := fun call => by
    rcases switch_ends port call with ⟨q, _, _, _, _, one, _, _, eq, _⟩ | ⟨_, same⟩
    · refine old.same (by rw [eq]) fun q' one' => ⟨q, one, fun p' is => ⟨p', ?_, fun good => good⟩⟩
      rw [eq] at one'
      obtain rfl := List.singleton_inj.mp one'
      exact is
    · exact old.rests same
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact absurd call.2.2.2.2.1 (by simp)
    · exact absurd call.host (by simp)
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact absurd call.host (by simp)
  | HostPacingTimer => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | SwitchRemoteArrival =>
    have remote : a.kind = .RemoteArrival := by obtain ⟨_, _, _, _, _, call⟩ := call; exact call.remote
    have phase : a.key.phase.val = 0 := by rw [phase, remote]; rfl
    by_cases frame : ∃ time packet header, r.values.content a.payload.val a.target.val = some (time, packet) ∧ packet.kind = .Pfc header
    · obtain ⟨time, packet, header, came, kind⟩ := frame
      obtain ⟨q, p, _, _, _, sets, _, one, which, _, _, _, spec, _, _, _, eq⟩ := commanded port phase old.2 came kind call
      refine old.same (by rw [eq]) fun q' one' => ⟨q, one, fun p1 is => ⟨p, which, fun good => ?_⟩⟩
      rw [eq] at one'
      obtain rfl := List.singleton_inj.mp one'
      obtain rfl := Option.some.inj ((pfcOf_with _ _).symm.trans is)
      exact sound_after good fun mask before outside => (spec mask before outside).1
    by_cases credit : ∃ time packet header, r.values.content a.payload.val a.target.val = some (time, packet) ∧ packet.kind = .CreditReturn header
    · obtain ⟨time, packet, header, came, kind⟩ := credit
      obtain ⟨q, c, _, _, _, _, _, _, _, one, which, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := refunded port came kind call
      refine old.same (by rw [eq]) fun q' one' => ⟨q, one, fun p1 is => ?_⟩
      rw [eq] at one'
      obtain rfl := List.singleton_inj.mp one'
      have := pfcOf_withCredit _ (by rw [is]; rfl)
      rw [uncontrolled which] at this
      cases this
    rcases kinds off input.privateState.rest with plain | plain | plain
    · obtain ⟨q, _, _, _, _, _, _, one, _, _, _, _, _, does⟩ := switch_takes port plain call
      split at does
      · obtain ⟨_, after, _, _, placed, _, _, _, eq⟩ := does
        refine old.same (by rw [eq]) fun q' one' => ⟨q, one, fun p' is => ⟨p', ?_, fun good => good⟩⟩
        rw [eq] at one'
        obtain rfl := List.singleton_inj.mp one'
        rwa [placed.pfc] at is
      · obtain ⟨_, _, _, eq⟩ := does
        exact old.same (by rw [eq]) fun q' one' => ⟨q', by rwa [eq] at one', fun p' is => ⟨p', is, fun good => good⟩⟩
    · obtain ⟨q, p, _, _, _, _, _, _, _, small, _, _, _, p', one, which, _, _, _, _, _, _, _, moved, _, does⟩ :=
        metered_takes port plain classes old.2 (fun time packet came header kind => frame ⟨time, packet, header, came, kind⟩) call
      have done : ∀ {after : image.SwitchQueueState}, res.nextState.privateState.rest.net = input.privateState.rest.net →
          res.nextState.privateState.rest.queues = [{ after with pfc := withPfc q.pfc p' }] → Monitored net ⟨id, .switch, slot⟩ res.nextState :=
        fun rest queues => old.same rest fun q' one' => ⟨q, one, fun p1 is => ⟨p, which, fun good => by
          rw [queues] at one'
          obtain rfl := List.singleton_inj.mp one'
          obtain rfl := Option.some.inj ((pfcOf_with _ _).symm.trans is)
          exact moved.sound good⟩⟩
      split at does
      · obtain ⟨_, _, _, _, _, _, _, _, eq⟩ := does; exact done (by rw [eq]) (by rw [eq])
      · obtain ⟨_, _, _, eq⟩ := does; exact done (by rw [eq]) (by rw [eq])
    · obtain ⟨q, c, _, _, _, _, _, _, _, one, which, _, _, _, _, _, _, _, does⟩ :=
        credit_takes port plain (fun time packet came header kind => credit ⟨time, packet, header, came, kind⟩) call
      split at does
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, eq⟩ := does
        refine old.same (by rw [eq]) fun q' one' => ⟨q, one, fun p1 is => ?_⟩
        rw [eq] at one'
        obtain rfl := List.singleton_inj.mp one'
        have := pfcOf_withCredit _ (by rw [is]; rfl)
        rw [uncontrolled which] at this
        cases this
      · obtain ⟨_, _, _, eq⟩ := does
        exact old.same (by rw [eq]) fun q' one' => ⟨q', by rwa [eq] at one', fun p' is => ⟨p', is, fun good => good⟩⟩

/-- The PFC state of each switch is sound in every state of a run, for any handlers whose calls at a switch are those of `bodies`. -/
theorem monitored_of {B : model.TransitionHandler → Body Rows} {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (off : r.HPCC = false) (own : r.net = im)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (sub : ∀ {h id slot a mark seq rows req} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch},
      B h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Monitored im f.node f.input := by
  subst own
  refine (run.loop.always (Monitored r.net) ?_ ?_).1
  · rintro ⟨id, role, slot⟩ mem
    cases role with
    | host => trivial
    | switch =>
      obtain ⟨w, here, queues, net⟩ := switch_at run.began mem
      refine ⟨net.trans start.image, fun q p one which => ?_⟩
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp here
      have inside' : slot < r.net.switch_states.val.length := by rw [(List.forall₂_iff_get.mp start.switches).1]; exact inside
      have copy := (List.forall₂_iff_get.mp start.switches).2 slot inside' inside
      simp only [List.get_eq_getElem, eq] at copy
      obtain ⟨_, all⟩ := copy
      rw [queues] at one
      obtain ⟨q1, single, rfl⟩ := List.map_eq_singleton_iff.mp one
      rw [single] at all
      obtain ⟨q0, _, same, none', first⟩ := List.forall₂_cons_right_iff.mp all
      cases none'
      refine checked.paused _ (List.getElem_mem inside') q0 (by rw [first]; exact List.mem_singleton_self _) p ?_
      rw [← which, same.1]
      exact (pfcOf_unrecorded _).symm
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
    obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent called pending eq
    subst parent eq
    cases role with
    | host => trivial
    | switch => exact Monitored.step off (port sync member pending) (phased sync pending) p.routed.classed (sub called) old

/-- **The PFC state of each switch is sound in every state of a run.** -/
theorem monitored {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (off : r.HPCC = false) (own : r.net = im)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Monitored im f.node f.input :=
  monitored_of p checked off own start _root_.id run

end DispatchProof.OnSpec
