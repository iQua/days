import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.OnSpec.SwiftCalls

/-! # Hosts with stages in a run with Swift

A Swift sender belongs to no stage that waits: a stage starts RoCE, HPCC and TCP senders and timers, and the pairs that sleep (`Sleeps`) are
RoCE or HPCC pairs. So a Swift step writes no pair that sleeps, and it puts only the answer of a Swift receiver into the queue of the host. The other
steps are those of a run without Swift. `swift_walks` says this for all calls, and `resting` then holds for a run with Swift too.
`StageSwiftWitness` has a compiled image with stages and a Swift sender. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {net : image.SimulationImage} {slot : Nat} {s₀ : image.HostState} {a : Raw}
  {input : RoleState Rows .host}

/-- A Swift sender. -/
def Swiftly (g : image.FlowGeneratorState) : Prop := ∃ q, g.kind = .Swift q

theorem Swiftly.unpaired {g : image.FlowGeneratorState} (swift : Swiftly g) : Unpaired g := by
  obtain ⟨q, kind⟩ := swift; intro r is; cases kind.symm.trans is

theorem Swiftly.sourceless {g : image.FlowGeneratorState} (swift : Swiftly g) : ¬QueuePair g := by
  obtain ⟨q, kind⟩ := swift; rintro (⟨_, is⟩ | ⟨_, is⟩) <;> cases kind.symm.trans is

/-- `Sound` says nothing of a Swift sender. -/
theorem Sound.swift {g₀ g g' : image.FlowGeneratorState} (sound : Sound net s₀ g₀ g) (swift : Swiftly g) : Sound net s₀ g₀ g' := by
  obtain ⟨q, is⟩ := swift
  refine ⟨fun r₀ kind₀ bare => ?_, fun d₀ kind₀ => ?_, fun q₀ kind₀ => ?_⟩
  · obtain ⟨_, kind, _⟩ := sound.pair r₀ kind₀ bare; cases is.symm.trans kind
  · obtain ⟨_, kind, _⟩ := sound.source d₀ kind₀; cases is.symm.trans kind
  · obtain ⟨_, kind, _⟩ := sound.window q₀ kind₀; cases is.symm.trans kind

theorem Path.weaker {R S : image.FlowGeneratorState → image.FlowGeneratorState → Prop} (less : ∀ {g g'}, R g g' → S g g')
    {l l' : List image.FlowGeneratorState} (path : Path R l l') : Path S l l' :=
  List.Forall₂.imp (fun _ _ all => by
    induction all with
    | refl => exact .refl
    | tail _ last ih => exact ih.tail (less last)) path

/-- A step that writes only Swift senders. -/
theorem Keeps'.swift {k k' : HostArm.Kept} (old : Sided net s₀ k)
    (path : Path (fun g g' => Swiftly g ∧ Swiftly g') k.state.generators.val k'.state.generators.val) (stages : k'.state.stages = k.state.stages)
    (link : k'.state.pfc = k.state.pfc) (records : k'.state.roce_selective = k.state.roce_selective) : Keeps' net s₀ k k' :=
  .moves old (link ▸ old.1.others (Path.weaker (fun two => ⟨two.1.sourceless, fun _ sound => sound.swift two.1⟩) path))
    stages (old.3.moves k' (Path.weaker (fun two => .none two.2.unpaired) path) records fun off => absurd off (by simp))

/-- The restarts after a pause frame or a credit return write only Swift senders. -/
theorem revives_swift {test : Test} {now stop : U64} {places l l' ticks} (all : Revives test now stop places l l' ticks) :
    Path (fun g g' => Swiftly g ∧ Swiftly g') l l' := by
  induction all with
  | done => exact .refl _
  | stays _ _ _ ih => exact ih
  | restarts here kind _ _ _ _ ih => exact (Path.set here ⟨⟨_, kind⟩, _, rfl⟩).trans ih

theorem reopens_swift {kind : image.PacketKind} {before k : HostArm.Kept} {now : U64} {left ticks} (opens : Reopens kind before k now left ticks) :
    Path (fun g g' => Swiftly g ∧ Swiftly g') k.state.generators.val left := by
  unfold Reopens at opens
  split at opens
  · split at opens
    exacts [revives_swift opens, opens.1 ▸ .refl _]
  · split at opens
    exacts [revives_swift opens, opens.1 ▸ .refl _]
  · exact opens.elim

section
variable {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}

/-- **A packet that a step of a Swift run sends on is from the queue of the LP**, if it is data or feedback. -/
theorem swift_sent_on {n : NodeDescriptor} {input : RoleState Rows n.kind} {res : TransitionResult Rows n.kind}
    (call : swiftBodies r h h n a mark input seq rows req res) : FromQueue r input res := by
  cases h with
  | HostTxReady => exact .serves call
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    exact .joins call.joins (by rw [call.result, call.wires]; rfl)
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    exact .joins call.joins (by rw [call.result, call.wires]; rfl)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · intro c mem remote
      rcases (call.children c mem).1 with k | k <;> cases k.symm.trans remote
    · exact .joins call.joins (by rw [call.result, call.wires]; rfl)
  | HostPacketArrival => exact sent_on (h := .HostPacketArrival) call
  | HostTxComplete => exact sent_on (h := .HostTxComplete) call
  | SwitchTxReady => exact sent_on (h := .SwitchTxReady) call
  | SwitchTxComplete => exact sent_on (h := .SwitchTxComplete) call
  | SwitchRemoteArrival => exact sent_on (h := .SwitchRemoteArrival) call

variable {res : TransitionResult Rows .host} {W : event.FlowId → Prop}

/-- **Each step of a Swift run keeps the state of a host with stages.** -/
theorem SwiftCall.keeps (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net) (joined : Joined r.net) (all : Controlled r.net)
    (staffed : Staffed r.net) (separate : Edges.Separate r.net) (first : r.net.host_states.val[slot]? = some s₀)
    (time : a.key.time_ns.val ≤ r.net.stop_time_ns.val) (call : SwiftCall r h id slot a mark input seq rows req res)
    (branch : a.kind = .RemoteArrival → h = .HostRemoteArrival)
    (told : h = .HostRemoteArrival → Told r.net r.values.content a) (quiet : h = .HostRemoteArrival → Unheard s₀ r.values.content a input.privateState.rest)
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f) (old : Sided r.net s₀ input.privateState.rest) :
    Keeps' r.net s₀ input.privateState.rest res.nextState.privateState.rest := by
  cases call with
  | common call _ _ => exact SendSide.step rfl now one joined all staffed separate first time call told quiet flowed old
  | sends call =>
    obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact .quiet old rfl rfl rfl rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick
      refine .moves old (old.1.linked fun l' is => ?_) rfl (old.3.moves _ (.refl _) rfl fun off => absurd off (by simp))
      obtain ⟨l, was, rfl⟩ := Option.map_eq_some_iff.mp (show Option.map _ p.rest.state.pfc = some l' from is)
      exact ⟨l, was, _root_.id, fun w mem i held => ⟨w, mem, held⟩⟩
  | data _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does
    exact .quiet old rfl rfl rfl rfl
  | feedback _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    obtain ⟨q, _, _, _, _, _, kind, _, _, _, _, made⟩ := step
    exact .swift old (Path.at at' ⟨⟨q, kind⟩, _, by rw [made]⟩) rfl rfl rfl
  | reopens remote does follows =>
    rw [follows.rest]
    obtain ⟨packet, first', gens, ticks, _, base, opens, rfl⟩ := does
    have mid := SendSide.replies now one joined all (told (branch remote)) separate first time (quiet (branch remote)) old base
    have last := Keeps'.swift (k' := { first'.rest with state := { first'.rest.state with generators := gens } }) mid.sided
      (reopens_swift opens) rfl rfl rfl
    exact ⟨last.sided, fun i => mid.fewer i ∘ last.fewer i⟩
  | drain _ _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    exact .quiet old rfl rfl rfl rfl
  | alarm _ _ _ does follows =>
    rw [follows.rest]
    exact Keeps'.expires now first time old does

/-- **Each step of a Swift run puts no packet of a pair that sleeps into the queue.** -/
theorem swift_adds (hpcc : r.HPCC = false) (now : OccursAt r.net slot input.privateState.rest) (one : OneSender r.net) (joined : Joined r.net)
    (all : Controlled r.net) (staffed : Staffed r.net) (first : r.net.host_states.val[slot]? = some s₀)
    (call : swiftBodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Sided r.net s₀ input.privateState.rest) (awake : Awake W s₀ input.privateState.rest) (covers : Seated input.privateState.rest)
    (came : h = .HostRemoteArrival → ∀ packet, Brings r.values.content a packet → Carrying (kindOf packet.kind) → ¬W packet.flow)
    (home : h = .HostPacketArrival → ∀ t d, r.brings a = some (t, d) → W d.flow →
      ∃ (i : Nat) (g : image.FlowGeneratorState), input.privateState.rest.state.generators.val[i]? = some g ∧
        Sleeps s₀ input.privateState.rest.state.stages.val i ∧ g.flow = d.flow)
    (tame : Tame W input.privateState.waiting) :
    Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting := by
  have shared : ∀ {h}, bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res → (h = .HostRemoteArrival → False) →
      (h = .HostPacketArrival → False) → Adds W input.privateState.rest res.nextState.privateState.rest res.nextState.privateState.waiting :=
    fun call no no' => Adds.step now one joined all staffed first call old awake covers (fun is => (no is).elim) (fun is => (no' is).elim) tame
  cases h with
  | HostTxReady =>
    obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact ⟨tame, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick
      exact ⟨fun t d mem => tame t d (List.mem_of_mem_eraseIdx mem), rfl⟩
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    have came := came rfl
    have base : ∀ {plan : Plan HostArm.Kept} {timer}, hostReplies false r.values.content r.values.carried .host input a plan timer →
        Adds W input.privateState.rest plan.rest plan.waiting := Adds.replies now one joined all old awake came tame
    obtain ⟨packet, brought, does⟩ := call.does
    cases kind : packet.kind <;> rw [kind] at does <;> first
      | (obtain ⟨p, _, _, _, _, _, _, _, out, _, _, _, _, brings, is, _, _, _, _, _, run, rfl, _⟩ := does
         refine ⟨Tame.line tame fun d mem _ => ?_, rfl⟩
         have answer := (swift_received run).2.2
         rw [Option.mem_toList] at mem
         cases reply : out.reply with
         | none => simp [reply] at mem
         | some f =>
           rw [reply] at answer mem
           obtain rfl : f = d := by simpa using mem
           rw [answer.2.2.2.2.1]
           exact came p brings (.inl (by rw [is]; rfl)))
      | (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact ⟨tame, rfl⟩)
      | (obtain ⟨_, first', gens, ticks, _, does, _, rfl⟩ := does
         have := base does
         exact ⟨this.tame, this.table⟩)
      | exact base does
  | HostRetransmissionTimeout =>
    rcases call with ⟨⟨ticks, _⟩, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · exact shared (h := .HostRetransmissionTimeout) (.inl ⟨ticks, call⟩) (by simp) (by simp)
    · rw [call.result]; exact Adds.expires (awake.tcps old) tame call.does
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, from', to', plan, call⟩ := call
    obtain ⟨own, b, m, does, rfl⟩ := call.does
    cases does with
    | sender does =>
      exact shared (h := .HostPacingTimer) ⟨p, q, busy, marks, from', to', _, { call with does := ⟨own, b, m, by rw [hpcc]; exact does, rfl⟩ }⟩
        (by simp) (by simp)
    | drain token named silent does =>
      rw [call.result]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
      exact ⟨tame, rfl⟩
  | HostPacketArrival => exact Adds.step (h := .HostPacketArrival) now one joined all staffed first call old awake covers came home tame
  | HostTxComplete => exact Adds.step (h := .HostTxComplete) now one joined all staffed first call old awake covers came home tame
  | SwitchTxReady => exact Adds.step (h := .SwitchTxReady) now one joined all staffed first call old awake covers came home tame
  | SwitchTxComplete => exact Adds.step (h := .SwitchTxComplete) now one joined all staffed first call old awake covers came home tame
  | SwitchRemoteArrival => exact Adds.step (h := .SwitchRemoteArrival) now one joined all staffed first call old awake covers came home tame

/-- A call at a switch is one of a run without Swift. -/
theorem swift_at_switch {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    (call : swiftBodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res := by
  cases h with
  | HostTxReady => obtain ⟨_, _, _, _, _, _, at', _⟩ := call; exact absurd (congrArg Prod.fst at') (by simp [handler])
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact absurd call.2.2.2.2.1 (by simp)
    · exact absurd call.host (by simp)
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact absurd call.host (by simp)
  | HostPacingTimer => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | _ => exact call

/-- **The calls of a run with Swift.** -/
theorem swift_walks (hpcc : r.HPCC = false) : Walks r (swiftBodies r) where
  sends := swift_sent_on
  joins := by
    intro h n a mark input seq rows req res switch call
    obtain ⟨id, role, slot⟩ := n
    obtain rfl : role = .switch := switch
    exact switch_joins rfl (swift_at_switch call)
  owner := fun call => by obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact call.owner
  keeps := by
    intro h id slot a mark input seq rows req res s₀ now one joined all staffed separate first time branch call told quiet flowed old
    exact SwiftCall.keeps now one joined all staffed separate first time (swift_call hpcc call) (fun remote => by
        rw [remote] at branch; revert branch; cases h <;> simp [handler, EventProof.kind]) told quiet flowed old
  adds := fun now one joined all staffed first call old awake covers came home tame =>
    swift_adds hpcc now one joined all staffed first call old awake covers came home tame

end

end DispatchProof.OnSpec
