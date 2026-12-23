import Proof.Dispatch.OnSpec.StageSourceIds
import Proof.Dispatch.OnSpec.StageSwiftRun

/-! # The constant sources of a run with Swift

A Swift step writes only Swift senders and receivers, and sends no packet to its own host. So each constant source stays where its specification
says, and no packet that arrives at its source is the one of a stage, as in a run without Swift (`swift_sourcing`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Start (SwiftApproved Driven)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {slot id : Nat} {a : Raw} {input : RoleState Rows .host} {h : model.TransitionHandler}
  {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host} {s₀ : image.HostState}

/-- **Each step of a host in a run with Swift keeps its constant sources to their specification**, with stages. -/
theorem Steadies.swift (hpcc : r.HPCC = false) (check : ConstantsAll r.net) (one : OneSender r.net) (joined : Joined r.net)
    (all : Controlled r.net) (staffed : Staffed r.net) (now : OccursAt r.net slot input.privateState.rest)
    (first : r.net.host_states.val[slot]? = some s₀) (within : Within input.privateState.rest.state.stages.val)
    (sized : a.kind = .PacketArrival → ∀ packet, Brings r.values.content a packet →
      kindOf packet.kind = .data ∧ (Given r.net (factsOf packet) ∨ Edges.Fits r.net (factsOf packet)))
    (noticed : a.kind = .PacingTimer → Deferred (r.image.packetIdentity a.payload.val).kind → ∀ u, r.values.timed a.payload.val = some u →
      u.2.kind = .StageNotify → Edges.Noticed r.net u.2.flow)
    (branch : handler h = (.host, EventProof.kind a.kind)) (call : SwiftCall r h id slot a mark input seq rows req res)
    (old : Steadies r.net.stop_time_ns s₀ input.privateState.rest.state.generators.val) :
    Steadies r.net.stop_time_ns s₀ res.nextState.privateState.rest.state.generators.val := by
  cases call with
  | common call _ _ => exact Steadies.step check one joined all staffed now first within sized noticed branch call old
  | sends call =>
    obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact old
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; exact old
  | data _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does
    exact old
  | feedback _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    obtain ⟨_, _, _, _, _, _, kind, _⟩ := step
    change Steadies _ _ (alloc.vec.Vec.set _ _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    exact old.set at' fun _ g₀ steady c is => by cases (steady c is).1.symm.trans kind
  | reopens remote does follows =>
    rw [follows.rest]
    obtain ⟨packet, plan, gens, ticks, _, base, opens, rfl⟩ := does
    exact (old.replies now one joined all first within remote base).path (reopens_swift opens)
      fun move g₀ steady c is => by obtain ⟨⟨q, kind⟩, _⟩ := move; cases (steady c is).1.symm.trans kind
  | drain _ _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    exact old
  | alarm kind _ _ does follows =>
    rw [follows.rest]
    exact old.expires (by simp [kind]) (by simp [kind]) does

/-- **One step of a host in a run with Swift for the packets of its constant sources and stages**, if it is no arrival at the source. -/
theorem Advances.swift {C : Nat → Prop} (now : OccursAt r.net slot input.privateState.rest)
    (one : OneSender r.net) (joined : Joined r.net) (all : Controlled r.net) (staffed : Staffed r.net)
    (within : Within input.privateState.rest.state.stages.val) (branch : handler h = (.host, EventProof.kind a.kind)) (other : a.kind ≠ .PacketArrival)
    (call : SwiftCall r h id slot a mark input seq rows req res) :
    Advances C a.target.val r.net.nodes.val.length input.privateState.rest.state.generators.val input.privateState.rest.state.next_payload_seq
      res.nextState.privateState.rest.state.generators.val res.nextState.privateState.rest.state.next_payload_seq ∧
    ∀ c ∈ res.children, c.kind ≠ .packetArrival := by
  have planned : ∀ {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}, Renumbered C r.net input a plan →
      Follows input a mark seq plan res timer → _ := fun {plan _} R follows => by
    refine (⟨by rw [follows.rest]; exact R.senders, fun c mem is => ?_⟩ : Advances C a.target.val r.net.nodes.val.length
      input.privateState.rest.state.generators.val input.privateState.rest.state.next_payload_seq
      res.nextState.privateState.rest.state.generators.val res.nextState.privateState.rest.state.next_payload_seq ∧ ∀ c ∈ res.children, c.kind ≠ .packetArrival)
    rw [follows.sends] at mem
    obtain ⟨o, inside, kind, _⟩ := emitted mem
    exact R.quiet o inside (kind_arrival (kind.symm.trans is))
  have drains : ∀ {node token due}, ∀ o ∈ drainOps node token due, o.kind ≠ .PacketArrival := by
    intro node token due o mem
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem); simp
  cases call with
  | common call _ _ => exact Advances.step now one joined all staffed within branch other call
  | sends call =>
    obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact ⟨.counter le_rfl, fun c mem => nomatch mem⟩
    · obtain ⟨s, d, arr, next, leaves, first, _, rfl⟩ := pick
      refine ⟨.counter le_rfl, fun c mem is => ?_⟩
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp inside with ahead | pair
      · have := (first x (Option.mem_toList.mp ahead)).kind
        rw [is] at this; cases this
      · simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at pair
        rcases pair with rfl | rfl <;> cases is
  | data _ does follows =>
    obtain ⟨_, _, _, _, _, _, _, _, out, _, _, _, _, _, _, _, _, _, _, _, step, rfl, _⟩ := does
    refine planned ⟨.counter ?_, fun o mem => (List.mem_append.mp mem).elim (wakes_quiet o) (drains o)⟩ follows
    have made := (swift_received step).2.2
    cases reply : out.reply with
    | none => rw [reply] at made; exact (congrArg UScalar.val made).ge
    | some f => rw [reply] at made; exact made.2.1 ▸ Nat.le_succ _
  | feedback _ does follows =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    obtain ⟨_, _, _, _, _, _, kind, _⟩ := step
    refine planned ⟨?_, asks_quiet⟩ follows
    change Advances _ _ _ _ _ (alloc.vec.Vec.set _ _ _).val _
    rw [alloc.vec.Vec.set_val_eq]
    exact .set at' le_rfl fun c is => by cases is.symm.trans kind
  | reopens remote does follows =>
    obtain ⟨packet, first, gens, ticks, _, base, opens, eq⟩ := does
    have R := Renumbered.replies (C := C) now one joined all within remote base
    refine planned ⟨?_, fun o mem => ?_⟩ follows
    · rw [eq]
      exact R.senders.trans (.path (reopens_swift opens) le_rfl fun move c is => by obtain ⟨⟨q, kind⟩, _⟩ := move; cases is.symm.trans kind)
    · rw [eq] at mem
      exact (List.mem_append.mp mem).elim (R.quiet o) (restart_quiet o)
  | drain _ _ does follows =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := does
    exact planned ⟨.counter le_rfl, drains⟩ follows
  | alarm kind _ _ does follows => exact planned (Renumbered.expires (by simp [kind]) (by simp [kind]) does) follows

/-- **The calls of a run with Swift** keep the constant sources. -/
theorem swift_source_calls (hpcc : r.HPCC = false) : SourceCalls r (swiftBodies r) where
  steady := fun check one joined all staffed now first within sized noticed branch call =>
    Steadies.swift hpcc check one joined all staffed now first within sized noticed branch (swift_call hpcc call)
  advances := fun now one joined all staffed within branch other call => Advances.swift now one joined all staffed within branch other (swift_call hpcc call)
  arrives := id
  owner := by
    intro h n a mark input seq rows req res call
    cases h with
    | HostTxReady => obtain ⟨_, _, _, _, owner, _⟩ := call; exact owner
    | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact call.owner
    | HostPacingTimer => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact call.owner
    | HostRetransmissionTimeout =>
      rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
      · exact call.2.1
      · exact call.owner
    | HostPacketArrival => exact owned (h := .HostPacketArrival) call
    | HostTxComplete => exact owned (h := .HostTxComplete) call
    | SwitchTxReady => exact owned (h := .SwitchTxReady) call
    | SwitchTxComplete => exact owned (h := .SwitchTxComplete) call
    | SwitchRemoteArrival => exact owned (h := .SwitchRemoteArrival) call
  home := by
    intro h n a mark input seq rows req res role call c mem is
    have joined : ∀ {from' to' q busy marks j}, Model.Joins r.image n a mark from' to' q busy marks j rows → res.children = rows.map Recorded.wire →
        ∀ c ∈ res.children, c.kind = .packetArrival → c.target = a.target.val := by
      intro _ _ _ _ _ j joins sent c mem is
      rw [sent] at mem
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
      rcases joins.children x inside with ⟨home, _⟩ | leaves
      · exact congrArg UScalar.val home
      · change EventProof.kind x.event.kind = _ at is
        rw [leaves.kind] at is; cases is
    cases h with
    | HostTxReady =>
      obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
      split at pick
      · obtain ⟨_, rfl⟩ := pick; cases mem
      · obtain ⟨s, d, arr, next, leaves, first, _, rfl⟩ := pick
        obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
        rcases List.mem_append.mp inside with ahead | pair
        · have := (first x (Option.mem_toList.mp ahead)).kind
          rw [is] at this; cases this
        · simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at pair
          rcases pair with rfl | rfl <;> cases is
    | HostPacingTimer =>
      obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
      exact joined call.joins (by rw [call.result, call.wires]; rfl) c mem is
    | HostRemoteArrival =>
      obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
      exact joined call.joins (by rw [call.result, call.wires]; rfl) c mem is
    | HostRetransmissionTimeout =>
      rcases call with ⟨_, call⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
      · rcases (call.children c mem).1 with k | k <;> cases k.symm.trans is
      · exact joined call.joins (by rw [call.result, call.wires]; rfl) c mem is
    | HostPacketArrival => exact homeward (h := .HostPacketArrival) role call c mem is
    | HostTxComplete => exact homeward (h := .HostTxComplete) role call c mem is
    | SwitchTxReady => exact homeward (h := .SwitchTxReady) role call c mem is
    | SwitchTxComplete => exact homeward (h := .SwitchTxComplete) role call c mem is
    | SwitchRemoteArrival => exact homeward (h := .SwitchRemoteArrival) role call c mem is

/-- **Each step of a shipped run with Swift has what the row of constant sources needs**, with or without stages. -/
theorem swift_sourcing [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides}
    {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)} (p : SwiftApproved im) (recovery : Recovery im)
    (stages : Startable im) (check : ConstantsAll im) (silent : Silent im) (apart : PacketsApart im) {mode : scalar.ObservationMode}
    (start : Start.Starts im mode x) {t : DispatchProof.Tables d (Start.first false false c d sides im x log).setting.image}
    (o : Driven (Start.first false false c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)} (init : InitialMachine (Start.first false false c d sides im x log).setting.image before)
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Sourcing im f.node f.input f.parent :=
  have machine := Start.Passed.machine (l := Start.first false false c d sides im x log) (p.toScreened.passed start o) start (p.toScreened.decoding start o)
  sourcing_run (swift_source_calls rfl) p.toPassed p.bound stages rfl check silent apart rfl rfl machine.ids Start.Launch.listed rfl
    (swift_sided p recovery stages start o run) start run init

end DispatchProof.OnSpec
