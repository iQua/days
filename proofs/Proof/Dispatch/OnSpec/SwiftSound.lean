import Proof.Dispatch.OnSpec.RoceSound
import Proof.Dispatch.SwiftComplete
import Proof.Swift.Validate

/-! # What the specification of Swift asks of a sender and of a receiver, in the whole run

The theorems about a step of Swift need the sender or the receiver in a valid state (`SenderInv`, `RingInv`). The checks
of the validator (`Vetted`) give it for the first state. `SwiftMoved` lists the shipped calls that write a sender in a run
with Swift, and each of them keeps a valid Swift sender valid. The calls of the other transports refuse it. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (SenderInv RingInv senderConfigOf senderStateOf receiverConfigOf receiverStateOf)

/-- **What the validator checks of the Swift pairs** (`validate_swift_generator`), beyond `Asked`. Each sender passed the
    checks of its configuration, its state and its timers. Each receiver passed its check, against the sender of its flow. -/
structure Vetted (im : image.SimulationImage) : Prop where
  senders : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ q, g.kind = .Swift q →
    ∃ (hops : U32) (gated : Bool) (token : Option image.PacketDescriptor) (ticks : Usize) (timeouts due : U64),
      RustSwift.validate.swift.validate_sender_config q hops im.stop_time_ns = ok (.Ok ()) ∧
      RustSwift.validate.swift.validate_sender_state g q im.stop_time_ns = ok (.Ok ()) ∧
      RustSwift.validate.swift.validate_sender_timers g q gated token ticks timeouts due = ok (.Ok ())
  receivers : ∀ s ∈ im.host_states.val, ∀ r ∈ (receiversOf s).swift, ∃ h ∈ im.host_states.val, ∃ g ∈ h.generators.val,
    ∃ q, g.flow = r.flow ∧ g.kind = .Swift q ∧ ∃ (token : Option image.PacketDescriptor) (ticks head : Usize),
      (∀ d, token = some d → d ∈ im.initial_packets.val ∧ d.id = r.drain_timer_payload) ∧
      RustSwift.validate.swift.validate_receiver_state q g.bytes_emitted r im.stop_time_ns token ticks head = ok (.Ok ())

/-- **The state of a Swift sender**, as the specification has it. -/
abbrev swiftState (g : image.FlowGeneratorState) (q : image.SwiftGenerator) : SwiftSpec.SenderState :=
  senderStateOf q g.bytes_emitted g.packets_emitted g.next_emission.departure_time_ns g.next_emission.status

/-- **The sender `g` started as `g₀`**: if `g₀` is a Swift pair, `g` is this pair in a valid state, with the same
    configuration. -/
def SwiftKept (g₀ g : image.FlowGeneratorState) : Prop := ∀ q₀, g₀.kind = .Swift q₀ →
  ∃ q, g.kind = .Swift q ∧ SenderInv q ∧ g.bytes_emitted.val ≤ q.total_bytes.val ∧ senderConfigOf q = senderConfigOf q₀

/-- The checks of the validator put each Swift sender in a valid state. -/
theorem Vetted.sender {im : image.SimulationImage} (vetted : Vetted im) {s : image.HostState} (host : s ∈ im.host_states.val)
    {g : image.FlowGeneratorState} (mem : g ∈ s.generators.val) : SwiftKept g g := by
  intro q kind
  obtain ⟨_, _, _, _, _, _, config, state, timers⟩ := vetted.senders s host g mem q kind
  obtain ⟨_, inv, sent, _⟩ := SwiftProof.validate_sender_state_sound g q _ _ _ _ _ _ _ config state timers
  exact ⟨q, kind, inv, sent, rfl⟩

/-- The checks of the validator put each Swift receiver in a valid state. -/
theorem Vetted.receiver {im : image.SimulationImage} (vetted : Vetted im) {s : image.HostState} (host : s ∈ im.host_states.val)
    {r : image.SwiftReceiverState} (mem : r ∈ (receiversOf s).swift) : RingInv r := by
  obtain ⟨h, inH, g, inG, q, _, kind, _, _, _, _, state⟩ := vetted.receivers s host r mem
  obtain ⟨_, _, _, _, _, _, config, _⟩ := vetted.senders h inH g inG q kind
  obtain ⟨valid, _⟩ := SwiftProof.validate_sender_config_sound q _ _ config
  unfold SwiftSpec.validSenderConfig at valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  exact (SwiftProof.validate_receiver_state_sound q _ r _ _ _ _ ⟨valid.2.1, valid.2.2.1⟩ valid.2.2.2.1 state).2.2.1

/-- What a Swift receiver never changes: its flow, its configuration and the packet of its drain timer. -/
def setup (r : image.SwiftReceiverState) : event.FlowId × SwiftSpec.ReceiverConfig × event.PayloadId :=
  (r.flow, receiverConfigOf r, r.drain_timer_payload)

/-- **The Swift receiver `r` of a run is in a valid state**, and the image gave it its configuration. -/
def Ringed (net : image.SimulationImage) (r : image.SwiftReceiverState) : Prop :=
  RingInv r ∧ ∃ s ∈ net.host_states.val, ∃ r₀ ∈ (receiversOf s).swift, setup r = setup r₀

/-- Data does not change the configuration of the receiver. -/
theorem on_data_setup {r : image.SwiftReceiverState} {stop now size : U64} {header : image.SwiftDataHeader} :
    Sizes.Holds (swift.on_data r stop now size header) fun v => setup v.2 = setup r := by
  have one : Sizes.Holds (swift.reserve_rx_pool r stop now size) fun v => setup v.2 = setup r := by
    unfold swift.reserve_rx_pool; dsimp only; unwind; all_goals rfl
  have two : ∀ (r : image.SwiftReceiverState) psn, Sizes.Holds (swift.apply_gbn_receive r now psn size)
      fun v => setup v.2 = setup r := by
    intro r psn; unfold swift.apply_gbn_receive; unwind; all_goals rfl
  unfold swift.on_data
  unwind
  all_goals first
    | rfl
    | exact one _ ‹swift.reserve_rx_pool _ _ _ _ = ok _›
    | (have last := ‹(ite _ (ok _) (ok _) : Result image.SwiftReceiverState) = ok _›
       split at last <;> (cases same last
                          exact (two _ _ _ ‹swift.apply_gbn_receive _ _ _ _ = ok _›).trans
                            (one _ ‹swift.reserve_rx_pool _ _ _ _ = ok _›)))

/-- A drain does not change the configuration of the receiver. -/
theorem on_drain_setup {r : image.SwiftReceiverState} {stop now : U64} :
    Sizes.Holds (swift.on_drain r stop now) fun v => setup v.2 = setup r := by
  unfold swift.on_drain
  dsimp only
  unwind
  all_goals rfl

/-! ## The other transports refuse a Swift pair -/

section
variable {g g' : image.FlowGeneratorState} {q : image.SwiftGenerator}

/-- The restart after a pause frame serves only the other queue pairs. -/
theorem swift_pairless {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
    {a : Raw} {stop : U64} {pairs records o records'} (kind : g.kind = .Swift q)
    (step : scalar.pfc.resume.restart_one read a stop g pairs ctx records = ok (.Ok o, g', records')) : False := by
  have all : Sizes.Holds (scalar.pfc.resume.restart_one read a stop g pairs ctx records)
      fun res => ∀ t, res.1 = .Ok t → False := by
    unfold scalar.pfc.resume.restart_one scalar.selective.resume_one
    simp only [kind]
    unwind
    all_goals intro t eq; simp at eq
  exact all _ step _ rfl

/-- The calls for the sources refuse a Swift pair. -/
theorem swift_constantless {a : Raw} {p : image.PacketDescriptor} {next next' nodes stop : U64} {o} (kind : g.kind = .Swift q)
    (step : scalar.source.constant a.target nodes stop a p g next = ok (.Ok o, g', next')) : False := by
  have all : Sizes.Holds (scalar.source.constant a.target nodes stop a p g next) fun res => ∀ t, res.1 = .Ok t → False := by
    unfold scalar.source.constant
    simp only [kind]
    unwind
    all_goals intro t eq; simp at eq
  exact all _ step _ rfl

theorem swift_sourceless {net : image.SimulationImage} {a : Raw} {d : image.PacketDescriptor} {next sourced seq total : U64}
    {o : SourceTick.Decision} {source : scalar.TickSource} (kind : g.kind = .Swift q)
    (step : SourceSteps net a d g next sourced o g' seq total source) : False := by
  cases source with
  | Compute => exact step.elim
  | Dcqcn =>
    obtain ⟨count, t, _, step, _⟩ := step
    have all : Sizes.Holds (scalar.dcqcn.tick a.target count net.stop_time_ns false a d g next sourced none)
        fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.dcqcn.tick
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    exact all _ step _ rfl
  | Rate =>
    obtain ⟨count, t, _, step, _⟩ := step
    have all : Sizes.Holds (scalar.source.rate a.target count net.stop_time_ns a d g next sourced)
        fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.source.rate
      simp only [kind]
      unwind
      intro t eq; simp at eq
    exact all _ step _ rfl

/-- No stage of a collective starts a Swift pair. -/
theorem swift_unopened {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {now : U64} {sel stage b m port}
    (kind : g.kind = .Swift q) (step : HostArm.Starts net node flow now sel g stage b m port) : False := by
  cases step with
  | plain run _ =>
    unfold opened at run
    rw [show scalar.stage.opening g.kind stage = ok none by unfold scalar.stage.opening; rw [kind]] at run
    simp [ControlFrame.result] at run
  | window tcp _ _ => cases kind.symm.trans tcp

end

/-! ## The calls that write a sender -/

/-- **The shipped calls that write a sender in a run with Swift**, at the host with the state `k` and at the event `a`. The
    tick and the timeout of a Swift pair are among the shared ones. -/
inductive SwiftMoved (k : HostArm.Kept) (a : Raw) : image.FlowGeneratorState → image.FlowGeneratorState → Prop
  | shared {g g'} (move : Moved false k a g g') : SwiftMoved k a g g'
  /-- An ACK, a NACK or a resource NACK of Swift. -/
  | heard {said header g out} (step : SwiftReacts k.net said header g a out) : SwiftMoved k a g out.generator
  /-- A parked Swift pair starts again. -/
  | revived {g q tick q' departs status} (kind : g.kind = .Swift q)
      (step : swift.on_resume q g.next_emission.departure_time_ns g.next_emission.status k.net.stop_time_ns a.key.time_ns =
        ok (.Ok tick, q', departs, status)) :
      SwiftMoved k a g { g with
        next_emission := { g.next_emission with status := status, departure_time_ns := departs }, kind := .Swift q' }

/-- **Each listed call keeps a Swift sender valid.** -/
theorem SwiftKept.moved {k : HostArm.Kept} {a : Raw} {g₀ g g' : image.FlowGeneratorState} (move : SwiftMoved k a g g')
    (old : SwiftKept g₀ g) : SwiftKept g₀ g' := by
  intro q₀ first
  obtain ⟨q, kind, inv, sent, config⟩ := old q₀ first
  cases move with
  | heard step =>
    obtain ⟨_, _, _, _, _, _, same', inv'⟩ := step.spec 0#u64 kind inv sent
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, new⟩ := step
    refine ⟨_, by rw [new], inv', ?_, same'.trans config⟩
    have total : _ = _ := congrArg SwiftSpec.SenderConfig.totalBytes same'
    simp only [senderConfigOf] at total
    rw [total, new]; exact sent
  | revived kind' step =>
    cases kind.symm.trans kind'
    obtain ⟨_, same', inv'⟩ := revived_spec 0#u64 0#u64 inv step
    refine ⟨_, rfl, inv', ?_, same'.trans config⟩
    have total : _ = _ := congrArg SwiftSpec.SenderConfig.totalBytes same'
    simp only [senderConfigOf] at total
    rw [total]; exact sent
  | shared move =>
  cases move with
  | tallied one => exact ⟨q, kind, inv, sent, config⟩
  | pairTimeout own step =>
    rcases step with ⟨_, _, kind', _⟩ | ⟨_, _, _, kind', _⟩ | ⟨_, kind', _⟩ | step
    · cases kind.symm.trans kind'
    · cases kind.symm.trans kind'
    · cases kind.symm.trans kind'
    obtain ⟨q', _, _, kind', _, _, same', _, _, _, inv'⟩ := swiftQp_refines step kind inv
    refine ⟨q', kind', inv', ?_, same'.trans config⟩
    have total : _ = _ := congrArg SwiftSpec.SenderConfig.totalBytes same'
    simp only [senderConfigOf] at total
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := step
    rw [total]; exact sent
  | pairTick here own which size step =>
    rw [transport_swift kind, tick_swift] at step
    obtain ⟨⟨_, _, _, _, _, _⟩, step, done⟩ := bound step
    cases same done
    obtain ⟨_, q', _, _, kind', _, same', _, _, _, _, inv'⟩ := swift_tick_spec kind inv step
    refine ⟨q', kind', inv', ?_, same'.trans config⟩
    obtain ⟨q1, _, _, _, kind1, _, _, pace, _⟩ := PairTick.swift_ticked step
    cases kind.symm.trans kind1
    have total : _ = _ := congrArg SwiftSpec.SenderConfig.totalBytes same'
    simp only [senderConfigOf] at total
    rw [total]
    exact (PairTick.swift_pace_counts pace).2.1.within sent
  | @ends message _ _ _ _ _ _ staged step =>
    cases message with
    | true => unfold StageEnds scalar.stage.notify at step; simp [kind] at step
    | false => obtain ⟨_, _, rfl, _⟩ := step; exact ⟨q, kind, inv, sent, config⟩
  | start staged step => exact (swift_unopened kind step).elim
  | restart step => exact (swift_pairless kind step).elim
  | constant count step => exact (swift_constantless kind step).elim
  | source step => exact (swift_sourceless kind step).elim
  | cnp step => obtain ⟨_, other⟩ := noticed step; cases kind.symm.trans other
  | tcpAck route step => unfold scalar.tcp.feedback at step; simp [kind] at step
  | tcpSend step => unfold scalar.tcp.prepare at step; simp [kind] at step
  | tcpFirst step => unfold scalar.tcp.initial at step; simp [kind] at step
  | tcpExpire step => unfold scalar.tcp.timeout at step; simp [kind] at step
  | roceAck what step => obtain ⟨_, _, _, _, _, kind', _⟩ := step; cases kind.symm.trans kind'
  | selectiveAck own step =>
    obtain ⟨_, _, _, _, _, _, _, _, kind', _⟩ := step
    cases kind.symm.trans kind'
  | hpccAck on step => cases on

end DispatchProof.OnSpec
