import Proof.Dispatch.OnSpec.RoceAck
import Proof.Dispatch.OnSpec.StageCalls

/-! # Go-back-N and DCQCN senders at a host with stages

`staged_roce_ack` is the step of an acknowledgment or a NACK in a run with stages: the one of `RoceAck`, and then the last
acknowledgment of a flow counts at the stages that list it, and those that are ready start.

The other events of these senders count for no stage. `roce_timeout`, `roce_tick`, `dcqcn_tick` and `dcqcn_cnp` need only `Senders`, and
`Sided.senders` gives it with stages too. The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {net : image.SimulationImage} {s₀ : image.HostState} {id slot : Nat} {input : RoleState Rows .host} {a : Raw} {mark : Bool} {seq : Nat}

/-- **The senders of a host with stages are good**, those of a stage that has not started too. -/
theorem Sided.senders (old : Sided net s₀ input.privateState.rest) (first : net.host_states.val[slot]? = some s₀) :
    Senders net ⟨id, .host, slot⟩ input := by
  intro s first'
  cases first.symm.trans first'
  exact old.1.sound

/-- **The acknowledgment ends the flow**: the window reaches the last byte, and it was not there before. -/
def Ends (r r' : image.RoceGenerator) : Prop :=
  r.snd_una.val < r.pacer.total_bytes.val ∧ r.pacer.total_bytes.val ≤ r'.snd_una.val

/-- The shipped code decides it the same way. -/
theorem Good.ends {stop : U64} {cls : U8} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool}
    {pfc : Option image.HostPfcState} {position : Usize} {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {out : Reaction} (good : Good g r) (kind : g.kind = .Roce r)
    (run : Reacts a.target stop cls packet header nack pfc position g a out) : out.ended ≠ none ↔ Ends r out.sender := by
  obtain ⟨r', g1, g2, una, answer, kind', count, react, _, _, ended⟩ := run
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  have noted := RoceProof.note_refines g a.target
  split at noted
  case isFalse => rw [noted] at count; simp at count
  rename_i room
  obtain ⟨m, noted, _⟩ := noted
  have eq := same (count.symm.trans noted)
  simp only [Prod.mk.injEq, true_and] at eq
  subst eq
  have good' : Good (RoceProof.note g m) r := ⟨good.ready, ⟨good.sequence.mtu, good.sequence.una, good.sequence.high, good.sequence.total,
    good.sequence.count⟩, good.floor, good.period⟩
  obtain ⟨bound, fits⟩ := accepted react good'
  obtain ⟨n, _, _, _, _, _, _, _, _, count', _, _, _, react', _, _, _, response⟩ :=
    RoceProof.host_feedback_refines g r packet header nack a stop false good.ready good.floor good.ready.maximum
      (good.sequence.una.trans good.sequence.high) bound room fits
  obtain eq : RoceProof.note g m = RoceProof.note g n := by simpa using noted.symm.trans count'
  rw [eq] at react
  have eq := same (react.symm.trans react')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨⟨_, _, rfl⟩, _, rfl⟩ := eq
  have total : out.sender.pacer.total_bytes.val = r.pacer.total_bytes.val :=
    congrArg LeanGuard.Days.Roce.SenderConfig.totalBytes response.config
  rw [ended]
  unfold pairEnded Ends
  rw [total]
  split <;> simp_all

/-- **An acknowledgment or a NACK at a Go-back-N sender of a host with stages.** `AckedOnSpec` is the step of the sender. If the
    acknowledgment ends the flow, the end counts at each stage of the host that lists it, and the stages that are ready start. `c.index` is the
    look-up table of the stages, as in `RoceData`. -/
def StagedRoceAck (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ (packet : image.PacketDescriptor) (header : image.RoceAckHeader) (nack : Bool) (cls : U8) (position : Usize)
    (g : image.FlowGeneratorState) (r : image.RoceGenerator) (out : Reaction) (first : Plan HostArm.Kept),
    Brings content a packet ∧ Says packet.kind header nack ∧ input.privateState.rest.state.generators.val[position.val]? = some g ∧
    g.flow = packet.flow ∧ g.kind = .Roce r ∧ Bare input.privateState.rest.state.roce_selective g.flow ∧
    scalar.image_flow_priority net packet.flow = ok (.Ok cls) ∧
    AckedOnSpec net.stop_time_ns cls header nack input.privateState.rest.state.pfc position g r a out ∧
    first = { rest := { input.privateState.rest with state := { input.privateState.rest.state with
                generators := input.privateState.rest.state.generators.set position out.generator, pfc := out.pfc } }
              wake := input.privateState.wake, waiting := input.privateState.waiting, join := ⟨false, [], [], [], input.serviceQueue⟩
              ops := asks a.target out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns, ends := some .Feedback } ∧
    (¬Ends r out.sender ∧ Follows input a mark seq first res (out.timers.superseded_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩) ∨
      Ends r out.sender ∧ ∃ (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun), input.privateState.rest.index = some i ∧
        Feeds net a.target a.key.time_ns input.privateState.rest.state.roce_selective (·.local) packet.flow .completed
          (tablesOf (boardAfter input first i)) ms (tablesOf c) ∧
        Follows input a mark seq (withStarts first i c ms) res (out.timers.superseded_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩))

/-- **Each acknowledgment and each NACK at a Go-back-N sender is a step of the specification**, with or without stages. -/
theorem staged_roce_ack {content : Nat → Nat → Option Content} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}
    {res : TransitionResult Rows .host} (one : OneSender net) (joined : Joined net) (separate : Edges.Separate net)
    (now : OccursAt net slot input.privateState.rest) (first' : net.host_states.val[slot]? = some s₀)
    (told : Told net content a) (all : Sided net s₀ input.privateState.rest)
    (does : roceReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) : StagedRoceAck net content a mark seq input res := by
  obtain ⟨packet, header, nack, cls, position, i, g, out, c, ms, first, brought, spoken, index, finds, at', class', step, made, starts,
    rfl, rfl⟩ := does
  have own := now.occurs.image
  have flow : g.flow = packet.flow := now.occurs.named index finds at'
  have plain := told.cumulative separate brought (n := header.acknowledgment.val)
    (by rw [spoken]; cases nack <;> rfl) (by unfold edgeOf; rw [spoken]; cases nack <;> rfl)
  have ⟨r, _, _, _, _, kind, _⟩ := step
  have good := all.good now first' (List.mem_of_getElem? at') r kind (flow ▸ now.bare _ plain)
  obtain ⟨spec, kind', flow', _⟩ := good.reacts kind step
  have ends := good.ends kind step
  rw [own] at spec class' starts
  refine ⟨packet, header, nack, cls, position, g, r, out, first, brought, spoken, at', flow, kind, flow ▸ now.bare _ plain, class', spec, made, ?_⟩
  rcases follows_feeds now one joined index finds at' flow' (fun t is => by cases kind'.symm.trans is) (by rw [made]) all.2 (by rw [made]) starts
    with ⟨none', rfl, rfl⟩ | ⟨some', feeds⟩
  · refine .inl ⟨fun e => ends.mpr e none', ?_⟩
    rw [show withStarts first i (boardAfter input first i) [] = first by subst made; exact withStarts_quiet index rfl] at follows
    exact follows
  · exact .inr ⟨ends.mp some', i, c, ms, index, feeds, follows⟩

end DispatchProof.OnSpec
