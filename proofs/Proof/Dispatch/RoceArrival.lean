import Proof.Dispatch.HostAnswer
import Proof.Dispatch.HostArm
import Proof.Dispatch.PacketEnd
import Proof.Dispatch.RoceFeedback

/-! # The arrival of RoCE feedback, as a case of `host_remote_arrival`

`HandlesCase` is `HandlesAt` for the calls whose packet is of one kind. The arm is proved
one kind at a time, because no run brings only one kind of packet to its hosts.
`roce_feedback` is the case of a Go-back-N ACK or NACK. -/

namespace DispatchProof

open Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {A X Y : Type} {S : StateFamily} {d : Driver A X Y} {v : View S X}

/-- `HandlesAt` for the calls that meet `case`. -/
def HandlesCase (buf : TimerBuffer d v) (image : SimulationImage S) (body : Body S)
    (marks : Mark) (arm : model.TransitionHandler) (case : X → Raw → Prop) : Prop :=
  ∀ {x shown before n h a old children slot}, h = arm → case x a →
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
    {marks : Mark} {arm : model.TransitionHandler} {ι : Type} {case : ι → X → Raw → Prop}
    (each : ∀ i, HandlesCase buf image body marks arm (case i))
    (all : ∀ {x n a old y out}, d.ops.dispatch_into x n arm a old = Aeneas.Std.Result.ok (.Ok (), y, out) →
      ∃ i, case i x a) : HandlesAt buf image body marks arm := by
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  obtain ⟨i, here⟩ := all ran
  exact each i rfl here sync wf live mem owner role call read ran

end DispatchProof

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The timers that a reaction asks for -/

/-- The emissions of `qp::timers`. -/
def asks (node : event.NodeId) (token : event.PayloadId) (tick deadline : Option U64) :
    List scalar.ChildEmission :=
  (tick.map fun t => (⟨node, .PacingTimer, token, t⟩ : scalar.ChildEmission)).toList ++
    (deadline.map fun t => (⟨node, .RetransmissionTimeout, token, t⟩ : scalar.ChildEmission)).toList

/-- A timer of this host that carries `token`. -/
def Rings (a : Raw) (token : event.PayloadId) (row : Recorded) : Prop :=
  row.event.target = a.target ∧ row.marked = false ∧
    (row.event.kind = .PacingTimer ∨ row.event.kind = .RetransmissionTimeout) ∧ row.event.payload = token

private theorem one {a : Raw} {k : event.EventKind} {token : event.PayloadId} {t seq last : U64}
    {before out : Children} (timer : k = .PacingTimer ∨ k = .RetransmissionTimeout)
    (run : scalar.switch.ChildEmission.emit { target := a.target, kind := k, payload := token, time_ns := t }
      a.target seq a before = ok (.Ok (), last, out)) :
    ∃ row : Recorded, row.wire = ⟨⟨t.val, eventPhase (kind k), a.target.val, seq.val⟩, a.target.val, kind k,
        token.val, false⟩ ∧ Rings a token row ∧ last.val = seq.val + 1 ∧
      EventProof.Wrote a row.event seq before last out := by
  obtain ⟨phase, named, wrote⟩ := emitted_one rfl run
  refine ⟨⟨⟨⟨t, phase, a.target, seq⟩, a.target, k, token⟩, none, false⟩, ?_, ⟨rfl, rfl, timer, rfl⟩,
    (wrote_spec wrote).2.1, wrote⟩
  simp only [Recorded.wire, EventProof.wire, EventProof.key]
  rw [named]

/-- **`qp::timers` on the shipped code**, for any token. -/
theorem asked {a : Raw} {token : event.PayloadId} {tick deadline : Option U64} {seq last : U64}
    {before out : Children}
    (run : scalar.qp.timers a.target a token tick deadline seq before = ok (.Ok (), last, out)) :
    ∃ rows, Batch a seq before rows last out ∧
      rows.map Recorded.wire = emits a seq.val (asks a.target token tick deadline) ∧
      ∀ row ∈ rows, Rings a token row := by
  unfold scalar.qp.timers at run
  have finish : ∀ {seq last : U64} {before out : Children},
      (match deadline with
        | none => ok (.Ok (), seq, before)
        | some t => do
          let (r, i, v) ← scalar.switch.ChildEmission.emit
            { target := a.target, kind := .RetransmissionTimeout, payload := token, time_ns := t }
            a.target seq a before
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue _ => ok (.Ok (), i, v)
          | .Break residual => do
            let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame scalar.ExecutionError) residual
            ok (r, i, v)) = ok (core.result.Result.Ok (), last, out) →
      ∃ rows, Batch a seq before rows last out ∧
        rows.map Recorded.wire = emits a seq.val (asks a.target token none deadline) ∧
        ∀ row ∈ rows, Rings a token row := by
    intro seq last before out run
    cases deadline with
    | none => cases same run; exact ⟨[], .nil .., rfl, by simp⟩
    | some t =>
      obtain ⟨⟨r, i, v⟩, send, run⟩ := bound run
      cases r with
      | Err e => simp at run
      | Ok _ =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases same run
      obtain ⟨row, shape, rings, _, wrote⟩ := one (.inr rfl) send
      exact ⟨[row], .cons wrote (.nil ..), by simp [emits, asks, shape], by simpa using rings⟩
  cases tick with
  | none => exact finish run
  | some t =>
    obtain ⟨⟨r, i, v⟩, send, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨row, shape, rings, inc, wrote⟩ := one (.inl rfl) send
    obtain ⟨rows, batch, wires, all⟩ := finish run
    refine ⟨row :: rows, .cons wrote batch, ?_, ?_⟩
    · rw [List.map_cons, shape, wires, inc]
      simp only [asks, emits, Option.map_some, Option.toList_some, List.singleton_append, Option.map_none,
        Option.toList_none, List.nil_append, List.mapIdx_cons, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact rings
      · exact all r mem

/-! ## The step of the protocol -/

/-- The packet is Go-back-N feedback with this header. -/
def Says (kind : image.PacketKind) (header : image.RoceAckHeader) (nack : Bool) : Prop :=
  kind = if nack then .RoceNack header else .RoceAck header

/-- **What RoCE feedback does to its host.** `said` is the kind of each feedback packet,
    with its header. The run fixes it. The first pair of the packet's flow reacts, and no
    packet joins the queue. -/
def roceReplies (image : SimulationImage (family (Role Kept))) (said : Nat → Option RustTime.image.PacketKind) :
    Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet header nack cls position i g out, said a.payload.val = some packet.kind ∧
      Says packet.kind header nack ∧ packet.flow.val = (image.packetIdentity a.payload.val).flow ∧
      input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧
      scalar.image_flow_priority input.privateState.rest.net packet.flow = ok (.Ok cls) ∧
      Reacts a.target input.privateState.rest.net.stop_time_ns cls packet header nack
        input.privateState.rest.state.pfc position g a out ∧
      plan = { rest := { input.privateState.rest with state := { input.privateState.rest.state with
                  generators := input.privateState.rest.state.generators.set position out.generator
                  pfc := out.pfc } }
               wake := input.privateState.wake, waiting := input.privateState.waiting
               join := ⟨false, [], [], [], input.serviceQueue⟩
               ops := asks a.target out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns } ∧
      timer = out.timers.superseded_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩

/-! ## The shipped dispatch -/

/-- **`host_remote_arrival` sends RoCE feedback to its handler**, also in a run with
    selective RoCE. -/
theorem roce_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceAckHeader}
    {nack : Bool} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (spoken : Says e.descriptor.kind header nack)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_roce_feedback_arrival x node a e.descriptor header nack blank =
      ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  unfold Says at spoken
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    cases nack <;>
    · simp only [Bool.false_eq_true, ite_false, ite_true] at spoken
      rw [spoken] at selective
      cases same selective
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
      obtain ⟨r2, _, run⟩ := bound run
      cases r2 with
      | Err e => simp at run
      | Ok flow =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spoken] at run
      exact run
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    cases nack <;>
    · simp only [Bool.false_eq_true, ite_false, ite_true] at spoken
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spoken] at run
      exact run

end DispatchProof.HostArm
