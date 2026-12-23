import Proof.Dispatch.OnSpec.SwiftStates

/-! # What a step changes at a Swift sender

Each row of a Swift sender fixes the whole sender after the step: the state of the specification (`Became`), and the counters of its feedback
(`Recounted`). The other theorems say that no step changes the token of a sender, and that a step counts each packet that it names. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (senderConfigOf)

/-- **The sender `g'` is `g` in the state `state` of the specification.** `q` and `q'` are the Swift parts of the two. The configuration and
    the token stay, and so does each other field of the sender. `Recounted` is about its feedback counters. Only one thing is left out: `SwiftSpec`
    reads the byte `ncwnd_direction` as one of two directions. -/
def Became (g g' : image.FlowGeneratorState) (q q' : image.SwiftGenerator) (state : SwiftSpec.SenderState) : Prop :=
  senderConfigOf q' = senderConfigOf q ∧ q'.pacing_timer_payload = q.pacing_timer_payload ∧ swiftState g' q' = state ∧
  g' = { g with
    packets_emitted := g'.packets_emitted, bytes_emitted := g'.bytes_emitted, feedback := g'.feedback, kind := .Swift q'
    next_emission := { g.next_emission with status := g'.next_emission.status, departure_time_ns := g'.next_emission.departure_time_ns } }

/-- The sender counts `heard` more answers, and the bytes that no answer has acknowledged. -/
def Recounted (g g' : image.FlowGeneratorState) (q' : image.SwiftGenerator) (heard : Nat) : Prop :=
  g'.feedback.arrivals.val = g.feedback.arrivals.val + heard ∧
    g'.feedback.outstanding_bytes.val = g'.bytes_emitted.val - q'.snd_una.val ∧
    g'.feedback.unacknowledged_bytes = g'.feedback.outstanding_bytes

theorem Became.flow {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} {state : SwiftSpec.SenderState} (now : Became g g' q q' state) :
    g'.flow = g.flow := by rw [now.2.2.2]

theorem Became.kind {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} {state : SwiftSpec.SenderState} (now : Became g g' q q' state) :
    g'.kind = .Swift q' := by rw [now.2.2.2]

/-- **The plan of a step that queues no packet**: the host gets the protocol state `rest` and sends `ops`. -/
def unqueued (input : RoleState Rows .host) (rest : HostArm.Kept) (ops : List scalar.ChildEmission) : Plan HostArm.Kept :=
  { rest, wake := input.privateState.wake, waiting := input.privateState.waiting, join := ⟨false, [], [], [], input.serviceQueue⟩, ops }

/-- The value of a checked difference. -/
theorem left_value {a b c : U64} (run : a - b = ok c) : c.val = a.val - b.val := by
  have := UScalar.sub_equiv a b
  rw [run] at this
  obtain ⟨_, this, _⟩ := this
  omega

/-! ## The token of a sender -/

section
open Sizes

private theorem schedule_token {q : image.SwiftGenerator} {tick st now stop} :
    Holds (swift.maybe_schedule_pace q tick st now stop) fun v => v.2.1.pacing_timer_payload = q.pacing_timer_payload := by
  unfold swift.maybe_schedule_pace; unwind; all_goals rfl

theorem resume_token {q : image.SwiftGenerator} {tick st now stop} :
    Holds (swift.on_resume q tick st stop now) fun v => v.2.1.pacing_timer_payload = q.pacing_timer_payload := by
  unfold swift.on_resume
  unwind
  all_goals first
    | rfl
    | exact schedule_token

theorem timeout_token {q : image.SwiftGenerator} {bytes tick st now stop} :
    Holds (swift.on_timeout q bytes tick st stop now) fun v => v.2.1.pacing_timer_payload = q.pacing_timer_payload := by
  unfold swift.on_timeout
  unwind
  all_goals first
    | rfl
    | (have s := schedule_token _ ‹swift.maybe_schedule_pace _ _ _ _ _ = _›; exact s)

private theorem emit_token {q : image.SwiftGenerator} {bytes count tick st now stop} :
    Holds (swift.emit_paced_packet q bytes count tick st stop now) fun v => v.2.1.pacing_timer_payload = q.pacing_timer_payload := by
  unfold swift.emit_paced_packet
  unwind
  all_goals first
    | rfl
    | (have s := schedule_token _ ‹swift.maybe_schedule_pace _ _ _ _ _ = _›; exact s)

theorem pace_token {q : image.SwiftGenerator} {bytes count tick st now stop blocked} :
    Holds (swift.on_pace q bytes count tick st stop now blocked) fun v => v.2.1.pacing_timer_payload = q.pacing_timer_payload := by
  unfold swift.on_pace
  unwind
  all_goals first
    | rfl
    | (have s := schedule_token _ ‹swift.maybe_schedule_pace _ _ _ _ _ = _›; exact s)

/-- The step that names a packet counts it. -/
theorem allocates_one {node : event.NodeId} {count next sourced : U64} :
    Holds (scalar.swift.allocate node count next sourced) fun res => ∀ id, res.1 = .Ok id → res.2.2.val = sourced.val + 1 := by
  unfold scalar.swift.allocate
  unwind
  all_goals intro id eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       rename_i grown _ room _ _ one
       cases present one room
       simpa using plus (Completion.same grown))

end

end DispatchProof.OnSpec
