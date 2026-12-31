import Proof.Dispatch.Queues

/-! # A host arm that takes a packet from a link

`Answers` is the body of `host_remote_arrival`. The arriving packet ends here.
The protocol's part is a `Plan`, as in `Queues`: the new private state, the
packets that join the queue (feedback, and what an acknowledgment releases), and
the events to send. A call may also release one sender's timer. The protocol half
of the arm is proved here once. `Replied` is the body without its effect on the timers.

`TimerUpdateValid` is a premise of `Answers.effects`. The run supplies that the released
timer is pending. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {R : NodeKind → Type}

/-- What an arriving packet does to a host: a plan, and the timer that it releases. -/
abbrev Replies (R : NodeKind → Type) :=
  ∀ k, RoleState (family R) k → Raw → Plan (R k) → Option ArmedTimer → Prop

/-- The result of the call: the arriving packet ends here, the packets of `plan` join the queue, and the armed
    timer `timer` is released. -/
def answered (image : SimulationImage (family R)) {n : NodeDescriptor} (a : Raw) (mark : Bool) (seq : Nat)
    (p : Private (R n.kind)) (busy : Option Nat) (marks : List Nat) (plan : Plan (R n.kind))
    (timer : Option ArmedTimer) : TransitionResult (family R) n.kind :=
  { queued image a mark seq p busy marks plan with
    supersededTimer := timer
    summaryDelta := match plan.ends with
      | some d => (Trace.received d (image.wirePacket (wire a mark)).sizeBytes).add
          (injected (plan.join.sourced image a mark marks))
      | none => injected (plan.join.sourced image a mark marks)
    observedPackets := (plan.ends.toList.map fun _ => arrivalRecord image a mark) ++
      plan.join.sourced image a mark marks
    arrivals := plan.ends.toList.map fun d =>
      ⟨(wire a mark).key, a.payload.val, a.key.time_ns.val, Trace.disposition d⟩ }

/-- **The body of a host arm that takes a packet from a link.** `replies` is the protocol. -/
structure Answered (image : SimulationImage (family R)) (replies : Replies R) (h : model.TransitionHandler)
    (n : NodeDescriptor) (a : Raw) (mark : Bool) (input : RoleState (family R) n.kind) (seq : U64)
    (rows : List Recorded) (req : Option scalar.SupersededTimer) (r : TransitionResult (family R) n.kind)
    (p : Private (R n.kind)) (q : List Nat) (busy : Option Nat) (marks : List Nat) (from' to' : Nat)
    (plan : Plan (R n.kind)) (timer : Option ArmedTimer) : Prop where
  member : n ∈ image.nodes
  owner : n.id = a.target.val
  host : n.kind = .host
  branch : handler h = (n.kind, kind a.kind)
  remote : a.kind = .RemoteArrival
  event : EventMarkValid image (wire a mark)
  read : input = ⟨p, q, busy.toList, marks⟩
  once : (q ++ busy.toList).Nodup
  valid : LocalMarksValid image input
  /-- The arriving packet was not here. -/
  absent : a.payload.val ∉ q ++ busy.toList
  does : replies n.kind input a plan timer
  request : Request req (wire a mark) timer
  joins : Joins image n a mark from' to' q busy marks plan.join rows
  copies : JoinOrder image n a mark plan.join rows
  trimmed : plan.ends = some .Trimmed ↔ (image.wirePacket (wire a mark)).kind = .roceTrimmed
  silent : plan.ends = some .Trimmed → plan.join.echo = []
  sent : ∃ last out, Batch a seq noChildren rows last out
  wires : rows.map Recorded.wire = emits a seq.val plan.ops
  result : r = answered image a mark seq.val p busy marks plan timer

def Replied (image : SimulationImage (family R)) (replies : Replies R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    ∃ p q busy marks from' to' plan timer,
      Answered image replies h n a mark input seq rows req r p q busy marks from' to' plan timer

/-- **The body of the arm.** The released timer is the one that the timers of the sender's
    host call for. An arm proves this for each call, because it needs facts about the state:
    one sender for each flow of the host, and a due time that was not reached. -/
def Answers (image : SimulationImage (family R)) (replies : Replies R) : Body (family R) :=
  fun h n a mark input seq rows req r => Replied image replies h n a mark input seq rows req r ∧
    FeedbackTimerEffect image n (wire a mark) input r

variable {image : SimulationImage (family R)} {replies : Replies R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
  {input : RoleState (family R) n.kind}

/-- A larger protocol has the call too, if it has the plans of this event. -/
theorem Answers.widen {replies' : Replies R} (into : ∀ {k input plan timer}, replies k input a plan timer → replies' k input a plan timer)
    (call : Answers image replies h n a mark input seq rows req r) : Answers image replies' h n a mark input seq rows req r := by
  obtain ⟨⟨p, q, busy, marks, from', to', plan, timer, call⟩, effect⟩ := call
  exact ⟨⟨p, q, busy, marks, from', to', plan, timer, { call with does := into call.does }⟩, effect⟩

/-- The states around the call. -/
theorem Answered.around {s : MachineState (family R)} {p q busy marks from' to' plan timer}
    (call : Answered image replies h n a mark (s.localState n) seq rows req r p q busy marks from' to'
      plan timer) :
    plan.join.Around n a mark q marks busy rows s p
      { p with rest := plan.rest, wake := plan.wake, waiting := plan.waiting
               cursor := seq.val + plan.ops.length } r :=
  ⟨call.read, by rw [call.result]; rfl, by rw [call.result, call.wires]; rfl⟩

/-- The header is consumed here. No arrival at a host creates a cut. -/
theorem Answered.arrival {p q busy marks from' to' plan timer}
    (call : Answered image replies h n a mark input seq rows req r p q busy marks from' to' plan timer) :
    TrimArrivalValid image n (wire a mark) input r := by
  have remote : (wire a mark).kind = .remoteArrival := congrArg kind call.remote
  rw [call.result]
  refine ⟨?_, ?_, ?_⟩
  · intro row mem trimmed
    obtain ⟨d, old, rfl⟩ := List.mem_map.mp mem
    change Trace.disposition d = .trimmed at trimmed
    cases d <;> cases trimmed
    exact ⟨rfl, rfl, rfl, .inr ⟨call.host, remote, call.owner.symm, call.trimmed.mp
      (Option.mem_toList.mp old)⟩⟩
  · intro _ header
    refine ⟨?_, ?_⟩
    · intro mem
      rcases List.mem_append.mp mem with waiting | serving
      · exact absurd waiting (call.copies.consumed remote)
      · exact absurd (List.mem_append_right _ serving) call.absent
    · simp [call.host, answered, call.trimmed.mpr header, Trace.disposition]
  · intro cut
    have sw := cut.1
    rw [call.host] at sw; cases sw

/-- **The machine effects of an arrival.** -/
theorem Answers.effects (call : Answers image replies h n a mark input seq rows req r)
    (machine : MachineState (family R))
    (timers : TimerUpdateValid image n (wire a mark) input r machine.pending) :
    Effects image machine ⟨n, wire a mark, input, r⟩ := by
  obtain ⟨⟨p, q, busy, marks, from', to', plan, timer, call⟩, _⟩ := call
  have arrives := call.arrival
  obtain ⟨_, owner, host, _, remote, event, rfl, once, valid, absent, _, _, joins, copies, trimmed,
    silent, _, wires, rfl⟩ := call
  refine joins.effects owner host (by simp [remote]) once event valid rfl wires.symm rfl rfl machine timers
    copies arrives (fun _ header => silent (trimmed.mpr header)) fun packet inside => ?_
  rcases List.mem_append.mp inside with parent | new
  case inr => exact joins.sourced valid packet new
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp parent
  have old : a.payload.val ∉ marks := fun there => absent (valid.2 _ there).1
  change mark = observedMark _ _ _ a.payload.val
  rw [Bool.eq_iff_iff]
  simp only [observedMark, incomingMark, wire, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq, Bool.and_eq_true,
    answered, queued, Join.mem_marks, Join.bit_iff]
  constructor
  · exact fun on => .inl (.inr ⟨trivial, on⟩)
  · rintro ((there | ⟨_, on⟩) | (⟨_, there | ⟨on, _⟩⟩ | ⟨_, there⟩))
    · exact absurd there old
    · exact on
    · exact absurd there old
    · exact on
    · exact absurd there old

theorem Answers.returned (call : Answers image replies h n a mark input seq rows req r) :
    ∃ blank last out, Returned (Answers image replies) n a mark input r
      ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  obtain ⟨⟨p, q, busy, marks, from', to', plan, timer, call⟩, _⟩ := call
  obtain ⟨last, out, batch⟩ := call.sent
  have resolved : model.resolve_transition (rustRole n.kind) a.kind = Result.ok (some h) := by
    refine (handler_iff ..).mpr ?_
    rw [role_round_trip, call.branch]
  have request := call.request
  obtain rfl := call.result
  exact ⟨noChildren, last, out, call.owner, resolved, keep, rfl, batch, call.wires.symm, request⟩

/-- The result is a function of the arm's inputs, if the protocol is. -/
theorem Answers.determinate
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer →
      replies k input a plan' timer' → plan = plan' ∧ timer = timer') :
    Determinate (Answers image replies) := by
  rintro h n a mark input seq rows rows' req req' r r'
    ⟨⟨p, q, busy, marks, _, _, plan, _, one⟩, _⟩ ⟨⟨p', q', busy', marks', _, _, plan', _, two⟩, _⟩
  obtain ⟨rfl, rfl⟩ := once one.does two.does
  have same := one.read.symm.trans two.read
  simp only [RoleState.mk.injEq] at same
  obtain ⟨rfl, _, busy_eq, rfl⟩ := same
  have : busy = busy' := by cases busy <;> cases busy' <;> simp_all
  subst this
  rw [one.result, two.result]

theorem Answers.laws (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Laws image (Answers image replies) := by
  refine ⟨ids, oracle, ?_, ?_⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩ c mem
    obtain ⟨⟨p, q, busy, marks, from', to', plan, timer, call⟩, _⟩ := returned.called
    rw [call.result] at mem
    replace mem : c ∈ emits a seq.val plan.ops := mem
    rw [← call.wires] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨aim, _, _⟩ := (call.joins.children row inside).here (by simp [call.remote])
    refine ⟨n, call.member, ?_, ?_⟩
    · change row.event.target.val = n.id; rw [aim, call.owner]
    · rw [call.host]
      trivial
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨⟨p, q, busy, marks, from', to', plan, timer, call⟩, _⟩ := returned.called
    rw [call.result]
    simp only [answered, queued, List.mem_map]
    refine ⟨?_, fun reference inside => ?_, fun packet inside => ?_⟩
    · rintro _ ⟨p, _, rfl⟩; exact congrArg image.packetIdentity (oracle p).1.symm
    · rw [eq_ownedEventReference_of_mem inside]; exact congrArg image.packetIdentity (oracle _).1.symm
    · rcases List.mem_append.mp inside with parent | new
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp parent
        exact arrivalRecord_observed oracle call.remote mark mark
      · exact call.copies.observation call.joins oracle (by simp [call.remote]) new

/-- **The protocol half of `Arm`**, for data and for feedback. -/
theorem Answers.protocol (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Answers image replies) where
  laws := Answers.laws ids oracle
  emit := Answers.returned
  timers tr := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    exact .feedback ret.called.2
  effects tr s _ _ _ update := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    exact Answers.effects ret.called s update

end DispatchProof.Model
