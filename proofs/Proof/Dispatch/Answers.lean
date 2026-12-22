import Proof.Dispatch.Queues

/-! # A host arm that takes a packet from a link

`Answers` is the body of `host_remote_arrival`. The arriving packet ends here.
The protocol's part is a `Plan`, as in `Queues`: the new private state, the
packets that join the queue (feedback, and what an acknowledgment releases), and
the events to send. A call may also release one sender's timer. The protocol half
of the arm is proved here once.

`TimerUpdateValid` is a premise of `Answers.effects`, because it speaks of the
timers of the whole LP and of the machine's pending events. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {R : NodeKind → Type}

/-- What an arriving packet does to a host: a plan, and the timer that it releases. -/
abbrev Replies (R : NodeKind → Type) :=
  ∀ k, RoleState (family R) k → Raw → Plan (R k) → Option ArmedTimer → Prop

/-- The result of the call: the packets of `plan` join the queue, and the armed timer `timer` is released. -/
def answered (image : SimulationImage (family R)) {n : NodeDescriptor} (a : Raw) (mark : Bool) (seq : Nat)
    (p : Private (R n.kind)) (busy : Option Nat) (marks : List Nat) (plan : Plan (R n.kind))
    (timer : Option ArmedTimer) : TransitionResult (family R) n.kind :=
  { queued image a mark seq p busy marks plan with supersededTimer := timer }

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
  input : input = ⟨p, q, busy.toList, marks⟩
  once : (q ++ busy.toList).Nodup
  valid : LocalMarksValid image input
  does : replies n.kind input a plan timer
  request : Request req (wire a mark) timer
  joins : Joins image n a mark from' to' q busy marks plan.join rows
  sent : ∃ last out, Batch a seq Plain.blank rows last out
  wires : rows.map Recorded.wire = emits a seq.val plan.ops
  result : r = answered image a mark seq.val p busy marks plan timer

def Answers (image : SimulationImage (family R)) (replies : Replies R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    ∃ p q busy marks from' to' plan timer,
      Answered image replies h n a mark input seq rows req r p q busy marks from' to' plan timer

variable {image : SimulationImage (family R)} {replies : Replies R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
  {input : RoleState (family R) n.kind}

/-- The states around the call. -/
theorem Answered.around {s : MachineState (family R)} {p q busy marks from' to' plan timer}
    (call : Answered image replies h n a mark (s.localState n) seq rows req r p q busy marks from' to'
      plan timer) :
    plan.join.Around n a mark q marks busy rows s p
      { p with rest := plan.rest, wake := plan.wake, waiting := plan.waiting
               cursor := seq.val + plan.ops.length } r :=
  ⟨call.input, by rw [call.result]; rfl, by rw [call.result, call.wires]; rfl⟩

/-- **The machine effects of an arrival.** -/
theorem Answers.effects (call : Answers image replies h n a mark input seq rows req r)
    (machine : MachineState (family R))
    (timers : TimerUpdateValid image n (wire a mark) input r machine.pending) :
    Effects image machine ⟨n, wire a mark, input, r⟩ := by
  obtain ⟨p, q, busy, marks, from', to', plan, timer, call⟩ := call
  obtain ⟨_, owner, host, _, remote, event, rfl, once, valid, _, _, joins, _, wires, rfl⟩ := call
  exact joins.effects owner host (by simp [remote]) once event valid rfl wires.symm rfl rfl machine timers
    (by simp [answered, queued])

theorem Answers.returned (call : Answers image replies h n a mark input seq rows req r) :
    ∃ blank last out, Returned (Answers image replies) n a mark input r
      ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  obtain ⟨p, q, busy, marks, from', to', plan, timer, call⟩ := call
  obtain ⟨last, out, batch⟩ := call.sent
  have resolved : model.resolve_transition (rustRole n.kind) a.kind = Result.ok (some h) := by
    refine (handler_iff ..).mpr ?_
    rw [role_round_trip, call.branch]
  refine ⟨Plain.blank, last, out, call.owner, resolved, keep, rfl, batch, ?_, ?_⟩
  · rw [call.wires, call.result]; rfl
  · rw [call.result]; exact call.request

/-- The result is a function of the arm's inputs, if the protocol is. -/
theorem Answers.determinate
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer →
      replies k input a plan' timer' → plan = plan' ∧ timer = timer') :
    Determinate (Answers image replies) := by
  rintro h n a mark input seq rows rows' req req' r r'
    ⟨p, q, busy, marks, _, _, plan, _, one⟩ ⟨p', q', busy', marks', _, _, plan', _, two⟩
  obtain ⟨rfl, rfl⟩ := once one.does two.does
  have same := one.input.symm.trans two.input
  simp only [RoleState.mk.injEq] at same
  obtain ⟨rfl, _, busy_eq, rfl⟩ := same
  have : busy = busy' := by cases busy <;> cases busy' <;> simp_all
  subst this
  rw [one.result, two.result]

/-- The events of the call stay at this host. -/
theorem Answers.stays (call : Answers image replies h n a mark input seq rows req r) :
    ∀ c ∈ r.children, c.target = n.id := by
  obtain ⟨p, q, busy, marks, from', to', plan, timer, call⟩ := call
  intro c mem
  rw [call.result] at mem
  replace mem : c ∈ emits a seq.val plan.ops := mem
  rw [← call.wires] at mem
  obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
  change row.event.target.val = n.id
  rw [(call.joins.children row inside).1, call.owner]

end DispatchProof.Model
