import Proof.Dispatch.Joins
import Proof.Dispatch.Lawful

/-! # A host arm that puts packets into its queue

`Queues` is the common body of these arms, for every event except an arrival
from a link. The protocol's part is a `Plan`: the new private state, the packets
that join the queue, and the events to send. The protocol half of the arm is
proved here once. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {R : NodeKind → Type}

/-- What a protocol decides in one call. -/
structure Plan (T : Type) where
  rest : T
  /-- A `TxReady` of this LP is pending after the call. -/
  wake : Bool
  /-- The packets of the queue after the call, as its policies see them. -/
  waiting : List Seen
  join : Join
  /-- The events to send, in order. -/
  ops : List scalar.ChildEmission
  /-- What is recorded of an arriving packet that ends here. A pause frame and a credit return
      leave no record. -/
  ends : Option scalar.ArrivalDisposition := none

/-- `plans k input a plan`: at the event `a`, an LP in the state `input` does `plan`. -/
abbrev Plans (R : NodeKind → Type) := ∀ k, RoleState (family R) k → Raw → Plan (R k) → Prop

/-- The model's events for a list of emissions. -/
def emits (parent : Raw) (seq : Nat) (ops : List scalar.ChildEmission) : List Event :=
  ops.mapIdx fun i op => ⟨⟨op.time_ns.val, eventPhase (kind op.kind), parent.target.val, seq + i⟩,
    op.target.val, kind op.kind, op.payload.val, false⟩

theorem emits_append (a : Raw) (s : Nat) (xs ys : List scalar.ChildEmission) :
    emits a s (xs ++ ys) = emits a s xs ++ emits a (s + xs.length) ys := by
  simp only [emits, List.mapIdx_append, Nat.add_assoc, Nat.add_comm xs.length]

/-- The result of the call. -/
def queued (image : SimulationImage (family R)) {n : NodeDescriptor} (a : Raw) (mark : Bool) (seq : Nat)
    (p : Private (R n.kind)) (busy : Option Nat) (marks : List Nat) (plan : Plan (R n.kind)) :
    TransitionResult (family R) n.kind where
  nextState := ⟨{ p with rest := plan.rest, wake := plan.wake, waiting := plan.waiting
                         cursor := seq + plan.ops.length },
    plan.join.queue, busy.toList, plan.join.marks a mark busy marks⟩
  children := emits a seq plan.ops
  packetReferenceIncrements := (plan.join.own a ++ plan.join.fresh).map (ownedQueueReference image n.id)
  packetReferenceConsumptions := eventPacketReferences image (wire a mark)
  summaryDelta := injected (plan.join.sourced image a mark marks)
  observedPackets := plan.join.sourced image a mark marks
  arrivals := []
  departures := []
  decisions := []

/-- **The body of a host arm that queues packets.** `plans` is the protocol. -/
structure Queued (image : SimulationImage (family R)) (plans : Plans R) (h : model.TransitionHandler)
    (n : NodeDescriptor) (a : Raw) (mark : Bool) (input : RoleState (family R) n.kind) (seq : U64)
    (rows : List Recorded) (req : Option scalar.SupersededTimer) (r : TransitionResult (family R) n.kind)
    (p : Private (R n.kind)) (q : List Nat) (busy : Option Nat) (marks : List Nat) (from' to' : Nat)
    (plan : Plan (R n.kind)) : Prop where
  member : n ∈ image.nodes
  owner : n.id = a.target.val
  host : n.kind = .host
  branch : handler h = (n.kind, kind a.kind)
  ready : a.kind ≠ .TxReady
  completes : a.kind ≠ .TxComplete
  remote : a.kind ≠ .RemoteArrival
  timer : req = none
  event : EventMarkValid image (wire a mark)
  read : input = ⟨p, q, busy.toList, marks⟩
  once : (q ++ busy.toList).Nodup
  valid : LocalMarksValid image input
  does : plans n.kind input a plan
  joins : Joins image n a mark from' to' q busy marks plan.join rows
  copies : JoinOrder image n a mark plan.join rows
  sent : ∃ last out, Batch a seq noChildren rows last out
  wires : rows.map Recorded.wire = emits a seq.val plan.ops
  result : r = queued image a mark seq.val p busy marks plan

def Queues (image : SimulationImage (family R)) (plans : Plans R) : Body (family R) :=
  fun h n a mark input seq rows req r =>
    ∃ p q busy marks from' to' plan, Queued image plans h n a mark input seq rows req r p q busy marks from' to' plan

variable {image : SimulationImage (family R)} {plans : Plans R} {h : model.TransitionHandler}
  {n : NodeDescriptor} {a : Raw} {mark : Bool} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {r : TransitionResult (family R) n.kind}
  {input : RoleState (family R) n.kind}

/-- A larger protocol has the call too. -/
theorem Queues.widen {plans' : Plans R} (into : ∀ {k st a plan}, plans k st a plan → plans' k st a plan)
    (call : Queues image plans h n a mark input seq rows req r) : Queues image plans' h n a mark input seq rows req r := by
  obtain ⟨p, q, busy, marks, from', to', plan, call⟩ := call
  exact ⟨p, q, busy, marks, from', to', plan, { call with does := into call.does }⟩

/-- The states around the call. -/
theorem Queued.around {s : MachineState (family R)} {p q busy marks from' to' plan}
    (call : Queued image plans h n a mark (s.localState n) seq rows req r p q busy marks from' to' plan) :
    plan.join.Around n a mark q marks busy rows s p
      { p with rest := plan.rest, wake := plan.wake, waiting := plan.waiting
               cursor := seq.val + plan.ops.length } r :=
  ⟨call.read, by rw [call.result]; rfl, by rw [call.result, call.wires]; rfl⟩

theorem Queues.effects (call : Queues image plans h n a mark input seq rows req r)
    (machine : MachineState (family R)) : Effects image machine ⟨n, wire a mark, input, r⟩ := by
  obtain ⟨p, q, busy, marks, from', to', plan, call⟩ := call
  obtain ⟨_, owner, host, _, _, completes, remote, _, event, rfl, once, valid, _, joins, copies, _, wires, rfl⟩ := call
  have other : (wire a mark).kind ≠ .remoteArrival := by
    change kind a.kind ≠ _
    revert remote
    cases a.kind <;> simp [kind]
  exact joins.effects owner host completes once event valid rfl wires.symm rfl rfl machine
    (by simp [TimerUpdateValid, FeedbackTimerEffect, other, queued, cancelledTimer])
    copies (no_arrival other rfl) (fun eq => absurd eq other)
    (fun packet mem => joins.sourced valid packet mem)

theorem Queues.returned (call : Queues image plans h n a mark input seq rows req r) :
    ∃ blank last out, Returned (Queues image plans) n a mark input r
      ⟨h, seq, blank, rows, last, out, req⟩ := by
  have keep := call
  obtain ⟨p, q, busy, marks, from', to', plan, call⟩ := call
  obtain ⟨last, out, batch⟩ := call.sent
  have resolved : model.resolve_transition (rustRole n.kind) a.kind = Result.ok (some h) := by
    refine (handler_iff ..).mpr ?_
    rw [role_round_trip, call.branch]
  obtain rfl := call.timer
  obtain rfl := call.result
  exact ⟨noChildren, last, out, call.owner, resolved, keep, rfl, batch, call.wires.symm, trivial⟩

/-- The result is a function of the arm's inputs, if the plan is. -/
theorem Queues.determinate
    (once : ∀ {k input a plan plan'}, plans k input a plan → plans k input a plan' → plan = plan') :
    Determinate (Queues image plans) := by
  rintro h n a mark input seq rows rows' req req' r r'
    ⟨p, q, busy, marks, _, _, plan, one⟩ ⟨p', q', busy', marks', _, _, plan', two⟩
  obtain rfl := once one.does two.does
  have same := one.read.symm.trans two.read
  simp only [RoleState.mk.injEq] at same
  obtain ⟨rfl, _, busy_eq, rfl⟩ := same
  have : busy = busy' := by cases busy <;> cases busy' <;> simp_all
  subst this
  rw [one.result, two.result]

theorem Queues.laws (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Laws image (Queues image plans) := by
  refine ⟨ids, oracle, ?_, ?_⟩
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩ c mem
    obtain ⟨p, q, busy, marks, from', to', plan, call⟩ := returned.called
    rw [call.result] at mem
    replace mem : c ∈ emits a seq.val plan.ops := mem
    rw [← call.wires] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    rcases call.joins.children row inside with ⟨aim, _, _⟩ | leaves
    case inr =>
      obtain ⟨m, declared, aim⟩ := leaves.peer
      refine ⟨m, declared, aim, ?_⟩
      change roleSupports m.kind (kind row.event.kind)
      rw [leaves.kind]
      cases m.kind <;> trivial
    refine ⟨n, call.member, ?_, ?_⟩
    · change row.event.target.val = n.id; rw [aim, call.owner]
    · rw [call.host]
      trivial
  · rintro n e input r ⟨a, mark, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩
    obtain ⟨p, q, busy, marks, from', to', plan, call⟩ := returned.called
    rw [call.result]
    simp only [queued, List.mem_map]
    refine ⟨?_, fun reference inside => ?_, ?_⟩
    · rintro _ ⟨p, _, rfl⟩; exact congrArg image.packetIdentity (oracle p).1.symm
    · rw [eq_ownedEventReference_of_mem inside]; exact congrArg image.packetIdentity (oracle _).1.symm
    · exact fun _ mem => call.copies.observation call.joins oracle call.completes mem

/-- **The protocol half of `Arm`.** -/
theorem Queues.protocol (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Queues image plans) where
  laws := Queues.laws ids oracle
  emit := Queues.returned
  timers tr := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    obtain ⟨p, q, busy, marks, from', to', plan, call⟩ := ret.called
    refine (no_timer _ _ _ ?_ (by rw [call.result]; rfl) []).1
    have remote := call.remote
    change kind a.kind ≠ _
    revert remote
    cases a.kind <;> simp [kind]
  effects tr s _ _ _ _ := by
    obtain ⟨a, mark, b, rfl, ret⟩ := tr
    exact Queues.effects ret.called s

/-- **What the scheduling results need of these arms.** They start no service. -/
theorem Queues.lawful {choice : Choice (family R)}
    (once : ∀ {k input a plan plan'}, plans k input a plan → plans k input a plan' → plan = plan')
    (machine : MachineState (family R)) : Lawful image choice (Queues image plans) where
  determinate := Queues.determinate (image := image) (plans := plans) (fun one two => once one two)
  keys := by
    rintro h n a mark input seq rows req r ⟨p, q, busy, marks, from', to', plan, call⟩
    rw [call.result]
    simp [ObservationRecordsUseEventKey, queued]
  channels call := (Queues.effects call machine).channels
  starts := by
    rintro h n a mark input seq rows req r ⟨p, q, busy, marks, from', to', plan, call⟩
    refine ⟨fun ready => absurd ready call.ready, fun done => absurd done call.completes,
      fun _ _ => by rw [call.result, call.read]; rfl, fun _ => carried_none fun c mem is => ?_⟩
    rw [call.result] at mem
    replace mem : c ∈ emits a seq.val plan.ops := mem
    rw [← call.wires] at mem
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp mem
    exact call.joins.lane row inside is

end DispatchProof.Model
