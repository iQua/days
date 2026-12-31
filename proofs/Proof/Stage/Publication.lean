import Proof.Stage.Pacing
import Proof.Tcp.Issue

/-! Output of one prepared opening. TCP uses H4c's window and wake order.
A live timer or a pacer calls the shared child emitter once. -/

namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event
open EventProof (Children)
open TcpProof.Host (events order tagged)

def issued (p : Event) (seq : U64) (op : ChildEmission) : DaysExecutor.Event :=
  ⟨⟨op.time_ns.val, DaysExecutor.eventPhase (EventProof.kind op.kind), p.target.val, seq.val⟩,
    op.target.val, EventProof.kind op.kind, op.payload.val, false⟩

/-- The departure that a BBR sender waits for is the last child, after those of the TCP plan. -/
def issuedAt (p : Event) (seq : Nat) (op : ChildEmission) : DaysExecutor.Event :=
  ⟨⟨op.time_ns.val, DaysExecutor.eventPhase (EventProof.kind op.kind), p.target.val, seq⟩,
    op.target.val, EventProof.kind op.kind, op.payload.val, false⟩

def children (p : Event) (seq : U64) (head : Option U64) :
    stage.Publication → List DaysExecutor.Event
  | .Tcp plan => events p.target.val seq.val (order p plan.timer head)
  | .Bbr step =>
    events p.target.val seq.val (order p step.plan.timer head) ++
      step.departure.toList.map (issuedAt p (seq.val + (order p step.plan.timer head).length))
  | .Timer none => []
  | .Timer (some (_, op)) | .Pace op => [issued p seq op]

/-- The attempts of a TCP plan. -/
def Attempts (p : Event) (seq next : U64) (q out : Children) (head : Option U64) (plan : TcpSendPlan) : Prop :=
  (∀ t ∈ plan.timer, p.key.time_ns.val < t.deadline_ns.val) ∧ p.key.phase.val < 2 ∧
    seq.val + (order p plan.timer head).length ≤ U64.max ∧
    q.val.length + (order p plan.timer head).length ≤ Usize.max ∧
    tcp.issue p.target p plan.timer head seq q = ok (.Ok (), next, out)

/-- The queue supplies the optional TCP wakeup. The recorded operation is
the actual emitter call, with space and time premises for the TCP interface. -/
def Submitted (p : Event) (seq next : U64) (q out : Children) (head : Option U64) :
    stage.Publication → Prop
  | .Tcp plan => Attempts p seq next q out head plan
  | .Bbr step => ∃ mid sent, Attempts p seq mid q sent head step.plan ∧
    match step.departure with
    | none => next = mid ∧ out = sent
    | some op => switch.ChildEmission.emit op p.target mid p sent = ok (.Ok (), next, out)
  | .Timer none => next = seq ∧ out = q
  | .Timer (some (_, op)) | .Pace op =>
    switch.ChildEmission.emit op p.target seq p q = ok (.Ok (), next, out)

private theorem emit_one (p : Event) (seq next : U64) (q out : Children) (op : ChildEmission)
    (sent : switch.ChildEmission.emit op p.target seq p q = ok (.Ok (), next, out)) :
    out.val.map tagged = q.val.map tagged ++ [issued p seq op] ∧ next.val = seq.val + 1 := by
  let proposal : Event := ⟨{ p.key with time_ns := op.time_ns }, op.target, op.kind, op.payload⟩
  rw [show switch.ChildEmission.emit op p.target seq p q = EventProof.emit p proposal seq q
    from PfcControl.Switch.emit_eq p proposal seq q] at sent
  have room : seq.val < U64.max := by
    by_cases full : seq.val = U64.max
    · rw [EventProof.overflow _ _ _ _ full] at sent
      simp at sent
    rw [U64.max_eq] at full ⊢
    exact Nat.lt_of_le_of_ne (U64.le_max seq) full
  obtain ⟨n, ph, inc, _, phase, step⟩ := EventProof.emit_exact p proposal seq q room
  dsimp only at step
  split at step
  case isFalse => rw [sent] at step; simp at step
  split at step
  case isFalse => rw [sent] at step; simp at step
  obtain ⟨v, run, append⟩ := step
  rw [sent, ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at run
  obtain ⟨_, rfl, rfl⟩ := run
  refine ⟨?_, inc⟩
  simp only [append, List.map_append, List.map_singleton, tagged, EventProof.wire, EventProof.key,
    EventProof.stamped, phase, proposal, issued]

private theorem event_count (host seq : Nat) (xs : List TcpHost.Child) :
    (events host seq xs).length = xs.length := by
  induction xs generalizing seq <;> simp [events, *]

private theorem attempts (p : Event) (seq next : U64) (q out : Children) (head : Option U64) (plan : TcpSendPlan)
    (sent : Attempts p seq next q out head plan) :
    out.val.map tagged = q.val.map tagged ++ events p.target.val seq.val (order p plan.timer head) ∧
    next.val = seq.val + (order p plan.timer head).length := by
  obtain ⟨later, phase, room, space, run⟩ := sent
  obtain ⟨n, v, issue, inc, append⟩ :=
    TcpProof.Host.issue p plan.timer head seq q later phase room space
  rw [run, ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at issue
  obtain ⟨_, rfl, rfl⟩ := issue
  exact ⟨append, inc⟩

theorem publication (p : Event) (seq next : U64) (q out : Children) (head : Option U64)
    (plan : stage.Publication) (sent : Submitted p seq next q out head plan) :
    out.val.map tagged = q.val.map tagged ++ children p seq head plan ∧
    next.val = seq.val + (children p seq head plan).length := by
  cases plan with
  | Tcp plan =>
    obtain ⟨append, inc⟩ := attempts p seq next q out head plan sent
    exact ⟨append, by rw [children, event_count]; exact inc⟩
  | Bbr step =>
    obtain ⟨mid, v, first, last⟩ := sent
    obtain ⟨append, inc⟩ := attempts p seq mid q v head step.plan first
    rw [children]
    cases e : step.departure with
    | none =>
      rw [e] at last
      obtain ⟨rfl, rfl⟩ := last
      simp only [Option.toList_none, List.map_nil, List.append_nil, event_count]
      exact ⟨append, inc⟩
    | some op =>
      rw [e] at last
      obtain ⟨append', inc'⟩ := emit_one p mid next v out op last
      refine ⟨?_, ?_⟩
      · rw [append', append, List.append_assoc]
        simp only [Option.toList_some, List.map_cons, List.map_nil, ← inc]
        rfl
      · rw [inc', inc, List.length_append, event_count]
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
        omega
  | Pace op => exact emit_one p seq next q out op sent
  | Timer opt =>
    cases opt with
    | none =>
      change next = seq ∧ out = q at sent
      simp [sent.1, sent.2, children]
    | some pair => exact emit_one p seq next q out pair.2 sent

end StageProof
