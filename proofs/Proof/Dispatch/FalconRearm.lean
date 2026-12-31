import Proof.Dispatch.FalconReceive

/-! # The end of a Falcon receive or ACK timer call

The timer placed after the optional answer is a pacing child on the
receiver's token. It is the only possible extra child at this point. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)
open FalconProof (receiverAt receiver_ran ends_ran)

def armedReceiver (r : falcon.FalconReceiver) (stop : Nat) : falcon.FalconReceiver :=
  if FalconProof.armedBy r stop then { r with ack_timer_armed := true } else r

def ackDue (r : falcon.FalconReceiver) (stop : Nat) : Option U64 :=
  if FalconProof.armedBy r stop then r.ack_due_ns else none

theorem armedReceiver.token (r : falcon.FalconReceiver) (stop : Nat) :
    (armedReceiver r stop).ack_timer_payload = r.ack_timer_payload := by
  unfold armedReceiver; split <;> rfl

def Pulse (node : event.NodeId) (a : Raw) (token : event.PayloadId)
    (mid out : Children) (cursor last : U64) : Option U64 → Prop
  | none => last = cursor ∧ out = mid
  | some d => scalar.switch.ChildEmission.emit ⟨node, .PacingTimer, token, d⟩ node cursor a mid =
      ok (.Ok (), last, out)

theorem ack_armed {x y : Rust} {node : image.NodeDescriptor} {s : image.HostState} {flow : event.FlowId}
    {a : Raw} {mid out : Children} {r : falcon.FalconReceiver}
    (whole : x.local_node = none) (here : (states x.hosts)[node.state_slot.val]? = some s)
    (port : receiverAt s.swift_receivers flow = some r)
    (run : scalar.host.falcon.TransitionState.falcon_ack_timer x node a flow mid = ok (.Ok (), y, out)) :
    ∃ ends cursor, PutRx flow r (armedReceiver r x.image.stop_time_ns.val) s.swift_receivers ends ∧
      Rehomed x y node.state_slot.val { s with swift_receivers := ends, next_origin_seq := cursor } ∧
      Pulse node.id a r.ack_timer_payload mid out s.next_origin_seq cursor (ackDue r x.image.stop_time_ns.val) := by
  unfold scalar.host.falcon.TransitionState.falcon_ack_timer at run
  obtain ⟨⟨res, back⟩, look, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => cases same run
  | Ok state =>
  obtain ⟨old, write⟩ := state_lent whole look
  obtain rfl : state = s := Option.some.inj (old.symm.trans here)
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, put⟩, first, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases o with
  | none => simp [receiverAt, ← (ends_ran first).1] at port
  | some f =>
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, set⟩, second, run⟩ := ran run
  have found := (receiver_ran first second).1.trans port
  subst o
  try simp only [uncurry_apply_pair] at run
  by_cases yes : FalconProof.armedBy r x.image.stop_time_ns.val = true
  · rw [armedReceiver, ackDue, if_pos yes, if_pos yes]
    obtain ⟨idle, has⟩ := Bool.and_eq_true_iff.mp yes
    have off : r.ack_timer_armed = false := by simpa using idle
    cases due : r.ack_due_ns with
    | none => simp [due] at has
    | some d =>
    have le : d ≤ x.image.stop_time_ns := by simpa [due] using has
    simp only [due, off, Bool.false_eq_true, ite_false, not_lt_of_ge le] at run
    obtain ⟨⟨res, cursor, out'⟩, sent, run⟩ := ran run
    cases same run
    exact ⟨_, cursor, ⟨_, _, _, first, second, rfl⟩, write _, sent⟩
  · rw [armedReceiver, ackDue, if_neg yes, if_neg yes]
    suffices finish : y = back (.Ok { state with swift_receivers := put (some { f with receivers := set (some r) }) }) ∧
        out = mid by
      obtain ⟨rfl, rfl⟩ := finish
      exact ⟨_, state.next_origin_seq, ⟨_, _, _, first, second, rfl⟩, write _, rfl, rfl⟩
    cases due : r.ack_due_ns with
    | none =>
      rw [due] at run
      cases same run
      exact ⟨rfl, rfl⟩
    | some d =>
      rw [due] at run
      try dsimp only at run
      split at run
      · cases same run; exact ⟨rfl, rfl⟩
      rename_i off
      split at run
      · cases same run; exact ⟨rfl, rfl⟩
      rename_i early
      have le : d.val ≤ x.image.stop_time_ns.val := Nat.le_of_not_lt early
      exact (yes (by simp [FalconProof.armedBy, due, off, le])).elim

theorem Pulse.batch {node : event.NodeId} {a : Raw} {token : event.PayloadId} {mid out : Children}
    {cursor last : U64} {due : Option U64} (own : node = a.target)
    (run : Pulse node a token mid out cursor last due) :
    ∃ extra, Batch a cursor mid extra last out ∧
      extra.map Recorded.wire = emits a cursor.val (drainOps a.target token due) ∧
      last.val = cursor.val + (drainOps a.target token due).length ∧
      (∀ v ∈ extra, ∀ w ∈ extra, v = w) ∧
      ∀ row ∈ extra, row.event.target = a.target ∧ row.marked = false ∧ row.event.kind = .PacingTimer ∧ row.event.payload = token := by
  cases due with
  | none =>
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨[], .nil _ _, rfl, rfl, nofun, nofun⟩
  | some d =>
    obtain ⟨_, named, one⟩ := emitted_one own run
    refine ⟨[⟨_, none, false⟩], .cons one (.nil _ _), ?_, ?_, ?_, ?_⟩
    · simp [drainOps, emits, Recorded.wire, EventProof.wire, EventProof.key, named, own]
    · simpa [drainOps] using (wrote_spec one).2.1
    · simp
    · intro row mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨own, rfl, rfl, rfl⟩

end DispatchProof.HostArm
