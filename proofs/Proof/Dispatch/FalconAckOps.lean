import Proof.Dispatch.FalconAckPort

/-! # The wake and the pacing child of a delayed ACK -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open CardProof (ran)

variable {node : event.NodeId} {a : Raw} {ack : Option Ack} {due : Option U64}
  {seq cursor last : U64} {blank mid out : Children}

theorem ack_sends {x : Rust} {token : Nat → Prop} {goes : List Recorded → Recorded → Prop}
    (own : node = a.target)
    (cursor' : cursor.val = seq.val + (wakes a (ackWake ack)).length)
    (sent : Sends a seq cursor blank mid (ackWake ack))
    (pulse : Pulse node a a.payload mid out cursor last due) :
    ∃ rows, Batch a seq blank rows last out ∧
      rows.map Recorded.wire = emits a seq.val (ackOps a ack a.payload due) ∧
      last.val = seq.val + (ackOps a ack a.payload due).length ∧
      (∀ j : Join, j.later = [] → rows.filterMap j.brings = []) ∧
      (∀ r ∈ rows, TickSends x a none [] token goes rows r) ∧
      (∀ r ∈ rows, ∀ r' ∈ rows, r.event.kind = .PacingTimer → r'.event.kind = .PacingTimer →
        r.event.payload.val = a.payload.val → r'.event.payload.val = a.payload.val → r = r') := by
  obtain ⟨rows, batch, wires, wakes'⟩ := rows_of cursor' sent
  obtain ⟨extra, more, wire, end', few, timers⟩ := pulse.batch own
  refine ⟨_, batch_append batch more, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, wires, wire, ackOps, emits_append, cursor']
  · rw [end', cursor', ackOps, List.length_append, Nat.add_assoc]
  · intro j later
    rw [List.filterMap_eq_nil_iff]
    intro r mem
    rcases List.mem_append.mp mem with left | right
    · simp [Join.brings, (wakes' r left).2.2]
    · simp [Join.brings, (timers r right).2.2.1, later]
  · intro r mem
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨here, clear, kind⟩ := wakes' r left
      exact .inl ⟨here, clear, .inl kind⟩
    · obtain ⟨here, clear, kind, named⟩ := timers r right
      exact .inl ⟨here, clear, .inr (.inr ⟨kind, .inr (.inl ⟨rfl, congrArg _ named⟩)⟩)⟩
  · have in_extra : ∀ r ∈ rows ++ extra, r.event.kind = .PacingTimer → r ∈ extra := by
      intro r mem kind
      exact (List.mem_append.mp mem).resolve_left fun in' => by rw [(wakes' _ in').2.2] at kind; cases kind
    exact fun r mem r' mem' k k' _ _ => few _ (in_extra _ mem k) _ (in_extra _ mem' k')

theorem ack_due : ∀ o ∈ ackOps a ack a.payload due, o.kind = .TxReady → o.time_ns = a.key.time_ns := by
  intro o mem
  rcases List.mem_append.mp mem with h | h
  · exact wakes_due o h
  · exact drainOps_due o h

theorem IssuesAck.wake {nodes flow busy pending next sourced label reply next' sourced' wake}
    (issued : IssuesAck node nodes flow busy pending next sourced label reply next' sourced' wake ack) :
    wake = (pending || (ackOps a ack a.payload due).any waking) := by
  cases ack with
  | none =>
    rw [(issued.fields.1 rfl).2]
    cases due <;> simp [ackOps, ackWake, wakes, drainOps, waking]
  | some q =>
    rw [(issued.fields.2 q rfl).2]
    cases due <;> cases is : q.ready <;> simp [ackOps, ackWake, is, wakes, drainOps, waking]

theorem AddsReply.tick {old new : ReplyTable}
    (bits : AddsReply old new ((ackPacket ack).map (·.id.val)) (ackBits ack)) :
    TickBits old new ((ackPacket ack).toList.map (·.id.val)) (ackBits ack) := by
  cases row : ackBits ack with
  | none => rw [row] at bits; exact bits
  | some r =>
    rw [row] at bits
    refine ⟨fun p is => bits.1 p ?_, fun p away => bits.2 p ?_⟩
    · simpa only [← Option.toList_map, Option.mem_toList, Option.mem_def] using is
    · simpa only [← Option.toList_map, Option.mem_toList, ne_eq, Option.mem_def] using away

end DispatchProof.HostArm
