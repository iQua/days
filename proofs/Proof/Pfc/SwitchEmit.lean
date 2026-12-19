import Proof.Pfc.SwitchComplete

/-! Ordinary children after a possible reverse assignment. A same-time
ready event advances the phase. Service children advance time. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open EventProof (wire Children)
open SwitchRole

/-- Inputs supplied by the ordinary departure, channel and endpoint
rules. The completion and the arrival may have the same time. -/
inductive Plans (e : Event) : pfc.egress.Suffix → Suffix → Prop where
  | wake (id : Option PayloadId) (phase : e.key.phase.val < DaysExecutor.eventPhase .txReady) :
      Plans e (.Wake id) (.wake (id.map UScalar.val))
  | service (payload : PayloadId) (tx arrival : U64) (target : NodeId)
      (first : e.key.time_ns.val < tx.val) (second : e.key.time_ns.val < arrival.val) :
      Plans e (.Service payload tx arrival (.Ok target))
        (.serve payload.val tx.val arrival.val target.val)

def Appended (before after : Children) (events : List DaysExecutor.Event) : Prop :=
  ∃ tail, after.val = before.val ++ tail ∧ tail.map (fun e => wire e false) = events

theorem Appended.none (before : Children) : Appended before before [] :=
  ⟨[], (List.append_nil _).symm, rfl⟩

theorem Appended.cons {before middle after : Children} {child : Event} {x : DaysExecutor.Event}
    {xs : List DaysExecutor.Event} (first : middle.val = before.val ++ [child])
    (event : wire child false = x) (tail : Appended middle after xs) :
    Appended before after (x :: xs) := by
  obtain ⟨rest, suffix, rows⟩ := tail
  exact ⟨child :: rest, by simp [suffix, first], by simp [event, rows]⟩

theorem Appended.length {before after : Children} {events : List DaysExecutor.Event}
    (h : Appended before after events) : after.val.length = before.val.length + events.length := by
  obtain ⟨tail, suffix, rfl⟩ := h
  simp [suffix]

structure SuffixView (e : Event) (seq next : U64) (before after : Children) (status : Status)
    (s : Suffix) : Prop where
  append : Appended before after (issued (wire e false) seq.val s)
  cursor : next.val = seq.val + (issued (wire e false) seq.val s).length
  verdict : status = if seq.val + (s.events (wire e false) seq.val).length ≤ maxWord then
    .Ok () else .Err (.OriginSequenceOverflow e.target)

/-- Issue one child through the same checked emitter as the switch. -/
theorem issue_one (e : Event) (seq : U64) (before : Children) (op : ChildEmission)
    (space : before.val.length < Usize.max)
    (later : e.key.time_ns.val < op.time_ns.val ∨
      (e.key.time_ns = op.time_ns ∧
        e.key.phase.val < DaysExecutor.eventPhase (EventProof.kind op.kind))) :
    let send := switch.ChildEmission.emit op e.target seq e before
    if seq.val = maxWord then
      send = ok (.Err (.OriginSequenceOverflow e.target), seq, before)
    else ∃ next after child, send = ok (.Ok (), next, after) ∧ next.val = seq.val + 1 ∧
      after.val = before.val ++ [child] ∧ wire child false =
        ⟨⟨op.time_ns.val, DaysExecutor.eventPhase (EventProof.kind op.kind), e.target.val,
          seq.val⟩, op.target.val, EventProof.kind op.kind, op.payload.val, false⟩ := by
  let proposal : Event := { e with
    key := { e.key with time_ns := op.time_ns }
    target := op.target, kind := op.kind, payload := op.payload }
  have aligned : switch.ChildEmission.emit op e.target seq e before =
      EventProof.emit e proposal seq before := emit_eq e proposal seq before
  dsimp only
  rw [aligned]
  split
  · rename_i full
    exact EventProof.overflow _ _ _ _ (full.trans U64.max_eq.symm)
  rename_i free
  have fits : seq.val < U64.max := by
    rw [U64.max_eq]; exact Nat.lt_of_le_of_ne (U64.le_max _) free
  obtain ⟨next, ph, inc, _, phase, step⟩ := EventProof.emit_exact e proposal seq before fits
  have strict : EventProof.key e.key <
      EventProof.key (EventProof.stamped e proposal seq ph).key := by
    rcases later with time | ⟨time, ordered⟩
    · exact Or.inl time
    · exact Or.inr ⟨congrArg UScalar.val time, Or.inl (show e.key.phase.val < ph.val by
        rw [phase]; exact ordered)⟩
  dsimp only at step
  rw [ite_eq_left strict, ite_eq_left space] at step
  obtain ⟨after, send, append⟩ := step
  exact ⟨next, after, _, send, inc, append, by
    simp only [wire, EventProof.key, EventProof.stamped, phase, proposal]⟩

end PfcControl.Switch
