import Proof.Time.Dispatch

namespace EventProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar

def stamped (parent proposal : Event) (seq : U64) (phase : U16) : Event :=
  {proposal with key := ⟨proposal.key.time_ns, phase, parent.target, seq⟩}

/-- Compose the shared operations in emit_from_host and emit_from_switch after
    the local state lookup. The proposed child supplies its time, kind, target
    and payload. PfcControl.Switch.emit_eq connects this composition to
    the extracted switch emitter. The host caller remains separate. -/
def emit (parent proposal : Event) (seq : U64) (before : Children) :
    Result ((core.result.Result Unit ExecutionError) × U64 × Children) := do
  match U64.checked_add seq 1#u64 with
  | none => ok (.Err (.OriginSequenceOverflow parent.target), seq, before)
  | some next =>
    let phase ← event_phase proposal.kind
    let (status, out) ← TransitionState.insert_child parent (stamped parent proposal seq phase) before
    ok (status, next, out)

def KeyAt (parent child : Event) (seq : Nat) : Prop :=
  child.key.origin_node.val = parent.target.val ∧ child.key.origin_seq.val = seq ∧
    child.key.phase.val = DaysExecutor.eventPhase (kind child.kind) ∧ key parent.key < key child.key

def Wrote (parent child : Event) (seq : U64) (before : Children) (next : U64) (out : Children) :
    Prop :=
  emit parent child seq before = ok (.Ok (), next, out) ∧ out.val = before.val ++ [child]

theorem overflow (parent proposal : Event) (seq : U64) (before : Children)
    (limit : seq.val = U64.max) :
    emit parent proposal seq before = ok (.Err (.OriginSequenceOverflow parent.target), seq, before) := by
  have check := U64.checked_add_bv_spec seq 1#u64
  rw [show (1#u64).val = 1 from rfl] at check
  unfold emit
  cases h : U64.checked_add seq 1#u64 <;> rw [h] at check
  omega

/-- The cursor has already advanced if the child fails the ordering
    check. The parent and child keys in the error are the actual keys. -/
theorem emit_exact (parent proposal : Event) (seq : U64) (before : Children)
    (room : seq.val < U64.max) :
    ∃ next phase, next.val = seq.val + 1 ∧
      event_phase proposal.kind = ok phase ∧ phase.val = DaysExecutor.eventPhase (kind proposal.kind) ∧
      let child := stamped parent proposal seq phase
      if key parent.key < key child.key then
        if before.val.length < Usize.max then
          ∃ out, emit parent proposal seq before = ok (.Ok (), next, out) ∧
            out.val = before.val ++ [child]
        else emit parent proposal seq before = fail .maximumSizeExceeded
      else emit parent proposal seq before =
        ok (.Err (.NonMonotoneChild parent.key child.key), next, before) := by
  obtain ⟨phase, run, eq⟩ := event_phase_refines proposal.kind
  have check := U64.checked_add_bv_spec seq 1#u64
  rw [show (1#u64).val = 1 from rfl] at check
  cases h : U64.checked_add seq 1#u64 <;> rw [h] at check
  · omega
  rename_i next
  refine ⟨next, phase, by omega, run, eq, ?_⟩
  let child := stamped parent proposal seq phase
  have ins := insert_child_refines parent child before
  dsimp only [child] at ins
  dsimp only
  split_ifs at ins
  next later space =>
    obtain ⟨out, pushed, val⟩ := ins
    rw [ite_eq_left later, ite_eq_left space]
    exact ⟨out, by simp only [emit, h, run, bind_ok, pushed]; rfl, val⟩
  next later full => simp only [later, full, ↓reduceIte, emit, h, run, ins, bind_ok, bind_fail]
  next early => simp only [early, ↓reduceIte, emit, h, run, ins, bind_ok]; rfl

private theorem same_stamp (parent child : Event) (seq : U64) (phase : U16)
    (eq : phase.val = DaysExecutor.eventPhase (kind child.kind)) :
    stamped parent child seq phase = child ↔
      child.key.origin_node.val = parent.target.val ∧ child.key.origin_seq.val = seq.val ∧
      child.key.phase.val = DaysExecutor.eventPhase (kind child.kind) := by
  obtain ⟨⟨t, p, o, s⟩, id, k, data⟩ := child
  simp only [stamped, Event.mk.injEq, EventKey.mk.injEq, UScalar.eq_equiv, eq,
    true_and, and_true]
  tauto

variable {parent child : Event} {seq next : U64} {before out : Children}

theorem wrote_spec (done : Wrote parent child seq before next out) :
    KeyAt parent child seq.val ∧ next.val = seq.val + 1 ∧ out.val = before.val ++ [child] := by
  obtain ⟨emitOk, appended⟩ := done
  have space : before.val.length < Usize.max := by
    have cap := out.property
    rw [appended, List.length_append, List.length_singleton] at cap
    exact cap
  have room : seq.val < U64.max := by
    by_contra h
    have lim : seq.val = U64.max := by
      have bound := U64.le_max seq
      rw [U64.max_eq] at h ⊢
      omega
    rw [overflow _ _ _ _ lim, Result.ok.injEq] at emitOk
    cases emitOk
  obtain ⟨s, phase, succ, _, eq, step⟩ := emit_exact parent child seq before room
  dsimp only at step
  split at step
  next later =>
    obtain ⟨v, ran, wrote⟩ := step
    rw [emitOk, Result.ok.injEq] at ran
    cases ran
    rw [appended, List.append_cancel_left_eq, List.cons.injEq] at wrote
    have matchKey := wrote.1.symm
    rw [matchKey] at later
    obtain ⟨owner, count, canonical⟩ := (same_stamp parent child seq phase eq).mp matchKey
    exact ⟨⟨owner, count, canonical, later⟩, succ, appended⟩
  next =>
    rw [emitOk, Result.ok.injEq] at step
    cases step

theorem can_write (parent child : Event) (seq : U64) (before : Children) :
    (∃ next out, Wrote parent child seq before next out) ↔
      seq.val < U64.max ∧ before.val.length < Usize.max ∧ KeyAt parent child seq.val := by
  constructor
  · rintro ⟨next, out, done⟩
    obtain ⟨keyAt, succ, appended⟩ := wrote_spec done
    have cap := out.property
    rw [appended, List.length_append, List.length_singleton] at cap
    have small := U64.le_max next
    rw [U64.max_eq]
    exact ⟨by omega, cap, keyAt⟩
  · rintro ⟨room, space, owner, count, canonical, later⟩
    obtain ⟨s, phase, _, _, eq, step⟩ := emit_exact parent child seq before room
    dsimp only at step
    rw [(same_stamp parent child seq phase eq).mpr ⟨owner, count, canonical⟩,
      ite_eq_left later, ite_eq_left space] at step
    exact ⟨s, step⟩

end EventProof
