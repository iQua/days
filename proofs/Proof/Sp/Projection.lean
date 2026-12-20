import Proof.Sp.Class
import Proof.Pfc.Receive

/-! Identity, imported service deadlines, and effective pause transitions
in the SP writer. Canonical merging and formatting are separate. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.mechanism_trace
open LeanGuard.Days.Sp.Semantics (Kind)

/-- The derivation fits a 128-bit result even for arbitrary 64-bit inputs. -/
theorem scheduler_id_refines (node : NodeId) (slot : U64) :
    ∃ id, sp_scheduler_id node slot = ok id ∧ id.val = SpSpec.schedulerId node.val slot.val := by
  let wide := core.convert.num.FromU128U64.from
  have w (x : U64) : (wide x).val = x.val := core.convert.num.FromU128U64.from_val_eq _
  obtain ⟨shifted, shift, value, _⟩ := Protocols.success
    (U128.ShiftLeft_IScalar_spec (wide node) 32#i32 (by decide) (by decide))
  have nb : node.val < 2^64 := BitVec.isLt node.bv
  have sb : slot.val < 2^64 := BitVec.isLt slot.bv
  have small : node.val * 2^32 < 2^128 := by omega
  rw [w, show (32#i32).toNat = 32 by rfl, Nat.shiftLeft_eq] at value
  rw [show U128.size = 2^128 by simp [U128.size, U128.numBits]] at value
  rw [Nat.mod_eq_of_lt small] at value
  obtain ⟨id, add, sum⟩ := Protocols.success
    (U128.add_spec (x := shifted) (y := wide slot) (by rw [w, U128.max_eq]; omega))
  refine ⟨id, ?_, by rw [sum, w, value, SpSpec.schedulerId]⟩
  simpa only [sp_scheduler_id, lift, bind_ok, shift, wide] using add

/-- A validated switch LP owns at most one egress. -/
theorem scheduler_id_injective {a b : Nat}
    (same : SpSpec.schedulerId a 0 = SpSpec.schedulerId b 0) : a = b := by
  unfold SpSpec.schedulerId at same
  omega

def completion (node : NodeId) (payload : PayloadId) (e : Event) : Bool :=
  match e.kind with
  | .TxComplete => decide (e.target = node ∧ e.payload = payload)
  | _ => false

private theorem departure_from (events : Slice Event) (node : NodeId) (payload : PayloadId)
    (i : Usize) :
    sp_departure_loop events node payload i =
      ok (((events.val.drop i.val).find? (completion node payload)).map fun e => e.key.time_ns) := by
  rw [sp_departure_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse done => simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt done)]
  case isTrue inside =>
    obtain ⟨next, add, step⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by
        have := events.length_ineq
        scalar_tac))
    change next.val = i.val + 1 at step
    have later := departure_from events node payload next
    rw [step] at later
    rw [List.drop_eq_getElem_cons inside]
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem inside,
      bind_ok, add, later, List.find?_cons]
    cases tag : events.val[i.val].kind <;> simp [completion, tag]
    by_cases target : events.val[i.val].target = node <;>
      by_cases id : events.val[i.val].payload = payload <;> simp [target, id]
termination_by events.val.length - i.val
decreasing_by omega

theorem departure_refines (events : Slice Event) (node : NodeId) (payload : PayloadId) :
    sp_departure events node payload =
      ok ((events.val.find? (completion node payload)).map fun e => e.key.time_ns) := by
  simpa [sp_departure] using departure_from events node payload 0#usize

def controlKind : PfcControlAction → Kind
  | .Pause => .pause
  | .Resume => .resume

/-- A repeated command or a second controller holding pause emits no SP row.
When the aggregate changes the frame action gives the direction of the edge. -/
theorem edge_refines (r : PfcControlTransitionRecord)
    (edit : ∀ id, id ∈ r.after_controllers.val ↔
      if id = r.controller then r.action = .Pause else id ∈ r.before_controllers.val) :
    ∃ changed, sp_changed r = ok changed ∧
      (if changed then some (controlKind r.action) else none) =
        SpSpec.edge (r.before_controllers.val.map UScalar.val)
          (r.after_controllers.val.map UScalar.val) := by
  have empty (v : alloc.vec.Vec NodeId) : v.is_empty = ok v.val.isEmpty := by
    unfold alloc.vec.Vec.is_empty alloc.vec.Vec.length
    cases v.val <;> simp
  simp only [sp_changed, empty, bind_ok]
  refine ⟨_, rfl, ?_⟩
  cases h : r.before_controllers.val with
  | nil =>
    cases k : r.after_controllers.val with
    | nil => rfl
    | cons id rest =>
      have action := (edit id).mp (by simp [k])
      have pause : r.action = .Pause := by split at action <;> simp_all
      rw [pause]
      rfl
  | cons id rest =>
    cases k : r.after_controllers.val with
    | nil =>
      have action := edit r.controller
      simp [k] at action
      cases a : r.action with
      | Pause => exact False.elim (action a)
      | Resume => rfl
    | cons => rfl

theorem control_refines {p : PfcControl.Port} {f : PfcControl.Frame}
    {r : PfcControlTransitionRecord}
    (record : PfcControl.Switch.RecordView r (PfcControl.step .switch p f).record)
    (strict : (p.mask.getD f.header.priority []).Pairwise (· < ·)) :
    ∃ changed, sp_changed r = ok changed ∧
      (if changed then some (controlKind r.action) else none) =
        SpSpec.edge (PfcControl.step .switch p f).record.before
          (PfcControl.step .switch p f).record.after := by
  rw [← record.before, ← record.after]
  exact edge_refines r (record.controller_edit strict)

end SpProof
