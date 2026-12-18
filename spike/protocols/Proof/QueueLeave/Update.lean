import Proof.QueueLeave.Funs

namespace QueueLeaveProof

open Aeneas Aeneas.Std Result
open RustQueueLeave.image RustQueueLeave.scalar
open RustQueueLeave.alloc.collections.btree.set (BTreeSet)

def running : GeneratorStatus → Bool
  | .Stopped => false
  | _ => true

def unfinished (g : FlowGeneratorState) (r : RoceGenerator) : Bool :=
  running g.next_emission.status && r.next_psn.val < r.pacer.total_bytes.val &&
    r.snd_una.val < r.pacer.total_bytes.val

def keep (g : FlowGeneratorState) (r : RoceGenerator) : Bool :=
  !r.pacer_armed && unfinished g r

def update (p : HostPfcState) (priority : Nat) (xs : List Usize) : HostPfcState :=
  let rows := Aeneas.Std.Array.from (n := 8#usize) (p.pause_parked.val.set priority xs)
    (by rw [List.length_set, p.pause_parked.property])
  { p with pause_parked := rows }

/-- Restartable pairs retain their position. Only a pair that cannot be
    restarted looks up and possibly removes a position. -/
def expected (pfc : Option HostPfcState) (priority : Nat) (pos : Usize)
    (g : FlowGeneratorState) (r : RoceGenerator) : Result (Option HostPfcState) :=
  match pfc with
  | none => ok none
  | some p =>
    if keep g r then ok (some p) else
    match p.pause_parked.val[priority]? with
    | none => fail .arrayOutOfBounds
    | some xs => ok (some (update p priority (xs.erase pos)))

private theorem remove_refines (xs : List Usize) (pos : Usize) :
    BTreeSet.remove RustQueueLeave.alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket Usize) core.cmp.OrdUsize core.cmp.OrdUsize xs pos =
      ok (xs.contains pos, xs.erase pos) := by
  induction xs with
  | nil => rw [BTreeSet.remove]; rfl
  | cons x xs ih =>
    rw [BTreeSet.remove]
    simp only [core.borrow.Borrow.Blanket.borrow, bind_ok]
    by_cases same : x = pos
    · subst x
      simp
    · have hv := (UScalar.eq_equiv x pos).not.mp same
      simp [hv, same, Ne.symm same, ih]

private theorem status_refines (status : GeneratorStatus) :
    core.cmp.PartialEq.ne.trait_default
      GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus status .Stopped =
        ok (running status) := by
  cases status <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, running] <;> decide +kernel

theorem leave_parked_list_refines (pfc : Option HostPfcState) (priority : U8) (pos : Usize)
    (g : FlowGeneratorState) (r : RoceGenerator) :
    leave_parked_list pfc priority pos g r = expected pfc priority.val pos g r := by
  cases pfc with
  | none =>
    simp [leave_parked_list, expected, RustQueueLeave.core.option.Option.as_deref_mut]
  | some p =>
    simp [leave_parked_list, expected, RustQueueLeave.core.option.Option.as_deref_mut,
      core.ops.deref.DerefMutBoxInst, alloc.boxed.Box.deref_mut, status_refines]
    have guard : (if r.pacer_armed then ok false else
        if running g.next_emission.status then
          if r.next_psn.val < r.pacer.total_bytes.val then
            ok (decide (r.snd_una.val < r.pacer.total_bytes.val))
          else ok false
        else ok false) = ok (keep g r) := by
      simp [keep, unfinished]
      split_ifs <;> simp_all
    rw [guard, bind_ok]
    split
    · rfl
    · simp only [lift, bind_ok, Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize,
        Aeneas.Std.Array.getElem?_Usize_eq, core.convert.num.FromUsizeU8.from_val_eq]
      cases p.pause_parked.val[priority.val]? <;>
        simp [remove_refines, update, Aeneas.Std.Array.set]

def positions (p : HostPfcState) (priority : Nat) : List Usize :=
  (p.pause_parked.val[priority]?).getD []

theorem leave_parked_list_membership (p : HostPfcState) (priority : U8) (pos : Usize)
    (g : FlowGeneratorState) (r : RoceGenerator) (valid : priority.val < 8)
    (distinct : (positions p priority.val).Nodup) :
    ∃ out, leave_parked_list (some p) priority pos g r = ok (some out) ∧
      (∀ k x, x ∈ positions out k ↔
        x ∈ positions p k ∧ (k ≠ priority.val ∨ x ≠ pos ∨ keep g r = true)) := by
  rw [leave_parked_list_refines, expected]
  have len : p.pause_parked.val.length = 8 := p.pause_parked.property
  have hc : priority.val < p.pause_parked.val.length := by omega
  by_cases remains : keep g r
  · refine ⟨p, by simp [remains], ?_⟩
    simp [remains]
  · refine ⟨update p priority.val ((positions p priority.val).erase pos), ?_, ?_⟩
    · simp [remains, positions, valid]
    · intro k x
      by_cases same : k = priority.val
      · subst k
        have eq : positions (update p priority.val ((positions p priority.val).erase pos))
            priority.val = (positions p priority.val).erase pos := by
          simp only [positions, update, Aeneas.Std.Array.from_val, List.getElem?_set,
            ite_eq_left hc, _root_.ite_true, Option.getD_some]
        rw [eq, distinct.mem_erase_iff]
        simp [remains, and_comm]
      · have eq : positions (update p priority.val ((positions p priority.val).erase pos)) k =
            positions p k := by
          simp only [positions, update, Aeneas.Std.Array.from_val, List.getElem?_set,
            ite_eq_right (Ne.symm same)]
        rw [eq]
        simp [same]

end QueueLeaveProof
