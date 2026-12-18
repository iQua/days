import Proof.Wakeup.Funs
import Proof.Words
import LeanGuard.Days.LinkReplay
import Batteries.Tactic.OpenPrivate

namespace WakeupProof

open Aeneas Aeneas.Std Result RustWakeup RustWakeup.image RustWakeup.scalar

abbrev Store := Outcome HostState → TransitionState

variable (s : TransitionState) (n : NodeDescriptor)

def claimed (h : HostState) (eligible : Bool) : HostState :=
  { h with tx_ready_pending := h.tx_ready_pending || eligible }

theorem guard_exact (h : HostState) (back : Store) (choice : Option Usize)
    (read : s.host_state_mut n = ok (.Ok h, back))
    (select : s.host_pfc_first_eligible n = ok (.Ok choice)) :
    s.host_pfc_claim_ready n =
      ok (.Ok (choice.isSome && !h.tx_ready_pending), back (.Ok (claimed h choice.isSome))) := by
  simp only [TransitionState.host_pfc_claim_ready, select, read, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    RustWakeup.core.result.Result.Insts.CoreOpsTry.RustWakeup.branch]
  cases choice <;> cases pending : h.tx_ready_pending <;>
    simp [core.option.Option.is_some, pending, claimed] <;> rw [← pending]


theorem guard_error (e : ExecutionError)
    (select : s.host_pfc_first_eligible n = ok (.Err e)) :
    s.host_pfc_claim_ready n = ok (.Err e, s) := by
  rw [TransitionState.host_pfc_claim_ready, select]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Real mutable host lookup after slot resolution. The proof covers both
    active storage variants and the writeback of any new host state. -/
def replace (i : Usize) (h : HostState) : TransitionState :=
  { s with hosts := match s.hosts with
    | .Local x => .Local { x with state := h }
    | .Table t => .Table { t with states := ⟨t.states.slice.set i h⟩ }
    | .Empty => .Empty }

private theorem set_some {α : Type} (xs : List α) (i : Nat) (h : α) :
    xs.set_opt i (some h) = xs.set i h := by
  induction xs generalizing i with
  | nil => simp [List.set_opt]
  | cons _ _ ih => cases i <;> simp [List.set_opt, ih]

theorem borrow (i : Usize) (h : HostState)
    (slot : s.local_state_slot n = ok (.Ok i))
    (present : (View.hosts s.hosts)[i.val]? = some h) :
    ∃ back, s.host_state_mut n = ok (.Ok h, back) ∧
      ∀ h', back (.Ok h') = replace s i h' := by
  simp only [TransitionState.host_state_mut, slot, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases store : s.hosts with
  | Empty => simp [store, View.hosts] at present
  | Local x =>
    have zero : i.val = 0 := by
      have inside := List.getElem?_eq_some_iff.mp present
      simp [View.hosts, store] at inside
      omega
    simp [store, View.hosts, zero] at present
    subst h
    simp only [HostStore.slices_mut, bind_ok, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut,
      Slice.getElem?_Usize_eq, zero,
      RustWakeup.core.option.Option.RustWakeup.ok_or, core.option.Option.ok_or]
    simp [replace, store, Slice.set_opt, zero]
  | Table t =>
    change (View.hosts s.hosts)[i.val]? = some h at present
    rw [store] at present
    change t.states.slice.val[i.val]? = some h at present
    simp only [HostStore.slices_mut, bind_ok, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut,
      Slice.getElem?_Usize_eq, RustWakeup.core.option.Option.RustWakeup.ok_or,
      core.option.Option.ok_or]
    simp [replace, store, Slice.set_opt, present, Slice.set, Slice.setAtNat, set_some]

theorem selector_host (i : Usize) (h : HostState)
    (slot : s.local_state_slot n = ok (.Ok i))
    (present : (View.hosts s.hosts)[i.val]? = some h) :
    s.host_pfc_first_eligible n = View.first s h := by
  cases loc : s.local_node with
  | none =>
    simp [TransitionState.local_state_slot, loc, lift] at slot
    have eq : i.val = n.state_slot.val := by
      subst i
      scalar_tac
    rw [eq] at present
    simp [TransitionState.host_pfc_first_eligible, loc, present]
  | some m =>
    simp [TransitionState.local_state_slot, loc,
      NodeDescriptor.Insts.CoreCmpPartialEqNodeDescriptor.eq,
      event.NodeId.Insts.CoreCmpPartialEqNodeId.eq,
      model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq] at slot
    split_ifs at slot <;> simp_all [TransitionState.host_pfc_first_eligible]
    split at slot <;> simp_all
    subst i
    simp at present
    rename_i hk
    have same : read_discriminant m.kind = read_discriminant n.kind := hk
    simp [same, present]

end WakeupProof
