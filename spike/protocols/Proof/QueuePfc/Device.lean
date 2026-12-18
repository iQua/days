import Proof.QueuePfc.Controller

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image
open RustQueuePfc.device_pfc (PfcRow)
open LeanGuard.Days.Semantics.Pfc

def hostView (x : Option HostPfcState) : Option HostPfcState :=
  x.filter (fun s => s.credit.isNone)

theorem host_access_refines (q : HostState) :
    q.pfc_state = ok (hostView q.pfc) := by
  simp only [HostState.pfc_state, RustQueuePfc.core.option.Option.as_deref,
    RustQueuePfc.core.option.Option.filter, hostView]
  cases q.pfc with
  | none => simp only [bind_ok]; rfl
  | some s =>
    simp only [core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref,
      HostState.pfc_state.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1HostPfcStateBool.call_once,
      HostPfcState.is_pfc, bind_ok, Option.filter]
    have same : core.option.Option.is_none s.credit = s.credit.isNone := by
      cases s.credit <;> rfl
    rw [same, apply_ite ok]

theorem host_picked_iff (q : HostState) (s : HostPfcState) :
    q.pfc_state = ok (some s) ↔ q.pfc = some s ∧ s.credit = none := by
  rw [host_access_refines, Result.ok.injEq]
  simp [hostView, Option.filter_eq_some_iff]

theorem host_mode_refines (s : HostPfcState) :
    s.is_pfc = ok s.credit.isNone ∧ s.has_credit = ok (!s.credit.isNone) := by
  simp only [HostPfcState.is_pfc, HostPfcState.has_credit]
  cases s.credit <;> exact ⟨rfl, rfl⟩

/-- The Rust row type, the state selectors and the pause predicates
    are extracted. The row matches below model device_pfc.rs:196–215.
    The two methods on the borrowed row itself did not translate. -/
def inlinePaused : PfcRow → Result Sets
  | .Switch q => do
    let pfc ← q.pfc_state
    let s ← core.option.Option.expect pfc (toStr "a PFC row")
    ok s.paused_by_controller
  | .Host q => do
    let pfc ← q.pfc_state
    let s ← core.option.Option.expect pfc (toStr "a PFC row")
    ok s.paused_by_controller

def inlineCount : PfcRow → Result Usize
  | .Switch q => do
    let pfc ← q.pfc_state
    ok ((pfc.map (fun s => s.ingresses.len)).getD 0#usize)
  | .Host _ => ok 0#usize

def rowState : PfcRow → Option (Sets × Usize)
  | .Switch q => (view q.pfc).map (fun s => (s.paused_by_controller, s.ingresses.len))
  | .Host q => (hostView q.pfc).map (fun s => (s.paused_by_controller, 0#usize))

theorem row_access_refines (r : PfcRow) :
    inlineCount r = ok ((rowState r).map Prod.snd |>.getD 0#usize) ∧
    inlinePaused r = Result.ofOption ((rowState r).map Prod.fst) .panic := by
  cases r with
  | Switch q =>
    simp only [inlineCount, inlinePaused, rowState, (switch_access_refines q).1,
      core.option.Option.expect, bind_ok]
    cases view q.pfc <;> simp [Result.ofOption]
  | Host q =>
    simp only [inlineCount, inlinePaused, rowState, host_access_refines,
      core.option.Option.expect, bind_ok]
    cases hostView q.pfc <;> simp [Result.ofOption]

/-- Scalar lookup through the actual selectors and indexed pause functions. -/
def scalarBlocked (r : PfcRow) (i : U8) : Result Bool := do
  match r with
  | .Switch q =>
    let state ← q.pfc_state
    let s ← core.option.Option.expect state (toStr "a PFC row")
    s.is_paused (slot i)
  | .Host q =>
    let state ← q.pfc_state
    let s ← core.option.Option.expect state (toStr "a PFC row")
    s.is_paused (slot i)

theorem row_blocked_refines (r : PfcRow) (i : U8) :
    scalarBlocked r i = (do
      let sets ← inlinePaused r
      blocked sets i) := by
  cases r with
  | Switch q =>
    simp only [scalarBlocked, inlinePaused, (switch_access_refines q).1,
      core.option.Option.expect, bind_ok]
    cases view q.pfc <;> simp [Result.ofOption, switch_paused_refines]
  | Host q =>
    simp only [scalarBlocked, inlinePaused, host_access_refines,
      core.option.Option.expect, bind_ok]
    cases hostView q.pfc <;> simp [Result.ofOption, host_paused_refines]

theorem row_eligibility_refines (r : PfcRow) (sets : Sets) (count : Usize)
    (active : rowState r = some (sets, count)) (mask : PauseMask) (same : reflects sets mask)
    (i : U8) (h : i.val < 8) :
    inlineCount r = ok count ∧ inlinePaused r = ok sets ∧
      scalarBlocked r i = ok (!eligible mask i.val) := by
  obtain ⟨count_eq, sets_eq⟩ := row_access_refines r
  simp only [active, Option.map_some, Option.getD_some, Result.ofOption] at count_eq sets_eq
  refine ⟨count_eq, sets_eq, ?_⟩
  rw [row_blocked_refines, sets_eq, bind_ok]
  simp [blocked, h, eligible, same i h, names]

end QueuePfcProof
