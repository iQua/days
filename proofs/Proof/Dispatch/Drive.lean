import Proof.Dispatch.Drains
import Proof.Dispatch.ExecutionSpec

/-! # Recovering the call log from the extracted Scalar control flow

The fixed point induction reasons about returns, without a fuel bound
or a progress axiom. Both the ordinary and capture paths are included.
A callback receives the post-handler state and the very slice inserted
into the queue. Its mutable environment is carried to its next call. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live EventProof

abbrev Timers := alloc.vec.Vec scalar.SupersededTimer
abbrev ObservationArgs (X : Type) := X × Raw × Slice Raw

/-- Static parameters of one invocation. X is the transition state
    and Y is the observer's private state. -/
structure Driver (A X Y : Type) where
  hot : Bool
  copy : core.marker.Copy A
  ops : scalar.ScalarDispatch X
  callback : core.ops.function.FnMut Y (ObservationArgs X) Unit
  nodes : Slice image.NodeDescriptor
  stop : U64
  horizon : Option U64

variable {H M A X Y : Type} (c : Containers H M A) (d : Driver A X Y)

def Driver.cut (d : Driver A X Y) : Option Nat := d.horizon.map (fun n => n.val)

def execute (q : Queue H M) (x : X) (y : Y) :=
  scalar.drive d.hot c.store.heap c.store.map c.search.ops d.ops c.storage d.callback
    d.copy c.alloc q d.nodes d.stop d.horizon x y c.env

theorem same_pop (q : Queue H M) :
    fel.ScalarFutureEvents.pop c.store.heap c.store.map c.storage q =
      fel.ScalarFutureEvents.pop_hot c.store.heap c.store.map c.storage q := by
  cases q <;> rfl

/-- The guard on the value returned by peek. No successor operation on
    the inclusive stop, even when it is the largest timestamp. -/
theorem drive_guard (time : Option U64) :
    core.option.Option.is_some_and
      (scalar.drive.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool d.hot c.store.heap
        c.store.map c.search.ops d.ops c.storage d.callback d.copy c.alloc) time
      (d.stop, d.horizon) = ok (time.any (fun n => within d.stop.val d.cut n.val)) := by
  cases time with
  | none => rfl
  | some t =>
    cases h : d.horizon <;>
      simp [core.option.Option.is_some_and,
        scalar.drive.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
        scalar.drive.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
        core.option.Option.is_none_or, within, Driver.cut, h, UScalar.le_equiv, UScalar.lt_equiv]
    all_goals split <;> simp_all

/-- Ghost snapshots at the callback and just before inserting its slice.
    The two queue values let the memory contracts refer only to live storage. -/
structure Visit (H M X : Type) where
  queue : Queue H M
  residual : Queue H M
  shown : X
  parent : Raw
  children : Children

def Visit.args (v : Visit H M X) : ObservationArgs X :=
  (v.shown, v.parent, v.children.deref)

def Visit.view (v : Visit H M X) : DispatchSpec.Observation :=
  (project c.marks v.parent, v.children.val.map (project c.marks))

/-- Raw calls only. No representation relation, handler specification,
    callback purity, single-timer bound or well-formedness premise. -/
inductive Calls :
    Queue H M → X → Y → Children → Timers →
    List (Visit H M X) → Queue H M → X → Prop
  | done {q x y old timers}
      (guard : Check c q d.stop.val d.cut false) :
      Calls q x y old timers [] q x
  | step {q x y old timers a popped node h shown children y' next requests mid out rest last final}
      (guard : Check c q d.stop.val d.cut true)
      (pop : Pop c q a popped)
      (target : scalar.dispatch_target d.nodes a = ok (.Ok (node, h)))
      (dispatch : d.ops.dispatch_into x node h a old = ok (.Ok (), shown, children))
      (observe : d.callback.call_mut y (shown, a, children.deref) = ok ((), y'))
      (take : d.ops.take_timers_into shown timers = ok (next, requests))
      (retire : Retirements c popped requests.val mid)
      (insert : Drain c mid children.val out)
      (tail : Calls out next y' children requests rest last final) :
      Calls q x y old timers (⟨q, mid, shown, a, children⟩ :: rest) last final

/-- Thread the observer's private state through exactly these calls.
    The production loop discards the final observer value. -/
inductive Observed : Y → List (ObservationArgs X) → Prop
  | done (y) : Observed y []
  | more {y row y' tail} (call : d.callback.call_mut y row = ok ((), y'))
      (rest : Observed y' tail) : Observed y (row :: tail)

theorem Calls.observed {c : Containers H M A} {d : Driver A X Y}
    {q x y old ts log last final} (calls : Calls c d q x y old ts log last final) :
    Observed d y (log.map Visit.args) := by
  induction calls with
  | done => exact .done _
  | step _ _ _ _ observe _ _ _ _ ih => exact .more observe ih

section
open Lean.Order

/-- An actual return belongs to a finite unfolding, by the chain
    supremum rule for the extracted result monad. -/
private def Success {α β : Type} (post : β → Prop) (pack : β → α) (m : Result α) : Prop :=
  ∀ v, m = ok (pack v) → post v

section
unseal Result
private theorem admissible_success {α β : Type} (post : β → Prop) (pack : β → α) :
    admissible (Success post pack) := by
  intro chain hc ih v eq
  exact ih _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc eq) v rfl
end

private theorem admissible_result {α β γ : Type} (x : γ) (post : β → Prop) (pack : β → α) :
    admissible (fun f : γ → Result α => Success post pack (f x)) :=
  admissible_apply (fun _ => Success post pack) x (admissible_success post pack)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

private abbrev Recovers (q : Queue H M) (x : X) (y : Y) (old : Children) (timers : Timers) :=
  Success (fun z : Queue H M × X => ∃ log, Calls c d q x y old timers log z.1 z.2)
    (fun z => (core.result.Result.Ok (E := scalar.ExecutionError) (), z))

set_option maxHeartbeats 2000000 in
private theorem drive_loop : ∀ q x y old timers, Recovers c d q x y old timers
    (scalar.drive_loop d.hot c.store.heap c.store.map c.search.ops d.ops c.storage d.callback
      d.copy c.alloc q d.nodes d.stop d.horizon x y c.env old timers) := by
  refine scalar.drive_loop.fixpoint_induct d.hot c.store.heap c.store.map c.search.ops
    d.ops c.storage d.callback d.copy c.alloc d.nodes d.stop d.horizon c.env
    (fun loop => ∀ q x y old ts, Recovers c d q x y old ts (loop q x y old ts)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_result _ _ _ | apply admissible_pi; intro)
  · intro loop ih q x y old ts z ran
    obtain ⟨t, peek, ran⟩ := success_bind ran
    rw [drive_guard c d, bind_ok] at ran
    cases guard : t.any (fun n => within d.stop.val d.cut n.val) with
    | false =>
      simp only [guard, Bool.false_eq_true, ↓reduceIte] at ran
      have eq : (q, x) = z := congrArg Prod.snd (ok_injective ran)
      subst z
      exact ⟨[], .done ⟨t, peek, guard⟩⟩
    | true =>
      simp only [guard, ↓reduceIte, same_pop c, ite_self] at ran
      obtain ⟨_, swap, ran⟩ := success_bind ran
      obtain ⟨⟨r, popped⟩, pop, swap⟩ := success_bind swap
      cases ok_injective swap
      cases r with
      | Err => simp [uncurry] at ran
      | Ok event =>
        cases event with
        | none => simp [uncurry, core.option.Option.expect] at ran
        | some a =>
          simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
            core.option.Option.expect, ofOption, bind_ok] at ran
          obtain ⟨r, resolve, ran⟩ := success_bind ran
          rcases r with (⟨node, h⟩ | err)
          case Err => simp at ran
          simp only [bind_ok] at ran
          obtain ⟨⟨r, shown, children⟩, dispatch, ran⟩ := success_bind ran
          cases r with
          | Err => simp [uncurry] at ran
          | Ok =>
            simp only [uncurry, bind_ok] at ran
            obtain ⟨⟨_, y'⟩, observe, ran⟩ := success_bind ran
            obtain ⟨⟨next, requests⟩, take, ran⟩ := success_bind ran
            obtain ⟨⟨r, mid⟩, retire, ran⟩ := success_bind ran
            cases r with
            | Err => simp [uncurry] at ran
            | Ok =>
              simp only [uncurry, bind_ok] at ran
              obtain ⟨⟨r, out⟩, insert, ran⟩ := success_bind ran
              cases r with
              | Err => simp [uncurry] at ran
              | Ok =>
                simp only [uncurry, bind_ok] at ran
                obtain ⟨log, tail⟩ := ih out next y' children requests z ran
                have removed := retired c popped mid requests.deref retire
                have added := inserted c d.copy mid out children.deref insert
                simp only [alloc.vec.Vec.deref, Slice.from_val] at removed added
                exact ⟨_, .step ⟨t, peek, guard⟩ pop resolve dispatch observe take removed added tail⟩
end

theorem recover {q last : Queue H M} {x final : X} {y : Y}
    (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log, Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer)
      log last final :=
  drive_loop c d q x y _ _ (last, final) ran

end DispatchProof
