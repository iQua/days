import Proof.Pfc.SwitchStart
import Proof.Pfc.HostRoleCompletion

/-! Completion spends exactly the committed payload. Ordinary virtual
time is updated while busy, before the next reservation. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open SwitchRole
open LeanGuard.Days.Semantics

abbrev Finish (T : Type) := core.ops.function.FnOnce T Unit Status
abbrev FinishResult :=
  core.result.Result (Option PayloadId) ExecutionError × Option PayloadId × Bool × U64

variable {T : Type} {finish : Finish T} {ctx : T} {hit : Option (Usize × PayloadId)}
  {m : Pfc.PauseMask} {q : List Traffic}

theorem First.eligible (found : First m (q.map Traffic.waiter) 0 hit) :
    (hit.map Prod.snd).map UScalar.val =
      (Host.eligible m (q.map Traffic.waiter)).map Waiting.payload := by
  have eq := congrArg (Option.map Prod.snd) found
  simpa [Host.eligible, Option.map_map, Function.comp_def] using eq

def CompletionView (e : Event) (p : Port) (busy : Option PayloadId) (departed : U64)
    (answer : Status) (result : FinishResult) : Prop :=
  if busy = some e.payload then
    match answer with
    | .Err err => result = (.Err err, busy, p.ready, departed)
    | .Ok _ =>
      let (status, busy', ready', n) := result
      busy'.map UScalar.val = (release p).busy ∧ ready' = (release p).ready ∧
        if departed.val = maxWord then
          status = .Err (.CounterOverflow e.target) ∧ n = departed
        else ∃ token, status = .Ok token ∧ token.map UScalar.val = completion p ∧
          n.val = departed.val + 1
  else result = (.Err (.UnexpectedTxComplete e.target busy e.payload), busy, p.ready, departed)

private theorem token (found : First m (q.map Traffic.waiter) 0 hit)
    (busy : Option PayloadId) (pending : Bool) (cursor : U64) :
    let p := port m q busy pending cursor
    let eligible := hit.map Prod.snd
    ∃ raw, (if eligible.isSome then if pending then ok (pending, none)
        else ok (true, eligible) else ok (pending, none)) = ok ((release p).ready, raw) ∧
      raw.map UScalar.val = completion p := by
  simp only [release, completion, port, ← found.eligible]
  cases pending <;> cases hit <;> exact ⟨_, rfl, rfl⟩

/-- The discipline is needed only for the matching completion.
An empty eligible list cannot reserve a wake. No counter failure can
erase a newly made reservation. -/
theorem complete_refines (found : First m (q.map Traffic.waiter) 0 hit) (e : Event)
    (busy : Option PayloadId) (pending : Bool) (cursor departed : U64)
    (answer : Status) (work : busy = some e.payload → finish.call_once ctx () = ok answer) :
    ∃ result, pfc.egress.complete finish e (hit.map Prod.snd) busy pending departed ctx =
        ok result ∧ CompletionView e (port m q busy pending cursor) busy departed answer result := by
  cases busy with
  | none => exact ⟨_, rfl, by simp [CompletionView, port]⟩
  | some id =>
    by_cases eq : id = e.payload
    · subst id
      simp only [pfc.egress.complete, ↓reduceIte, work rfl, bind_ok, CompletionView]
      cases answer with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        exact ⟨_, rfl, rfl⟩
      | Ok _ =>
        obtain ⟨raw, reserve, issued⟩ := token found (some e.payload) pending cursor
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.option.Option.is_some, lift]
        conv =>
          enter [1, result, 1, 1, 1]
          tactic => exact reserve
        simp only [bind_ok, uncurry]
        have increment := HostRole.increment departed
        split at increment
        · rename_i overflow
          simp only [increment, core.option.Option.ok_or, bind_ok, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, overflow, ↓reduceIte]
          exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        · rename_i room
          obtain ⟨n, add, step⟩ := increment
          simp only [add, core.option.Option.ok_or, bind_ok, room, ↓reduceIte]
          exact ⟨_, rfl, rfl, rfl, raw, rfl, issued, step⟩
    · simp only [pfc.egress.complete, eq, CompletionView, Option.some.injEq, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩

end PfcControl.Switch
