import Proof.Dispatch.OnSpec.HostControl

/-! # Which senders a restart is for

A pause frame that opens a class and a credit return start the parked senders again (`restart_all`). `restarted_pairs` says that a step that
succeeds starts only RoCE pairs and HPCC pairs: `restart_one` returns an error for each other sender. It needs no fact about the sets of
the link. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
  {sel : Option roce_selective.HostSelectiveRoceState} {a : Raw} {stop : U64}

/-- **The shipped code starts only RoCE pairs and HPCC pairs again.** For another sender it returns an error. -/
theorem restarted_pair {g g' : image.FlowGeneratorState} {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    {o : Option (event.PayloadId × U64)} (run : scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records'))
    (other : Unpaired g) : ∃ q, g.kind = .Hpcc q := by
  unfold scalar.pfc.resume.restart_one at run
  obtain ⟨found, _, run⟩ := bound run
  cases found with
  | none =>
    cases kind : g.kind with
    | Roce r => exact absurd kind (other r)
    | Hpcc q => exact ⟨q, rfl⟩
    | _ => rw [kind] at run; cases same run
  | some s =>
    dsimp only at run
    unfold scalar.selective.resume_one at run
    cases kind : g.kind with
    | Roce r => exact absurd kind (other r)
    | _ => rw [kind] at run; cases same run

/-- `restarted_pair` for all restarts of one step. -/
theorem restarted_pairs {ps : List Usize} {l m : List image.FlowGeneratorState} {ts : List (event.PayloadId × U64)}
    (all : Awakens (Calls read a stop sel ctx) ps l m ts) (counted : ∀ g ∈ l, Counted sel g) :
    ∀ p ∈ ps, ∀ g, l[p.val]? = some g → Unpaired g → ∃ q, g.kind = .Hpcc q := by
  induction all with
  | done => nofun
  | @more p ps l m g o g' ts at' one rest ih =>
    obtain ⟨_, _, step⟩ := one
    have kept := (restarted_one (counted g (List.mem_of_getElem? at')) step).1
    intro p' mem h there other
    by_cases here : p.val = p'.val
    · rw [← here] at there
      cases Option.some.inj (at'.symm.trans there)
      exact restarted_pair step other
    · refine ih (fun x mem => ?_) p' ((List.mem_cons.mp mem).resolve_left fun eq => here (by rw [eq])) h (by rwa [List.getElem?_set_ne here]) other
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      exacts [counted x mem, kept.counted]

end DispatchProof.OnSpec
