import Proof.Nvls.Waits

/-! All successful actions are ordered, including the compute slot.
The first failing action identifies the rank, stripe and failed check. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof

def Refuses (p : Profile) (ent : Entries) (e : Action) : Prop :=
  (e.entry = true ∧ ent (e.source p) = .Err ()) ∨
    (e.isTimer = true ∧ ∃ w, ent (e.source p) = .Ok w ∧
      U64.max < w.2.2.val + payload p (e.inbound p))

abbrev Answer := core.result.Result (List Flow) Unit

inductive Emits (p : Profile) (a : Rail) (key : Key) (S : U64) (stamp : Stamp)
    (ent : Entries) : List Action → List Flow → Answer → Prop
  | nil {fs} : Emits p a key S stamp ent [] fs (.Ok fs)
  | push {e es fs f res} : Emitted p a key S stamp ent e f →
      Emits p a key S stamp ent es (fs ++ [f]) res →
      Emits p a key S stamp ent (e :: es) fs res
  | refuse {e es fs} : Refuses p ent e → Emits p a key S stamp ent (e :: es) fs (.Err ())

variable {p : Profile} {a : Rail} {key : Key} {S : U64} {stamp : Stamp} {ent : Entries}
    {e : Action} {es ts : List Action} {f : Flow} {xs ys : List Flow} {res : Answer}

theorem Emits.append_ok (left : Emits p a key S stamp ent es xs (.Ok ys))
    (right : Emits p a key S stamp ent ts ys res) :
    Emits p a key S stamp ent (es ++ ts) xs res := by
  generalize eq : (core.result.Result.Ok ys : Answer) = r at left
  induction left with
  | nil => cases eq; exact right
  | push first _ ih => exact .push first (ih eq)
  | refuse => cases eq

theorem Emits.append_err (left : Emits p a key S stamp ent es xs (.Err ())) :
    Emits p a key S stamp ent (es ++ ts) xs (.Err ()) := by
  generalize eq : (core.result.Result.Err () : Answer) = r at left
  induction left with
  | nil => cases eq
  | push first _ ih => exact .push first (ih eq)
  | refuse why => exact .refuse why

theorem Emits.success (run : Emits p a key S stamp ent es xs (.Ok ys)) :
    ∃ fs, ys = xs ++ fs ∧ List.Forall₂ (Emitted p a key S stamp ent) es fs := by
  generalize eq : (core.result.Result.Ok ys : Answer) = r at run
  induction run with
  | nil => cases eq; exact ⟨[],(List.append_nil _).symm,.nil⟩
  | push first _ ih =>
    obtain ⟨fs,forms,paired⟩ := ih eq
    rw [List.append_assoc,List.singleton_append] at forms
    exact ⟨_,forms,.cons first paired⟩
  | refuse => cases eq

theorem Emits.length (run : Emits p a key S stamp ent es xs (.Ok ys)) :
    ys.length = xs.length + es.length := by
  obtain ⟨fs,rfl,paired⟩ := run.success
  rw [List.length_append,paired.length_eq]

theorem Emitted.allowed (row : Emitted p a key S stamp ent e f) : ¬ Refuses p ent e := by
  obtain ⟨w,wait,_⟩ := row
  cases e with
  | send j r => simp [Refuses,Action.isTimer,Action.source,show ent r = .Ok w from wait]
  | deliver j r => simp [Refuses,Action.isTimer,Action.entry]
  | reduce j =>
    obtain ⟨base,read,_,_,bytes⟩ := wait
    have fit : base.2.2.val + payload p (p.inputs j) ≤ U64.max := by rw [← bytes];scalar_tac
    simp [Refuses,Action.isTimer,Action.source,Action.inbound,read,fit]

theorem Emits.failure (run : Emits p a key S stamp ent es xs (.Err ())) :
    ∃ before e after, es = before ++ e :: after ∧
      (∀ x ∈ before, ¬ Refuses p ent x) ∧ Refuses p ent e := by
  generalize eq : (core.result.Result.Err () : Answer) = r at run
  induction run with
  | nil => cases eq
  | @push x _ _ _ _ first _ ih =>
    obtain ⟨before,e,after,rfl,good,bad⟩ := ih eq
    refine ⟨x::before,e,after,rfl,?_,bad⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact first.allowed
    · exact good _ mem
  | refuse why => exact ⟨[],_,_,rfl,by simp,why⟩

end NvlsCompiler
