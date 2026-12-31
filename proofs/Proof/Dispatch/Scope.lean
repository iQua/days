import Proof.Dispatch.Split

/-! # An arm on states reached by earlier calls

The handlers still give the ordinary `Shown` conclusion. An arm that needs a
history, for example to compute the timer of a sender, may use a fact of the
state before its call. The binding supplies it by induction on earlier calls. -/

namespace DispatchProof

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {A X Y : Type} {S : StateFamily} {d : Driver A X Y} {v : View S X}

def HandlesFrom (buf : TimerBuffer d v) (image : SimulationImage S) (body : Body S)
    (marks : Mark) (arm : model.TransitionHandler) (scope : MachineState S → Prop)
    (case : X → RustTime.image.NodeDescriptor → Raw → Prop := fun _ _ _ => True) : Prop :=
  ∀ {x shown before n h a old children slot}, scope before → h = arm → case x n a →
    Synced image v x before → MachineWellFormed image before →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending →
    descriptor n ∈ image.nodes → (descriptor n).id = a.target.val →
    handler h = ((descriptor n).kind, kind a.kind) →
    scalar.state_slot none n = Aeneas.Std.Result.ok (.Ok slot) →
    (v.arena x (descriptor n).kind)[slot.val]? = some (before.localState (descriptor n)) →
    d.ops.dispatch_into x n h a old = Aeneas.Std.Result.ok (.Ok (), shown, children) →
    ∃ seq rows req r, Shown buf image body marks before x shown (descriptor n) h a children seq rows req r

variable {buf : TimerBuffer d v} {image : SimulationImage S} {body : Body S} {marks : Mark}
  {arm : model.TransitionHandler} {scope : MachineState S → Prop}

theorem HandlesAt.from_any (one : HandlesAt buf image body marks arm) : HandlesFrom buf image body marks arm scope :=
  fun _ eq _ => one eq

theorem HandlesFrom.everywhere (one : HandlesFrom buf image body marks arm (fun _ => True)) :
    HandlesAt buf image body marks arm := fun eq => one trivial eq trivial

theorem HandlesCase.from_any {case : X → RustTime.image.NodeDescriptor → Raw → Prop}
    (one : HandlesCase buf image body marks arm case) : HandlesFrom buf image body marks arm scope case :=
  fun _ eq on => one eq on

/-- A guard may be used on either side of the event test. -/
theorem HandlesFrom.split {p : Raw → Prop} {yes no : Body S}
    (one : HandlesFrom (buf.only fun _ _ a => p a) image yes marks arm scope)
    (two : HandlesFrom (buf.only fun _ _ a => ¬p a) image no marks arm scope) :
    HandlesFrom buf image (Split (fun _ a _ => p a) yes no) marks arm scope := by
  intro x shown before n h a old children slot prior eq _ sync wf live mem owner role call read ran
  subst eq
  by_cases is : p a
  · obtain ⟨seq, rows, req, r, S⟩ := one prior rfl trivial sync wf live mem owner role call read
      (Driver.only_runs (on := fun _ _ a => p a) is ran)
    exact ⟨seq, rows, req, r, S.whole (.inl ⟨is, S.op⟩)⟩
  · obtain ⟨seq, rows, req, r, S⟩ := two prior rfl trivial sync wf live mem owner role call read
      (Driver.only_runs (on := fun _ _ a => ¬p a) is ran)
    exact ⟨seq, rows, req, r, S.whole (.inr ⟨is, S.op⟩)⟩

end DispatchProof
