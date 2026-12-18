import Proof.Stage.Funs
import LeanGuard.Days.CollectiveEventLog

namespace StageProof

open Aeneas Aeneas.Std Result
open RustStage.image RustStage.stage_index
open LeanGuard.Days.CollectiveEventLog

def count : StagePredecessors → Nat
  | .None => 0
  | .One _ => 1
  | .Join _ n => n.val

theorem count_refines (p : StagePredecessors) :
    ∃ n, p.count = ok n ∧ n.val = count p := by
  cases p <;> exact ⟨_, rfl, rfl⟩

theorem one_refines (p : StagePredecessors) :
    p.one = ok (match p with | .One f => some f | _ => none) := by
  cases p <;> rfl

theorem local_complete_refines (d : StageDependencies) :
    d.local_complete = ok (decide (d.local_completed.val = count d.local)) := by
  obtain ⟨n, en, vn⟩ := count_refines d.local
  simp only [StageDependencies.local_complete, en, bind_ok, UScalar.eq_equiv, vn]

theorem inbound_complete_refines (d : StageDependencies) :
    d.inbound_complete = ok (decide (d.inbound_bytes_received.val = d.inbound_predecessor_bytes.val)) := by
  simp only [StageDependencies.inbound_complete, UScalar.eq_equiv]

def ready (d : StageDependencies) : Bool :=
  decide (d.local_completed.val = count d.local) &&
  decide (d.inbound_bytes_received.val = d.inbound_predecessor_bytes.val)

theorem prerequisites_refine (d : StageDependencies) :
    d.prerequisites_complete = ok (ready d) := by
  simp only [StageDependencies.prerequisites_complete, local_complete_refines, bind_ok,
    inbound_complete_refines, ready]
  cases decide (d.local_completed.val = count d.local) <;> rfl

theorem releasable_refines (stage : Option CollectiveStage) :
    releasable stage = ok (stage.any fun s => !s.activated && ready s.dependencies) := by
  cases stage with
  | none => rfl
  | some s =>
    simp only [releasable, core.option.Option.is_some_and,
      releasable.closure.Insts.CoreOpsFunctionFnOnceTupleCollectiveStageBool.call_once,
      prerequisites_refine, Option.any_some]
    cases s.activated <;> rfl

theorem stage_at_refines (stages : Slice (Option CollectiveStage)) (i : Usize) :
    stage_at stages i = ok (stages.val[i.val]?.join) := by
  have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option CollectiveStage))
      stages i = ok stages.val[i.val]? := by
    simp [core.slice.Slice.get, core.slice.index.Usize.get]
  simp only [stage_at, hg, bind_ok]
  cases stages.val[i.val]? <;> simp only [RustStage.core.option.OptionShared0T.copied,
    RustStage.core.option.OptionOption.flatten, bind_ok] <;> rfl

/-- The image stores empty and singleton predecessor lists inline. A join
    must describe at least two entries (validate.rs:5031–5043). The two
    projections below inspect only its length, never its offset or contents. -/
def SamePredecessors (p : StagePredecessors) (flows : List Nat) : Prop :=
  match p with
  | .None => flows = []
  | .One id => flows = [id.val]
  | .Join _ n => flows.length = n.val ∧ 2 ≤ n.val

private def singleton : List Nat → Option Nat
  | [f] => some f
  | _ => none

private theorem predecessor_projection (p : StagePredecessors) (flows : List Nat)
    (h : SamePredecessors p flows) :
    ∃ n i, p.count = ok n ∧ p.one = ok i ∧ n.val = flows.length ∧
      i.map UScalar.val = singleton flows := by
  cases p with
  | None =>
    change flows = [] at h
    subst flows
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | One f =>
    change flows = [f.val] at h
    subst flows
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | Join first n =>
    obtain ⟨hlen, hjoin⟩ := h
    refine ⟨n, none, rfl, rfl, hlen.symm, ?_⟩
    match flows with
    | [] | [_] => simp at hlen; omega
    | _ :: _ :: _ => rfl

theorem predecessors_refine (d : StageDependencies) (r : Row)
    (hl : SamePredecessors d.local r.localPredecessors)
    (hi : SamePredecessors d.inbound r.inboundPredecessors) :
    ∃ ln li inb ii, d.local.count = ok ln ∧ d.local.one = ok li ∧
      d.inbound.count = ok inb ∧ d.inbound.one = ok ii ∧
      ln.val = r.localPredecessors.length ∧ li.map UScalar.val = r.localOne ∧
      inb.val = r.inboundPredecessors.length ∧ ii.map UScalar.val = r.inboundOne := by
  obtain ⟨ln, li, eln, eli, vln, vli⟩ := predecessor_projection _ _ hl
  obtain ⟨inb, ii, ein, eii, vin, vii⟩ := predecessor_projection _ _ hi
  exact ⟨ln, li, inb, ii, eln, eli, ein, eii, vln, vli, vin, vii⟩

end StageProof
