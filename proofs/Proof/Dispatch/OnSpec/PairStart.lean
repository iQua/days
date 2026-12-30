import Proof.Dispatch.OnSpec.PairStands
import Proof.Dispatch.PairRelease
import Proof.Roce.Release
import Proof.Selective.Release

/-! # The start of a queue pair

When the collective stage of a queue pair starts, the pair becomes the first state of its specification, and it gets a tick at
once. The tick puts the pair at the card of its host. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {sel : Option roce_selective.HostSelectiveRoceState} {g g' : image.FlowGeneratorState}

/-- **The pair `g` starts at `now`** and becomes `g'`: the sender of its specification that starts then. -/
inductive PairStarts (sel : Option roce_selective.HostSelectiveRoceState) (now : U64) (g g' : image.FlowGeneratorState) : Prop
  | goBackN {r r'} (kind : g.kind = .Roce r) (kind' : g'.kind = .Roce r') (record : recordFor sel g.flow = none)
      (state : RoceProof.senderState g' r' = LeanGuard.Days.Roce.initialSender now.val)
      (same : RoceProof.senderConfig r' = RoceProof.senderConfig r ∧ RoceProof.rate r' = RoceProof.rate r)
  | selective {r r' s} (kind : g.kind = .Roce r) (kind' : g'.kind = .Roce r') (record : recordFor sel g.flow = some s)
      (state : SelectiveProof.selectiveSenderState g' r' s = LeanGuard.Days.RoceSelective.initialSender now.val false)
      (same : SelectiveProof.conf r' s = SelectiveProof.conf r s ∧ RoceProof.rate r' = RoceProof.rate r)
  | hpcc {q q'} (kind : g.kind = .Hpcc q) (kind' : g'.kind = .Hpcc q')
      (state : ∀ history, HpccProof.senderOf g' q' history = (HpccProof.senderOf g q history).start now.val)
      (same : HpccProof.flowOf q' = HpccProof.flowOf q)

/-- **A pair that starts takes the start of its specification**, and from then on it stands. Its first tick is due at once. -/
theorem PairFresh.starts {host : event.NodeId} {now : U64} {child : Option scalar.ChildEmission} (fresh : PairFresh sel g)
    (run : startTick g host now = ok (child, g')) (some' : child ≠ none) :
    PairStarts sel now g g' ∧ PairStands sel g' ∧ g'.flow = g.flow ∧
      ∃ token, scalar.card.token g = ok (some token) ∧ child = some ⟨host, .PacingTimer, token, now⟩ := by
  have own : g'.flow = g.flow := by
    unfold startTick scalar.stage.start_roce at run
    cases kind : g.kind <;> simp only [kind, scalar.selective.find_sender_mut, bind_ok, uncurry] at run <;>
      cases same run <;> rfl
  have run := startTick_none run
  cases fresh with
  | goBackN kind record state ready fresh =>
    obtain ⟨r', kind', stands, view, same1, same2, is⟩ := RoceProof.release_refines kind state ready fresh run
    exact ⟨.goBackN kind kind' record view ⟨same1, same2⟩, .goBackN (own ▸ record) stands, own, _, by simp [scalar.card.token, kind], is⟩
  | selective kind record state timer ready fresh =>
    obtain ⟨r', kind', stands, view, same1, same2, is⟩ := SelectiveProof.release_refines kind state timer ready fresh run
    refine ⟨.selective kind kind' record view ⟨same1, same2⟩, ?_, own, _, by simp [scalar.card.token, kind], is⟩
    cases control : controlFor sel g'.flow with
    | none => exact .selective (own ▸ record) control stands
    | some _ => exact .nscc kind' (own ▸ record) control
  | hpcc kind state fresh =>
    obtain ⟨q', kind', stands, view, same1, is⟩ := HpccProof.release_refines kind state fresh run
    refine ⟨.hpcc kind kind' (fun history => ?_) same1, .hpcc stands, own, _, by simp [scalar.card.token, kind], is⟩
    simp only [scalar.stage.start_roce, kind, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl, _⟩ := run
    cases kind'
    rfl
  | swift kind =>
    simp only [scalar.stage.start_roce, kind, ok.injEq, Prod.mk.injEq] at run
    exact absurd run.1.symm some'

end DispatchProof.OnSpec
