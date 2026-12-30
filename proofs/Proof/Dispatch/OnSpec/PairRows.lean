import Proof.Dispatch.OnSpec.PairStands
import Proof.Dispatch.PairFrame

/-! # The row of a pair before and after one step

The generator and the recovery row both name the same flow after a step.
NSCC stores its controller beside the row. Neither table changes at other flows. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime Completion HostArm

variable {sel sel' : Option roce_selective.HostSelectiveRoceState} {g g' : image.FlowGeneratorState}

/-- **After the step of the pair of `flow`**: the pair stands, and the records of the other flows are as before. -/
structure Left (flow : event.FlowId) (sel : Option roce_selective.HostSelectiveRoceState) (new : Renewal) : Prop where
  stands : PairStands new.selective new.generator
  own : new.generator.flow = flow
  others : ∀ f, f ≠ flow → recordFor new.selective f = recordFor sel f
  controls : ∀ f, f ≠ flow → controlFor new.selective f = controlFor sel f
  received : ∀ f, receivedFor new.selective f = receivedFor sel f
  receivers : new.selective.map (·.receivers) = sel.map (·.receivers)

/-- Go-back-N, HPCC and Swift write no record. -/
theorem Left.plain {flow : event.FlowId} {new : Renewal} (stands : PairStands new.selective new.generator) (own : new.generator.flow = flow)
    (same : new.selective = sel) : Left flow sel new :=
  ⟨stands, own, fun _ _ => by rw [same], fun _ _ => by rw [same], fun _ => by rw [same], by rw [same]⟩

theorem Left.pair {flow : event.FlowId} {new : Renewal} {s c}
    (write : WrotePair sel new.selective flow s c) (own : new.generator.flow = flow)
    (stands : PairStands new.selective new.generator) : Left flow sel new :=
  ⟨stands, own, write.others, write.controls, write.received, write.receivers⟩

theorem Left.recovery {flow : event.FlowId} {new : Renewal} {s r}
    (write : WrotePair sel new.selective flow s none) (own : new.generator.flow = flow)
    (stands : SelectiveProof.Stands new.generator r s) : Left flow sel new :=
  .pair write own (.selective (own ▸ write.record) (own ▸ write.control) stands)

theorem Left.nscc {flow : event.FlowId} {new : Renewal} {s r n}
    (write : WrotePair sel new.selective flow s (some n)) (own : new.generator.flow = flow)
    (kind : new.generator.kind = .Roce r) : Left flow sel new :=
  .pair write own (.nscc kind (own ▸ write.record) (own ▸ write.control))

theorem record_none {flow : event.FlowId} {o back} (found : scalar.selective.find_sender_mut sel flow = ok (o, back))
    (record : recordFor sel flow = none) : o = none := by
  cases o with
  | none => rfl
  | some s => cases (recordFor_some found).symm.trans record

theorem record_some {flow : event.FlowId} {s c o back}
    (found : scalar.selective.find_sender_mut sel flow = ok (o, back))
    (record : recordFor sel flow = some s) (control : controlFor sel flow = c) : o = some (s, c) := by
  cases o with
  | none => cases (recordFor_none found).symm.trans record
  | some pair =>
    obtain ⟨t, ctrl⟩ := pair
    cases (recordFor_some found).symm.trans record
    cases (controlFor_some found).symm.trans control
    rfl

/-- What the engine writes back for a pair without a record. -/
theorem written_none {flow : event.FlowId} {back} (found : scalar.selective.find_sender_mut sel flow = ok (none, back)) :
    back none = sel := absent_unchanged found

/-- The new record and its controller are those of this flow. -/
theorem written_some {flow : event.FlowId} {s s' : roce_selective.RoceSelectiveSenderState} {c c' back}
    (found : scalar.selective.find_sender_mut sel flow = ok (some (s, c), back)) (same : s'.flow = s.flow)
    (shape : c'.isSome = c.isSome) (wrote : back (some (s', c')) = sel') :
    WrotePair sel sel' flow s' c' := wrote ▸ found_before found same shape

open Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- Every successful frame keeps the two names and the kind of the controller.
    This is independent of the amount of data the sender may still send. -/
theorem frame_rows {r r' : image.RoceGenerator} {s s' : Record} {ctrl ctrl' : Option nscc.NsccSender}
    {c : scalar.host.pair.Context} {link : image.LinkDescriptor} {rows rows' : scalar.host.RoceRows} {f : scalar.host.pair.Frame}
    {next sourced next' sourced' : U64}
    (run : scalar.host.pair.selective_frame c g r s ctrl next sourced link rows =
      ok (.Ok f, g', r', s', ctrl', next', sourced', rows')) :
    g'.flow = g.flow ∧ g'.kind = .Roce r' ∧ s'.flow = s.flow ∧ ctrl'.isSome = ctrl.isSome := by
  unfold scalar.host.pair.selective_frame at run
  obtain ⟨before, _, run⟩ := bound run
  obtain ⟨⟨res, g1, r1, t1, n1, s1⟩, emit, run⟩ := bound run
  dsimp only [uncurry] at run
  cases res with
  | Err e => simp at run
  | Ok val =>
  obtain ⟨e, timer⟩ := val
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨se, b⟩, freed, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨o, dc⟩, phase, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨res, ending, run⟩ := bound run
  cases res with
  | Err e => simp at run
  | Ok val1 =>
  simp only [bind_ok] at run
  obtain ⟨⟨ctrl1, put⟩, framed, run⟩ := bound run
  have shape : ∀ c', (put c').isSome = ctrl.isSome := by
    cases ctrl with
    | none => cases same framed; exact fun _ => rfl
    | some _ =>
      unfold scalar.selective.framed at framed
      obtain ⟨_, _, framed⟩ := bound framed
      obtain ⟨_, _, framed⟩ := bound framed
      cases same framed; exact fun _ => rfl
  dsimp only [uncurry] at run
  obtain ⟨⟨res, g2, r2, ctrl2⟩, settle, run⟩ := bound run
  dsimp only [uncurry] at run
  cases res with
  | Err e => simp at run
  | Ok tick =>
  simp only [bind_ok] at run
  obtain ⟨o1, _, run⟩ := bound run
  obtain ⟨data, built, run⟩ := bound run
  cases same run
  obtain ⟨_, _, _, kind, S⟩ := selective_settles settle
  have names : g1.flow = g.flow ∧ s'.flow = s.flow := by
    refine (?_ : Holds (scalar.selective.emit _ _ _ _ _ _ _ _ _) fun v =>
      v.2.1.flow = g.flow ∧ v.2.2.2.1.flow = s.flow) _ emit
    unfold scalar.selective.emit
    unwind
    all_goals exact ⟨rfl, rfl⟩
  exact ⟨S.flow.trans names.1, kind, names.2, shape _⟩

end DispatchProof.OnSpec
