import Proof.Dispatch.HostTimeout

/-! # The Go-back-N timeout on the shipped code

`roceQp` is Go-back-N's part of the arm. It names the shipped functions in the
order in which the handler calls them. `roceQp_refines` then replaces them by
the specification: `RoceProof.host_timeout_refines` proves the same calls
against the RoCE state machine. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or lift

/-- **The Go-back-N timeout of one pair.** The controller applies its instants up to now. Then the pair rewinds, and its
    pacer waits again for the time since its last frame. -/
def roceQp : Qp := fun net flow sel _ g a out =>
  ∃ r, g.kind = .Roce r ∧
    match out with
    | none => scalar.qp.live_timeout g r a = ok false
    | some new => scalar.qp.live_timeout g r a = ok true ∧
      ∃ row ctrl deadline r1,
        scalar.pfc.host.phase_one a flow false false r.controller = ok (row, ctrl) ∧
        scalar.qp.timeout g { r with controller := ctrl } flow a.key.time_ns net.stop_time_ns =
          ok (.Ok (deadline, new.tick), new.generator, r1) ∧
        new.selective = sel ∧ new.deadline = some deadline

theorem roceQp_unique {net : image.SimulationImage} {flow : event.FlowId} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : roceQp net flow sel position g a out)
    (right : roceQp net flow sel position g a out') : out = out' := by
  obtain ⟨r, kind, left⟩ := left
  obtain ⟨r', kind', right⟩ := right
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  cases out with
  | none =>
    cases out' with
    | none => rfl
    | some _ => exact absurd (same (left.symm.trans right.1)) (by simp)
  | some new =>
  cases out' with
  | none => exact absurd (same (left.1.symm.trans right)) (by simp)
  | some new' =>
  obtain ⟨_, row, ctrl, deadline, r1, phase, late, sl, dl⟩ := left
  obtain ⟨_, row', ctrl', deadline', r1', phase', late', sl', dl'⟩ := right
  cases same (phase.symm.trans phase')
  have e3 := same (late.symm.trans late')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
  obtain ⟨⟨rfl, tick⟩, generator, _⟩ := e3
  cases new; cases new'
  simp_all

/-! ## The trace flag changes only the records -/

private theorem phase_quiet {a : Raw} {flow : event.FlowId} {full frozen : Bool}
    {c ctrl : dcqcn.DcqcnController} {row : Option dcqcn.DcqcnTransitionRecord}
    (run : scalar.pfc.host.phase_one a flow full frozen c = ok (row, ctrl)) :
    scalar.pfc.host.phase_one a flow false frozen c = ok (none, ctrl) := by
  unfold scalar.pfc.host.phase_one at run ⊢
  obtain ⟨b, lifted, run⟩ := bound run
  obtain ⟨⟨o, c1⟩, step, run⟩ := bound run
  rw [lifted, bind_ok, step, bind_ok]
  cases o with
  | none => cases same run; rfl
  | some p =>
    simp only [Bool.false_eq_true, ite_false] at run ⊢
    split at run
    · obtain ⟨b1, _, run⟩ := bound run
      split at run
      · obtain ⟨_, _, run⟩ := bound run
        cases same run; rfl
      · cases same run; rfl
    · cases same run; rfl

theorem decided_flow {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {need : scalar.card.Need} {now stop : U64} {out}
    (run : scalar.qp.decide g r need now stop = ok (out, g', r')) : g'.flow = g.flow := by
  unfold scalar.qp.decide at run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := bound run
  dsimp only [uncurry] at run
  cases same run; rfl

theorem installed_flow {g g' : image.FlowGeneratorState} {r : image.RoceGenerator}
    (run : scalar.qp.install g r = ok g') : g'.flow = g.flow := by
  unfold scalar.qp.install at run
  obtain ⟨_, _, run⟩ := bound run
  cases same run; rfl

/-- `settle` starts the pacer or lets the pair wait. It keeps the flow. -/
theorem settled_flow {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {now stop : U64} {tick : Option U64}
    (run : scalar.qp.settle g r now stop = ok (.Ok tick, g', r')) : g'.flow = g.flow := by
  unfold scalar.qp.settle at run
  obtain ⟨need, _, run⟩ := bound run
  obtain ⟨⟨r1, g1, s1⟩, decide', run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨g2, install, run⟩ := bound run
  cases same run
  exact (installed_flow install).trans (decided_flow decide')

private theorem late_flow {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {flow : event.FlowId} {now stop deadline : U64} {tick : Option U64}
    (run : scalar.qp.timeout g r flow now stop = ok (.Ok (deadline, tick), g', r')) :
    g'.flow = g.flow := by
  unfold scalar.qp.timeout at run
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | none => simp at run
  | some d =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r1, g1, s1⟩, settle, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok t =>
    simp only [bind_ok, uncurry] at run
    cases same run
    exact settled_flow settle

/-! ## The handler -/

/-- **`host_roce_timeout` on the shipped code.** -/
theorem roce_rung {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (real : Real (hostStorage sentBits) x) (still : Still x.image x) (owner : node.id = a.target)
    (known : ∀ e, packets x a.payload.val = some e → e.descriptor.flow.val = flowOf a)
    (run : scalar.host.timeout.TransitionState.host_roce_timeout x node a blank = ok (.Ok (), y, out)) :
    Does sentBits flowOf roceQp x y node a blank out := by
  unfold scalar.host.timeout.TransitionState.host_roce_timeout at run
  obtain ⟨⟨r, x1, rows, out1⟩, expire, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok armed =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  unfold scalar.host.timeout.TransitionState.roce_expire at expire
  obtain ⟨r, read, expire⟩ := bound expire
  cases r with
  | Err e => simp at expire
  | Ok packet =>
  obtain ⟨e, stored, rfl⟩ := packet_read real.store read
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at expire
  obtain ⟨full, _, expire⟩ := bound expire
  obtain ⟨r, prio, expire⟩ := bound expire
  cases r with
  | Err e => simp at expire
  | Ok cls =>
  simp only [bind_ok] at expire
  obtain ⟨⟨r1, back⟩, borrow, expire⟩ := bound expire
  simp only [uncurry] at expire
  cases r1 with
  | Err e => cases same expire
  | Ok o =>
  cases o with
  | none => cases same expire
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨s, i, g, L, rfl⟩ := lent real.whole borrow
  simp only at expire
  have g_eq : (SourceTick.view s g x.packets).generator = g := rfl
  rw [g_eq] at expire
  cases kind : g.kind <;> simp only [kind] at expire
  case Roce q =>
    obtain ⟨live, due, expire⟩ := bound expire
    cases live with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at expire
      cases same expire
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      exact L.idle real (known e stored) ⟨q, kind, due⟩
    | true =>
      simp only [ite_true] at expire
      obtain ⟨waited, was, expire⟩ := bound expire
      obtain ⟨before, _, expire⟩ := bound expire
      obtain ⟨⟨row, ctrl⟩, phase, expire⟩ := bound expire
      obtain ⟨⟨r2, g1, q1⟩, ran, expire⟩ := bound expire
      cases r2 with
      | Err e => simp at expire
      | Ok new =>
      obtain ⟨deadline, tick⟩ := new
      simp only [bind_ok, uncurry] at expire
      obtain ⟨record, _, expire⟩ := bound expire
      obtain ⟨⟨r3, pfc⟩, seat, expire⟩ := bound expire
      cases r3 with
      | Err e => simp at expire
      | Ok _ =>
      simp only [bind_ok, uncurry] at expire
      obtain ⟨⟨r4, cursor, out2⟩, sent, expire⟩ := bound expire
      cases r4 with
      | Err e => simp at expire
      | Ok _ =>
      simp only [bind_ok, uncurry] at expire
      cases same expire
      simp only [ite_true] at run
      obtain ⟨x2, publish, ask⟩ := bound run
      obtain ⟨transitions, rfl⟩ := published publish
      exact L.does (new := ⟨g1, s.roce_selective, tick, some deadline⟩) real still owner (known e stored)
        ⟨q, kind, due, none, ctrl, deadline, q1, phase_quiet phase, ran, rfl, rfl⟩ prio was (late_flow ran) seat sent ask
  all_goals cases same expire

end DispatchProof.HostArm
