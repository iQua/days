import Proof.Dispatch.RoceTimeout

/-! # The HPCC timeout on the shipped code

`hpccQp` is HPCC's part of the arm, in the shipped functions. `hpcc_rung` says that the handler does this step. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or lift

/-- **The HPCC timeout of one pair.** The pair rewinds and keeps its window and its rate, and its pacer waits again for
    the time since its last frame. -/
def hpccQp : Qp := fun net flow sel _ g a out =>
  ∃ q, g.kind = .Hpcc q ∧
    match out with
    | none => scalar.hpcc.live_timeout g q a = ok false
    | some new => scalar.hpcc.live_timeout g q a = ok true ∧
      ∃ deadline q1, scalar.hpcc.timeout g q flow a.key.time_ns net.stop_time_ns =
          ok (.Ok (deadline, new.tick), new.generator, q1) ∧
        new.selective = sel ∧ new.deadline = some deadline

theorem hpccQp_unique {net : image.SimulationImage} {flow : event.FlowId} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : hpccQp net flow sel position g a out)
    (right : hpccQp net flow sel position g a out') : out = out' := by
  obtain ⟨q, kind, left⟩ := left
  obtain ⟨q', kind', right⟩ := right
  obtain rfl : q = q' := by simpa using kind.symm.trans kind'
  cases out with
  | none =>
    cases out' with
    | none => rfl
    | some _ => exact absurd (same (left.symm.trans right.1)) (by simp)
  | some new =>
  cases out' with
  | none => exact absurd (same (left.1.symm.trans right)) (by simp)
  | some new' =>
  obtain ⟨_, deadline, q1, late, sl, dl⟩ := left
  obtain ⟨_, deadline', q1', late', sl', dl'⟩ := right
  have e3 := same (late.symm.trans late')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
  obtain ⟨⟨rfl, tick⟩, generator, _⟩ := e3
  cases new; cases new'
  simp_all

/-- `settle` starts the pacer or lets the pair wait. It keeps the flow. -/
theorem hpcc_settled_flow {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator} {now by' stop : U64} {tick : Option U64}
    (run : scalar.hpcc.settle g q now by' stop = ok (.Ok tick, g', q')) : g'.flow = g.flow := by
  unfold scalar.hpcc.settle at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨r1, _, _⟩, _, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨_, _, run⟩ := bound run
  cases same run; rfl

private theorem late_flow {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator}
    {flow : event.FlowId} {now stop deadline : U64} {tick : Option U64}
    (run : scalar.hpcc.timeout g q flow now stop = ok (.Ok (deadline, tick), g', q')) :
    g'.flow = g.flow := by
  unfold scalar.hpcc.timeout at run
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
    exact hpcc_settled_flow settle

/-- **`host_hpcc_timeout` on the shipped code.** -/
theorem hpcc_rung {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (real : Real (hostStorage sentBits) x) (still : Still x.image x) (owner : node.id = a.target)
    (known : ∀ e, packets x a.payload.val = some e → e.descriptor.flow.val = flowOf a)
    (run : scalar.host.timeout.TransitionState.host_hpcc_timeout x node a blank = ok (.Ok (), y, out)) :
    Does sentBits flowOf hpccQp x y node a blank out := by
  unfold scalar.host.timeout.TransitionState.host_hpcc_timeout at run
  obtain ⟨⟨r, x1, out1⟩, expire, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok armed =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  unfold scalar.host.timeout.TransitionState.hpcc_expire at expire
  obtain ⟨r, read, expire⟩ := bound expire
  cases r with
  | Err e => simp at expire
  | Ok packet =>
  obtain ⟨e, stored, rfl⟩ := packet_read real.store read
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at expire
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
  case Hpcc q =>
    obtain ⟨live, due, expire⟩ := bound expire
    cases live with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at expire
      cases same expire
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      exact L.idle (transitions := (back _).mechanism_transitions) real (known e stored) ⟨q, kind, due⟩
    | true =>
      simp only [ite_true] at expire
      obtain ⟨waited, was, expire⟩ := bound expire
      obtain ⟨⟨r2, g1, q1⟩, ran, expire⟩ := bound expire
      cases r2 with
      | Err e => simp at expire
      | Ok new =>
      obtain ⟨deadline, tick⟩ := new
      simp only [bind_ok, uncurry] at expire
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
      exact L.does (new := ⟨g1, s.roce_selective, tick, some deadline⟩)
        (transitions := (back _).mechanism_transitions) real still owner (known e stored)
        ⟨q, kind, due, deadline, q1, ran, rfl, rfl⟩ prio was (late_flow ran) seat sent run
  all_goals cases same expire

end DispatchProof.HostArm
