import Proof.Dispatch.HostTimeout

/-! # The Swift timeout on the shipped code

`swiftQp` is Swift's part of the arm, in the shipped functions, for a token and a deadline that match. `swift_rung` says
that the handler does this step. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

/-- The timer of the pair is armed for this event. -/
def SwiftDue (q : image.SwiftGenerator) (g : image.FlowGeneratorState) (a : Raw) : Prop :=
  swift.live_timeout q g.bytes_emitted a.key.time_ns = ok true ∧ q.pacing_timer_payload = a.payload

/-- **Swift's timeout of one pair.** The window falls, and the pacer waits again for the time since the last frame. -/
def swiftQp : Qp := fun net flow sel _ g a out =>
  ∃ q, g.kind = .Swift q ∧
    match out with
    | none => ¬SwiftDue q g a
    | some new => SwiftDue q g a ∧ ∃ deadline q1,
        scalar.swift.timeout a.target a flow net.stop_time_ns g q = ok (.Ok (deadline, new.tick), new.generator, q1) ∧
        new.selective = sel ∧ new.deadline = some deadline

theorem swiftQp_unique {net : image.SimulationImage} {flow : event.FlowId} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : swiftQp net flow sel position g a out)
    (right : swiftQp net flow sel position g a out') : out = out' := by
  obtain ⟨q, kind, left⟩ := left
  obtain ⟨q', kind', right⟩ := right
  obtain rfl : q = q' := by simpa using kind.symm.trans kind'
  cases out with
  | none =>
    cases out' with
    | none => rfl
    | some _ => exact absurd right.1 left
  | some new =>
  cases out' with
  | none => exact absurd left.1 right
  | some new' =>
  obtain ⟨_, deadline, q1, late, sl, dl⟩ := left
  obtain ⟨_, deadline', q1', late', sl', dl'⟩ := right
  have e3 := same (late.symm.trans late')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
  obtain ⟨⟨rfl, tick⟩, generator, _⟩ := e3
  cases new; cases new'
  simp_all

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- `settle` starts the pacer or lets the pair wait. It keeps the flow. -/
theorem swift_settled_flow {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} {by' stop : U64} {tick : Option U64}
    (run : scalar.swift.settle g q by' stop = ok (.Ok tick, g', q')) : g'.flow = g.flow := by
  unfold scalar.swift.settle at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨r1, _, _⟩, _, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨_, _, run⟩ := bound run
  cases same run; rfl

private theorem late_flow {node : event.NodeId} {a : Raw} {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator}
    {flow : event.FlowId} {stop deadline : U64} {tick : Option U64}
    (run : scalar.swift.timeout node a flow stop g q = ok (.Ok (deadline, tick), g', q')) : g'.flow = g.flow := by
  unfold scalar.swift.timeout at run
  obtain ⟨⟨r, q1⟩, _, run⟩ := bound run
  dsimp only [uncurry] at run
  cases r with
  | Err e =>
    obtain ⟨_, _, run⟩ := bound run
    cases same run
  | Ok d =>
  obtain ⟨⟨r1, g1, s1⟩, settle, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok t =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    cases same run
    exact swift_settled_flow settle

/-- **`host_swift_timeout` on the shipped code.** -/
theorem swift_rung {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (real : Real (hostStorage sentBits) x) (still : Still x.image x) (owner : node.id = a.target)
    (known : ∀ e, packets x a.payload.val = some e → e.descriptor.flow.val = flowOf a)
    (run : scalar.host.timeout.TransitionState.host_swift_timeout x node a blank = ok (.Ok (), y, out)) :
    Does sentBits flowOf swiftQp x y node a blank out := by
  unfold scalar.host.timeout.TransitionState.host_swift_timeout at run
  obtain ⟨⟨r, x1, record, out1⟩, expire, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok armed =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  unfold scalar.host.timeout.TransitionState.swift_expire at expire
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
  case Swift q =>
    obtain ⟨live, due, expire⟩ := bound expire
    have quiet : ¬SwiftDue q g a → armed = false → x1 = back (.Ok (some (position, SourceTick.view s g x.packets))) →
        out1 = blank → Does sentBits flowOf swiftQp x y node a blank out := by
      intro stale off at' empty
      rw [off, ite_eq_right Bool.false_ne_true] at run
      obtain ⟨_, _, run⟩ := bound run
      have ends := same run
      simp only [Prod.mk.injEq, true_and] at ends
      rw [← ends.1, ← ends.2, at', empty]
      exact L.idle (transitions := (back _).mechanism_transitions) real (known e stored) ⟨q, kind, stale⟩
    cases live with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at expire
      cases same expire
      refine quiet (fun due' => ?_) rfl rfl rfl
      have := same (due.symm.trans due'.1)
      cases this
    | true =>
      simp only [ite_true] at expire
      obtain ⟨other, compared, expire⟩ := bound expire
      have value : other = decide (q.pacing_timer_payload ≠ a.payload) := by
        rw [SourceProof.ne_payload] at compared
        exact (same compared).symm
      cases other with
      | true =>
        simp only [ite_true] at expire
        cases same expire
        exact quiet (fun due' => (of_decide_eq_true value.symm) due'.2) rfl rfl rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false] at expire
        have names : q.pacing_timer_payload = a.payload := by
          by_contra ne; simp [ne] at value
        obtain ⟨waited, was, expire⟩ := bound expire
        obtain ⟨⟨r2, g1, q1⟩, ran, expire⟩ := bound expire
        cases r2 with
        | Err e => simp at expire
        | Ok new =>
        obtain ⟨deadline, tick⟩ := new
        simp only [bind_ok, uncurry] at expire
        obtain ⟨record1, _, expire⟩ := bound expire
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
        obtain ⟨transitions, rfl⟩ : ∃ transitions, x2 = { back (.Ok (some (position, { SourceTick.view s g x.packets with
            generator := g1, pfc := pfc
            port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } }))) with
              mechanism_transitions := transitions } := by
          cases record with
          | none => cases same publish; exact ⟨_, rfl⟩
          | some row =>
            obtain ⟨v, _, publish⟩ := bound publish
            cases same publish; exact ⟨v, rfl⟩
        exact L.does (new := ⟨g1, s.roce_selective, tick, some deadline⟩) real still owner (known e stored)
          ⟨q, kind, ⟨due, names⟩, deadline, q1, by rw [← owner]; exact ran, rfl, rfl⟩ prio was (late_flow ran) seat sent ask
  all_goals cases same expire

end DispatchProof.HostArm
