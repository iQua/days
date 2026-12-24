import Proof.Dispatch.RoceTimeout
import Proof.Dispatch.Sizes
import Proof.Hpcc.SenderRestart

/-! # The HPCC timeout on the shipped code

`hpccQp` is HPCC's part of the arm, in the shipped functions. `hpccQp_refines`
reads it with `HpccProof.timeout_spec`: the pair rewinds and keeps its window
and its rate. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or lift

/-- **The pair waits for the link**: it has data left, and its pacer rests. A pair that waits for its window does not wait for the
    link, and a stopped pair does not wait at all. -/
def parks (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) : Bool :=
  !q.pacer_armed && !q.window_parked && (match g.next_emission.status with | .Stopped => false | _ => true) &&
    decide (q.next_psn < q.pacer.total_bytes) && decide (q.snd_una < q.pacer.total_bytes)

/-- The shipped test whether a pair stays in the set of its class. -/
theorem keep_parked_parks (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) : scalar.hpcc.keep_parked g q = ok (parks g q) := by
  unfold scalar.hpcc.keep_parked parks
  cases q.pacer_armed <;> cases q.window_parked <;> cases g.next_emission.status <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, bind_ok, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_false]
  all_goals by_cases next : q.next_psn < q.pacer.total_bytes <;> simp [next]

/-- **The HPCC timeout of one pair.** -/
def hpccQp : Qp := fun net flow pfc sel position g a out =>
  ∃ q, g.kind = .Hpcc q ∧
    match out with
    | none => scalar.hpcc.live_timeout g q a = ok false
    | some new => scalar.hpcc.live_timeout g q a = ok true ∧
      ∃ cls deadline q1, scalar.image_flow_priority net flow = ok (.Ok cls) ∧
        scalar.hpcc.timeout g q flow a.key.time_ns net.stop_time_ns =
          ok (.Ok (deadline, new.tick), new.generator, q1) ∧
        released pfc cls (if parks new.generator q1 then none else some position) = ok new.pfc ∧
        new.selective = sel ∧ new.deadline = some deadline

theorem hpccQp_unique {net : image.SimulationImage} {flow : event.FlowId}
    {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : hpccQp net flow pfc sel position g a out)
    (right : hpccQp net flow pfc sel position g a out') : out = out' := by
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
  obtain ⟨_, cls, deadline, q1, prio, late, rel, sl, dl⟩ := left
  obtain ⟨_, cls', deadline', q1', prio', late', rel', sl', dl'⟩ := right
  have e1 := same (prio.symm.trans prio')
  cases e1
  have e3 := same (late.symm.trans late')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
  obtain ⟨⟨rfl, tick⟩, generator, rfl⟩ := e3
  rw [generator] at rel
  have pfcs := same (rel.symm.trans rel')
  cases new; cases new'
  simp_all

private theorem restarted_flow {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now stop : U64} :
    Sizes.Holds (scalar.hpcc.restart_pacer g q now stop) fun res => res.2.1.flow = g.flow := by
  rintro ⟨_, _, _⟩ run
  obtain ⟨_, _, _, _, rfl, rfl, _⟩ := Sizes.hpcc_restarts _ run
  rfl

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
  obtain ⟨⟨r1, g1, s1⟩, restart, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok t =>
    simp only [bind_ok, uncurry] at run
    obtain ⟨g2, settled, run⟩ := bound run
    cases same run
    obtain ⟨_, _, _, _, rfl⟩ := HpccProof.settled settled
    exact restarted_flow _ restart

/-- **`host_hpcc_timeout` on the shipped code.** -/
theorem hpcc_rung {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (real : Real (hostStorage sentBits) x) (owner : node.id = a.target)
    (known : ∀ e, packets x a.payload.val = some e → e.descriptor.flow.val = flowOf a)
    (run : scalar.host.timeout.TransitionState.host_hpcc_timeout x node a blank = ok (.Ok (), y, out)) :
    ∃ R N ops seq, Rung sentBits x y node.state_slot.val a R N ops seq blank out ∧
      Renews flowOf hpccQp .host R.rest a N.rest ops := by
  unfold scalar.host.timeout.TransitionState.host_hpcc_timeout at run
  obtain ⟨⟨r, x1, out1⟩, expire, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok armed =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨rfl, rfl⟩ : y = x1 ∧ out = out1 := by
    cases armed with
    | true => simp only [ite_true] at run; cases same run; exact ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; exact ⟨rfl, rfl⟩
  clear run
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
      exact ⟨_, _, _, _, L.stale (a := a) (blank := _) real, e.descriptor.flow, position, i, g, none,
        known e stored, L.index, L.first, L.generator, ⟨q, kind, due⟩, rfl, rfl⟩
    | true =>
      simp only [ite_true] at expire
      obtain ⟨⟨r2, g1, q1⟩, ran, expire⟩ := bound expire
      cases r2 with
      | Err e => simp at expire
      | Ok new =>
      obtain ⟨deadline, tick⟩ := new
      simp only [bind_ok, uncurry] at expire
      obtain ⟨keep, stays, expire⟩ := bound expire
      obtain rfl := same ((keep_parked_parks _ _).symm.trans stays)
      obtain ⟨pfc, release, expire⟩ := bound expire
      obtain ⟨⟨r3, cursor, out2⟩, sent, expire⟩ := bound expire
      cases r3 with
      | Err e => simp at expire
      | Ok _ =>
      simp only [bind_ok, uncurry] at expire
      cases same expire
      have release' : released s.pfc cls (if parks g1 q1 then none else some position) = ok pfc := by
        cases h : parks g1 q1 <;> simpa [released, h, SourceTick.view] using release
      obtain ⟨release', records⟩ := released_unrecorded release'
      rw [owner] at sent
      obtain ⟨N, E, rest⟩ := L.live (y := back _) real
        (pfc := pfc) (sel := s.roce_selective) (transitions := (back _).mechanism_transitions)
        (g' := g1) (late_flow ran) records sent rfl
      exact ⟨_, N, _, _, E, e.descriptor.flow, position, i, g,
        some ⟨g1, unrecorded pfc, s.roce_selective, tick, some deadline⟩, known e stored, L.index, L.first, L.generator,
        ⟨q, kind, due, cls, deadline, q1, prio, ran, release', rfl, rfl⟩, rfl, rest⟩
  all_goals cases same expire

/-! ## The specification of the step -/

/-- **A live HPCC timeout is the specification's** (`Sender.timeout`). The pair rewinds to its oldest unacknowledged byte, keeps its
    window, its rate and its utilization, and waits one more timeout. -/
theorem hpccQp_refines {net : image.SimulationImage} {flow : event.FlowId}
    {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {a : Raw} {new : Renewal} {hops : Nat}
    {history : List hpcc.HpccHistoryEntry}
    (step : hpccQp net flow pfc sel position g a (some new)) (kind : g.kind = .Hpcc q) (holds : HpccProof.SenderHolds hops g q history) :
    ∃ deadline q1, new.deadline = some deadline ∧ new.generator.kind = .Hpcc q1 ∧ deadline.val = a.key.time_ns.val + q.rto_ns.val ∧
      HpccProof.senderOf new.generator q1 history =
        (HpccProof.senderOf g q history).timeout (HpccProof.flowOf q) a.key.time_ns.val net.stop_time_ns.val ∧
      HpccProof.SenderHolds hops new.generator q1 history := by
  obtain ⟨q', kind', live, cls, deadline, q1, _, late, _, _, due⟩ := step
  obtain rfl : q = q' := by simpa using kind.symm.trans kind'
  obtain ⟨is, at', _, after, kind'', _⟩ := HpccProof.timeout_spec holds live late
  refine ⟨deadline, q1, due, kind'', ?_, is, after⟩
  unfold HpccSpec.Sender.timeout at at'
  rw [HpccProof.restart_deadline] at at'
  exact (Option.some.inj at').symm

end DispatchProof.HostArm
