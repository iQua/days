import Proof.Dispatch.HostTimeout
import Proof.Roce.HostTimeout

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

/-- **The Go-back-N timeout of one pair.** The controller applies its instants
    up to now. Then the pair rewinds, and its parked slot is released if it has
    nothing to wait for. -/
def roceQp : Qp := fun net flow pfc sel position g a out =>
  ∃ r, g.kind = .Roce r ∧
    match out with
    | none => scalar.qp.live_timeout g r a = ok false
    | some new => scalar.qp.live_timeout g r a = ok true ∧
      ∃ cls row ctrl deadline g1 r1 parked record,
        scalar.image_flow_priority net flow = ok (.Ok cls) ∧
        scalar.pfc.host.phase_one a flow false false r.controller = ok (row, ctrl) ∧
        scalar.qp.timeout g { r with controller := ctrl } flow a.key.time_ns net.stop_time_ns =
          ok (.Ok (deadline, new.tick), g1, r1) ∧
        scalar.pfc.Response.finish .Timeout a cls (if pfc.isSome then some position else none) g1 r1
          none = ok ((parked, record), new.generator) ∧
        released pfc cls parked = ok new.pfc ∧ new.selective = sel ∧ new.deadline = some deadline

theorem roceQp_unique {net : image.SimulationImage} {flow : event.FlowId}
    {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : roceQp net flow pfc sel position g a out)
    (right : roceQp net flow pfc sel position g a out') : out = out' := by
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
  obtain ⟨_, cls, row, ctrl, deadline, g1, r1, parked, record, prio, phase, late, fin, rel, sl, dl⟩ := left
  obtain ⟨_, cls', row', ctrl', deadline', g1', r1', parked', record', prio', phase', late', fin',
    rel', sl', dl'⟩ := right
  have e1 := same (prio.symm.trans prio')
  cases e1
  have e2 := same (phase.symm.trans phase')
  cases e2
  have e3 := same (late.symm.trans late')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
  obtain ⟨⟨rfl, tick⟩, rfl, rfl⟩ := e3
  have e4 := same (fin.symm.trans fin')
  simp only [Prod.mk.injEq] at e4
  obtain ⟨⟨rfl, _⟩, generator⟩ := e4
  have pfcs := same (rel.symm.trans rel')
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

private theorem finish_quiet {self : scalar.pfc.Response} {a : Raw} {cls : U8} {tracked parked : Option Usize}
    {g g' : image.FlowGeneratorState} {r : image.RoceGenerator} {before : Option roce.RoceSenderView}
    {record : Option mechanism_trace.MechanismTransitionRecord}
    (run : scalar.pfc.Response.finish self a cls tracked g r before = ok ((parked, record), g')) :
    scalar.pfc.Response.finish self a cls tracked g r none = ok ((parked, none), g') ∧
      g'.flow = g.flow := by
  unfold scalar.pfc.Response.finish at run ⊢
  obtain ⟨g1, settled, run⟩ := bound run
  obtain ⟨⟨se, rp, remove⟩, parts, run⟩ := bound run
  obtain ⟨rec, _, run⟩ := bound run
  rw [settled, bind_ok, parts, bind_ok]
  cases same run
  refine ⟨by simp [core.option.Option.map], ?_⟩
  unfold scalar.settle_roce_sender at settled
  obtain ⟨_, _, settled⟩ := bound settled
  obtain ⟨_, _, settled⟩ := bound settled
  cases same settled; rfl

/-- A restarted pacer keeps the pair's flow. -/
private theorem restarted_flow {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {now stop : U64} {tick : Option U64}
    (run : scalar.restart_roce_pacer g r now stop false = ok (.Ok tick, g', r')) :
    g'.flow = g.flow := by
  unfold scalar.restart_roce_pacer at run
  simp only [core.mem.replace, Bool.false_eq_true, ite_false] at run
  repeat' first
    | (cases same run; done)
    | (cases same run; rfl)
    | split at run
    | (obtain ⟨_, _, run⟩ := bound run)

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
  obtain ⟨⟨r1, g1, s1⟩, restart, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok t =>
    simp only [bind_ok, uncurry] at run
    cases same run
    exact restarted_flow restart

/-! ## The handler -/

/-- The end of a timeout: it checks a stale one, and stores the records. -/
theorem closed {x1 y : Rust} {a : Raw} {armed : Bool} {rows : scalar.host.RoceRows} {out out1 : Children}
    (run : (do
      let x2 ←
        if armed then ok x1
        else do
          scalar.host.timeout.TransitionState.retire_stale_timeout x1 a
          ok x1
      let b ← scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq x2.observation_mode
        scalar.ObservationMode.Full
      let v ← scalar.pfc.host.publish b rows.controller rows.sender x2.mechanism_transitions
      ok (core.result.Result.Ok (), { x2 with mechanism_transitions := v }, out1)) =
        ok ((.Ok () : core.result.Result Unit scalar.ExecutionError), y, out)) :
    ∃ transitions, y = { x1 with mechanism_transitions := transitions } ∧ out = out1 := by
  obtain ⟨x2, checked, run⟩ := bound run
  have still : x2 = x1 := by
    cases armed with
    | true => simpa using checked.symm
    | false =>
      simp only [Bool.false_eq_true, ite_false] at checked
      obtain ⟨_, _, checked⟩ := bound checked
      exact (same checked).symm
  rw [still] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨v, _, run⟩ := bound run
  cases same run
  exact ⟨v, rfl, rfl⟩

/-- **`host_roce_timeout` on the shipped code.** -/
theorem roce_rung {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (real : Real (hostStorage sentBits) x) (owner : node.id = a.target)
    (known : ∀ e, packets x a.payload.val = some e → e.descriptor.flow.val = flowOf a)
    (run : scalar.host.timeout.TransitionState.host_roce_timeout x node a blank = ok (.Ok (), y, out)) :
    ∃ R N ops seq, Rung sentBits x y node.state_slot.val a R N ops seq blank out ∧
      Renews flowOf roceQp .host R.rest a N.rest ops := by
  unfold scalar.host.timeout.TransitionState.host_roce_timeout at run
  obtain ⟨⟨r, x1, rows, out1⟩, expire, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok armed =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨transitions, rfl, rfl⟩ := closed run
  clear run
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
      exact ⟨_, _, _, _, (L.stale real).logged, e.descriptor.flow, position, i, g, none, known e stored, L.index, L.first,
        L.generator, ⟨q, kind, due⟩, rfl, rfl⟩
    | true =>
      simp only [ite_true] at expire
      obtain ⟨before, _, expire⟩ := bound expire
      obtain ⟨⟨row, ctrl⟩, phase, expire⟩ := bound expire
      obtain ⟨⟨r2, g1, q1⟩, ran, expire⟩ := bound expire
      cases r2 with
      | Err e => simp at expire
      | Ok new =>
      obtain ⟨deadline, tick⟩ := new
      simp only [bind_ok, uncurry] at expire
      obtain ⟨tracked, track, expire⟩ := bound expire
      obtain ⟨⟨⟨parked, record⟩, g2⟩, finish, expire⟩ := bound expire
      obtain ⟨pfc, release, expire⟩ := bound expire
      obtain ⟨⟨r3, cursor, out2⟩, sent, expire⟩ := bound expire
      cases r3 with
      | Err e => simp at expire
      | Ok _ =>
      simp only [bind_ok, uncurry] at expire
      cases same expire
      obtain ⟨finish, kept⟩ := finish_quiet finish
      have track' : tracked = if s.pfc.isSome then some position else none := by
        change core.bool.Bool.then_some (core.option.Option.is_some s.pfc) position = _ at track
        cases h : s.pfc <;> simpa [core.bool.Bool.then_some, core.option.Option.is_some, h] using track.symm
      have release' : released s.pfc cls parked = ok pfc := by
        cases parked <;> exact release
      obtain ⟨release', records⟩ := released_unrecorded release'
      rw [← isSome_unrecorded] at track'
      rw [owner] at sent
      obtain ⟨N, E, rest⟩ := L.live (y := { back _ with mechanism_transitions := transitions }) real
        (pfc := pfc) (sel := s.roce_selective) (transitions := transitions) (g' := g2)
        (kept.trans (late_flow ran)) records sent rfl
      refine ⟨_, N, _, _, E, e.descriptor.flow, position, i, g,
        some ⟨g2, unrecorded pfc, s.roce_selective, tick, some deadline⟩, known e stored, L.index, L.first, L.generator,
        ⟨q, kind, due, cls, none, ctrl, deadline, g1, q1, parked, none, prio, phase_quiet phase, ran,
          track' ▸ finish, release', rfl, rfl⟩, rfl, rest⟩
  all_goals cases same expire

/-! ## The specification of the step -/

/-- **A live Go-back-N timeout is the specification's.** For an admitted pair the
    calls that `roceQp` names give the RoCE state machine's rewind: the sender's
    state is `alarm`'s, and the deadline and the tick are the specification's. -/
theorem roceQp_refines {net : image.SimulationImage} {flow : event.FlowId}
    {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {r : image.RoceGenerator} {a : Raw} {new : Renewal}
    (step : roceQp net flow pfc sel position g a (some new)) (kind : g.kind = .Roce r) (own : g.flow = flow)
    (period : 0 < r.pacer.pacing_interval_ns.val) (maximum : RoceProof.variableOk r)
    (valid : PfcControl.Host.WhenDue r.controller (LeanGuard.Days.Dcqcn.later a.key.time_ns.val 1))
    (fits : RoceProof.timeoutFits r a.key.time_ns) :
    ∃ advance ctrl deadline g1 r1, new.deadline = some deadline ∧
      PfcControl.HostRole.Advanced a g.flow false false r.controller ctrl advance ∧
      RoceProof.Expired g (RoceProof.controlled r ctrl) a.key.time_ns net.stop_time_ns g1 r1 deadline
        new.tick ∧
      new.generator.kind = .Roce r1 := by
  subst own
  obtain ⟨r', kind', live, cls, row, ctrl, deadline, g1, r1, parked, record, _, phase, late, finish, _, _,
    due⟩ := step
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  obtain ⟨_, advance, ctrl', d, tick, j, b, _, _, phase', advanced, late', expired, _, _⟩ :=
    RoceProof.host_timeout_refines g r a net.stop_time_ns false live period maximum valid fits
  have e1 := same (phase.symm.trans phase')
  simp only [Prod.mk.injEq] at e1
  obtain ⟨_, rfl⟩ := e1
  have e2 := same (late.symm.trans late')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e2
  obtain ⟨⟨rfl, tick'⟩, rfl, rfl⟩ := e2
  refine ⟨advance, _, _, _, _, due, advanced, tick' ▸ expired, ?_⟩
  unfold scalar.pfc.Response.finish at finish
  obtain ⟨_, _, finish⟩ := bound finish
  obtain ⟨⟨_, _, _⟩, _, finish⟩ := bound finish
  obtain ⟨_, _, finish⟩ := bound finish
  have e3 := same finish
  simp only [Prod.mk.injEq] at e3
  rw [← e3.2]

end DispatchProof.HostArm
