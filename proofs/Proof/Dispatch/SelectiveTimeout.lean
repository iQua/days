import Proof.Dispatch.RoceTimeout

/-! # The selective-repeat timeout on the shipped code

`selectiveQp` is the selective pair's part of the arm, in the shipped
functions. The pair has a second record in the host's table of selective
senders, and the timeout rewrites both. A sender out of retries stops and
sends no timer. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or lift

/-- **The selective timeout of one pair.** -/
def selectiveQp : Qp := fun net flow sel _ g a out =>
  ∃ r s back, g.kind = .Roce r ∧ scalar.selective.find_sender_mut sel flow = ok (some s, back) ∧
    match out with
    | none => roce_selective.live_selective_timeout r s a.payload a.key.time_ns = ok false
    | some new => roce_selective.live_selective_timeout r s a.payload a.key.time_ns = ok true ∧
      ∃ cls res r1 s1, scalar.image_flow_priority net flow = ok (.Ok cls) ∧
        scalar.selective.timeout g r s a.target a flow cls net.stop_time_ns false =
          ok (.Ok (some res), new.generator, r1, s1) ∧
        new.selective = back (some s1) ∧ new.tick = res.tick_ns ∧ new.deadline = res.timer_ns

theorem selectiveQp_unique {net : image.SimulationImage} {flow : event.FlowId} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : selectiveQp net flow sel position g a out)
    (right : selectiveQp net flow sel position g a out') : out = out' := by
  obtain ⟨r, s, back, kind, found, left⟩ := left
  obtain ⟨r', s', back', kind', found', right⟩ := right
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  have e0 := same (found.symm.trans found')
  simp only [Prod.mk.injEq, Option.some.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  cases out with
  | none =>
    cases out' with
    | none => rfl
    | some _ => exact absurd (same (left.symm.trans right.1)) (by simp)
  | some new =>
  cases out' with
  | none => exact absurd (same (left.1.symm.trans right)) (by simp)
  | some new' =>
  obtain ⟨_, cls, res, r1, s1, prio, late, sl, tk, dl⟩ := left
  obtain ⟨_, cls', res', r1', s1', prio', late', sl', tk', dl'⟩ := right
  cases same (prio.symm.trans prio')
  have e3 := same (late.symm.trans late')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at e3
  obtain ⟨rfl, generator, rfl, rfl⟩ := e3
  cases new; cases new'
  simp_all

/-! ## The pair's selective record -/

/-- To write the record back unchanged changes nothing. -/
private theorem put_back {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {s : roce_selective.RoceSelectiveSenderState}
    {back : Option roce_selective.RoceSelectiveSenderState → Option roce_selective.HostSelectiveRoceState}
    (run : scalar.selective.find_sender_mut sel flow = ok (some s, back)) : back (some s) = sel := by
  unfold scalar.selective.find_sender_mut at run
  cases sel with
  | none => simp at run
  | some state =>
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | none => simp at run
  | some position =>
    obtain ⟨⟨s', put⟩, index, run⟩ := bound run
    have e := same run
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    unfold Slice.index_mut_usize at index
    obtain ⟨s0, read, index⟩ := bound index
    have e := same index
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have at' : state.senders.val[position.val]? = some s0 := by
      unfold Slice.index_usize at read
      split at read <;> simp_all
    have self : state.senders.set position s0 = state.senders := by
      rw [Slice.eq_iff]
      obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
      simp
    simp only [self]

/-! ## The step -/

/-- `settle` starts the pacer or lets the pair wait. It keeps the flow. -/
theorem selective_settled_flow {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {now stop : U64} {tick : Option U64}
    (run : scalar.selective.settle g r s now stop = ok (.Ok tick, g', r')) : g'.flow = g.flow := by
  unfold scalar.selective.settle at run
  obtain ⟨need, _, run⟩ := bound run
  obtain ⟨⟨r1, g1, s1⟩, decide', run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨g2, install, run⟩ := bound run
  cases same run
  exact (installed_flow install).trans (decided_flow decide')

variable {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
  {s s' : roce_selective.RoceSelectiveSenderState} {node : event.NodeId} {a : Raw} {flow : event.FlowId}
  {cls : U8} {stop : U64} {full : Bool}

/-- **A timeout with a trace is one without**, apart from the records. A stale one returns the pair as it was. -/
private theorem quieted {o : Option scalar.selective.SelectiveTimeoutResult}
    (run : scalar.selective.timeout g r s node a flow cls stop full = ok (.Ok o, g', r', s')) :
    roce_selective.live_selective_timeout r s a.payload a.key.time_ns = ok o.isSome ∧
      (o = none → g' = g ∧ s' = s) ∧ ∀ res, o = some res →
        scalar.selective.timeout g r s node a flow cls stop false =
          ok (.Ok (some ⟨res.timer_ns, res.tick_ns, none, none⟩), g', r', s') ∧ g'.flow = g.flow := by
  unfold scalar.selective.timeout at run ⊢
  obtain ⟨live, due, run⟩ := bound run
  rw [due]
  cases live with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    cases same run
    refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ eq => ?_⟩
    cases eq
  | true =>
  simp only [ite_true, bind_ok] at run ⊢
  obtain ⟨before, _, run⟩ := bound run
  obtain ⟨limit, lifted, run⟩ := bound run
  obtain ⟨⟨o1, ctrl⟩, applied, run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨advance, gained, run⟩ := bound run
  obtain ⟨⟨r1, sender, s1⟩, armed, run⟩ := bound run
  have silent : scalar.selective.snapshot false g r s = ok none := by
    simp [scalar.selective.snapshot]
  rw [silent, bind_ok, lifted, bind_ok, applied, bind_ok]
  dsimp only [uncurry] at run ⊢
  rw [gained, bind_ok, armed, bind_ok]
  dsimp only [uncurry] at run ⊢
  cases r1 with
  | Err e => cases same run
  | Ok u =>
  dsimp only at run ⊢
  obtain ⟨⟨r2, s2, advance1, froze⟩, frozen, run⟩ := bound run
  rw [frozen, bind_ok]
  dsimp only [uncurry] at run ⊢
  obtain ⟨⟨r3, row⟩, traced, run⟩ := bound run
  have still : r3 = r2 := by
    cases full with
    | false => simp only [Bool.false_eq_true, ite_false] at traced; cases same traced; rfl
    | true =>
      simp only [ite_true] at traced
      cases froze with
      | true =>
        simp only [ite_true] at traced
        obtain ⟨_, _, traced⟩ := bound traced
        cases same traced; rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false] at traced
        obtain ⟨changed, _, traced⟩ := bound traced
        cases changed with
        | true =>
          simp only [ite_true] at traced
          obtain ⟨_, _, traced⟩ := bound traced
          cases same traced; rfl
        | false => simp only [Bool.false_eq_true, ite_false] at traced; cases same traced; rfl
  rw [still] at run
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  dsimp only [uncurry] at run ⊢
  obtain ⟨⟨r4, g1, sender4⟩, settle, run⟩ := bound run
  rw [settle, bind_ok]
  dsimp only [uncurry] at run ⊢
  cases r4 with
  | Err e => simp at run
  | Ok tick =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
  have ends : ∃ record, o = some ⟨u.armed_deadline_ns, tick, row, record⟩ ∧ g' = g1 ∧ r' = sender4 ∧ s' = s2 := by
    cases before with
    | none => cases same run; exact ⟨_, rfl, rfl, rfl, rfl⟩
    | some b =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨record, rfl, rfl, rfl, rfl⟩ := ends
  refine ⟨rfl, fun eq => (by cases eq), fun res eq => ?_⟩
  cases eq
  exact ⟨rfl, selective_settled_flow settle⟩

/-! ## The handler -/

/-- **`host_roce_selective_timeout` on the shipped code.** The dispatcher has
    read the token's flow already. -/
theorem selective_rung {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {flow : event.FlowId} {blank out : Children} (real : Real (hostStorage sentBits) x) (still : Still x.image x)
    (owner : node.id = a.target) (names : flow.val = flowOf a)
    (run : scalar.host.timeout.TransitionState.host_roce_selective_timeout x node a flow blank =
      ok (.Ok (), y, out)) :
    Does sentBits flowOf selectiveQp x y node a blank out := by
  unfold scalar.host.timeout.TransitionState.host_roce_selective_timeout at run
  obtain ⟨⟨r, x1, rows, out1⟩, expire, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok armed =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  unfold scalar.host.timeout.TransitionState.selective_expire at expire
  obtain ⟨full, _, expire⟩ := bound expire
  obtain ⟨r, prio, expire⟩ := bound expire
  cases r with
  | Err e => simp at expire
  | Ok cls =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at expire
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
    obtain ⟨⟨o1, put⟩, found, expire⟩ := bound expire
    simp only [uncurry] at expire
    cases o1 with
    | none => cases same expire
    | some w =>
    obtain ⟨waited, was, expire⟩ := bound expire
    obtain ⟨⟨r2, g1, q1, w1⟩, ran, expire⟩ := bound expire
    cases r2 with
    | Err e => simp at expire
    | Ok outcome =>
    simp only [bind_ok, uncurry] at expire
    obtain ⟨due, stale, quiet⟩ := quieted ran
    cases outcome with
    | none =>
      cases same expire
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      obtain ⟨rfl, rfl⟩ := stale rfl
      rw [show ({ SourceTick.view s g1 x.packets with generator := g1, selective := put (some w1) } :
          scalar.SourceView) = SourceTick.view s g1 x.packets from by rw [put_back found]; rfl]
      exact L.idle (transitions := (back _).mechanism_transitions) real names ⟨q, w1, put, kind, found, due⟩
    | some res =>
      obtain ⟨quiet, kept⟩ := quiet res rfl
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
      exact L.does (new := ⟨g1, put (some w1), res.tick_ns, res.timer_ns⟩) real still owner names
        ⟨q, w, put, kind, found, due, cls, ⟨res.timer_ns, res.tick_ns, none, none⟩, q1, w1, prio,
          by rw [← owner]; exact quiet, rfl, rfl, rfl⟩ prio was kept seat sent ask
  all_goals cases same expire

end DispatchProof.HostArm
