import Proof.Dispatch.RoceTimeout
import Proof.Selective.Sender

/-! # The selective-repeat timeout on the shipped code

`selectiveQp` is the selective pair's part of the arm, in the shipped
functions. The pair has a second record in the host's table of selective
senders, and the timeout rewrites both. A sender out of retries stops and
sends no timer. `selectiveQp_refines` gives the step's meaning in the
specification of the sender. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or lift

/-- **The selective timeout of one pair.** -/
def selectiveQp : Qp := fun net flow pfc sel position g a out =>
  ∃ r s back, g.kind = .Roce r ∧ scalar.selective.find_sender_mut sel flow = ok (some s, back) ∧
    match out with
    | none => roce_selective.live_selective_timeout r s a.payload a.key.time_ns = ok false
    | some new => roce_selective.live_selective_timeout r s a.payload a.key.time_ns = ok true ∧
      ∃ cls res r1 s1, scalar.image_flow_priority net flow = ok (.Ok cls) ∧
        scalar.selective.timeout g r s a.target a flow cls net.stop_time_ns false =
          ok (.Ok (some res), new.generator, r1, s1) ∧
        released pfc cls (if res.remove_pause_park then some position else none) = ok new.pfc ∧
        new.selective = back (some s1) ∧ new.tick = res.tick_ns ∧ new.deadline = res.timer_ns

theorem selectiveQp_unique {net : image.SimulationImage} {flow : event.FlowId}
    {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : selectiveQp net flow pfc sel position g a out)
    (right : selectiveQp net flow pfc sel position g a out') : out = out' := by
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
  obtain ⟨_, cls, res, r1, s1, prio, late, rel, sl, tk, dl⟩ := left
  obtain ⟨_, cls', res', r1', s1', prio', late', rel', sl', tk', dl'⟩ := right
  have e1 := same (prio.symm.trans prio')
  cases e1
  have e3 := same (late.symm.trans late')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at e3
  obtain ⟨rfl, generator, rfl, rfl⟩ := e3
  have pfcs := same (rel.symm.trans rel')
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

private theorem settled_flow {g g' : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {parked : image.GeneratorStatus}
    (run : scalar.selective.settle_selective_sender g r s parked = ok g') : g'.flow = g.flow := by
  unfold scalar.selective.settle_selective_sender at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases same run; rfl

private theorem restarted_flow {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {now stop : U64} {tick : Option U64}
    (run : scalar.selective.restart_selective_pacer g r s now stop false = ok (.Ok tick, g', r')) :
    g'.flow = g.flow := by
  unfold scalar.selective.restart_selective_pacer at run
  simp only [Bool.false_eq_true, ite_false] at run
  repeat' first
    | (cases same run; done)
    | (cases same run; rfl)
    | split at run
    | (obtain ⟨_, _, run⟩ := bound run)

variable {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
  {s s' : roce_selective.RoceSelectiveSenderState} {node : event.NodeId} {a : Raw} {flow : event.FlowId}
  {cls : U8} {stop : U64} {full : Bool}

/-- A live timeout runs `apply_selective_timeout` on the pair's record. The
    later calls do not change that record. -/
private theorem applied {outcome : Option scalar.selective.SelectiveTimeoutResult}
    (live : roce_selective.live_selective_timeout r s a.payload a.key.time_ns = ok true)
    (run : scalar.selective.timeout g r s node a flow cls stop full = ok (.Ok outcome, g', r', s')) :
    ∃ res bound o ctrl upd r1, outcome = some res ∧
      scalar.dcqcn_materialize r.controller false bound = ok (o, ctrl) ∧
      roce_selective.apply_selective_timeout { r with controller := ctrl } s a.key.time_ns =
        ok (.Ok upd, r1, s') ∧ res.timer_ns = upd.armed_deadline_ns := by
  unfold scalar.selective.timeout at run
  rw [live, bind_ok] at run
  simp only [ite_true] at run
  obtain ⟨before, _, run⟩ := bound run
  obtain ⟨limit, _, run⟩ := bound run
  obtain ⟨⟨o, ctrl⟩, advanced, run⟩ := bound run
  simp only [uncurry] at run
  obtain ⟨advance, _, run⟩ := bound run
  obtain ⟨⟨r1, sender, s1⟩, step, run⟩ := bound run
  simp only [uncurry] at run
  cases r1 with
  | Err e => cases same run
  | Ok u =>
  dsimp only at run
  cases out : u.exhausted_now with
  | true =>
    simp only [out, ite_true] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨_, _⟩, _, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨_, _⟩, _, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases before with
    | none => cases same run; exact ⟨_, limit, o, ctrl, u, sender, rfl, advanced, step, rfl⟩
    | some _ =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; exact ⟨_, limit, o, ctrl, u, sender, rfl, advanced, step, rfl⟩
  | false =>
    simp only [out, Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨r2, _, _⟩, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok tick =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨⟨_, _, _⟩, _, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases before with
    | none => cases same run; exact ⟨_, limit, o, ctrl, u, sender, rfl, advanced, step, rfl⟩
    | some _ =>
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; exact ⟨_, limit, o, ctrl, u, sender, rfl, advanced, step, rfl⟩

/-- A stale selective timeout returns the pair as it was. -/
private theorem passed (run : scalar.selective.timeout g r s node a flow cls stop full =
      ok (.Ok none, g', r', s')) :
    roce_selective.live_selective_timeout r s a.payload a.key.time_ns = ok false ∧ g' = g ∧ s' = s := by
  have run' := run
  unfold scalar.selective.timeout at run
  obtain ⟨live, due, run⟩ := bound run
  cases live with
  | false => simp only [Bool.false_eq_true, ite_false] at run; cases same run; exact ⟨due, rfl, rfl⟩
  | true => obtain ⟨_, _, _, _, _, _, ends, _⟩ := applied due run'; cases ends

/-- The last part of a live timeout: it settles the pair and reports it. -/
private theorem reported {g g1 : image.FlowGeneratorState} {r r1 : image.RoceGenerator}
    {s s1 : roce_selective.RoceSelectiveSenderState} {timer tick : Option U64}
    {row row' : Option dcqcn.DcqcnTransitionRecord} {before : Option roce_selective.RoceSelectiveSenderView}
    {res : scalar.selective.SelectiveTimeoutResult} :
    let tail := fun (row : Option dcqcn.DcqcnTransitionRecord)
        (before : Option roce_selective.RoceSelectiveSenderView) => (do
      let (g2, parked) ← if s.exhausted then ok (g, image.GeneratorStatus.Stopped)
        else ok (g, g.next_emission.status)
      let g3 ← scalar.selective.settle_selective_sender g2 r s parked
      let remove ← scalar.selective.should_remove_pause_park { g3 with kind := .Roce r } r s
      match before with
      | none => ok (core.result.Result.Ok (some (⟨timer, tick, row, none, remove⟩ :
          scalar.selective.SelectiveTimeoutResult)), { g3 with kind := .Roce r }, r, s)
      | some b => do
        let view ← roce_selective.RoceSelectiveSenderView.of { g3 with kind := .Roce r } r s
        let record ← scalar.selective.sender_record a.key node flow .Timeout false false cls r s none none
          none none none b view
        ok (.Ok (some ⟨timer, tick, row, some record, remove⟩), { g3 with kind := .Roce r }, r, s) :
        Result (core.result.Result (Option scalar.selective.SelectiveTimeoutResult) scalar.ExecutionError ×
          image.FlowGeneratorState × image.RoceGenerator × roce_selective.RoceSelectiveSenderState))
    tail row before = ok (.Ok (some res), g1, r1, s1) →
      tail row' none = ok (.Ok (some ⟨res.timer_ns, res.tick_ns, row', none, res.remove_pause_park⟩), g1,
        r1, s1) ∧ g1.flow = g.flow := by
  intro tail run
  simp only [tail] at run ⊢
  obtain ⟨⟨g2, parked⟩, status, run⟩ := bound run
  obtain ⟨g3, settled, run⟩ := bound run
  obtain ⟨remove, asked, run⟩ := bound run
  have still : g2 = g := by split at status <;> cases same status <;> rfl
  rw [status, bind_ok]
  simp only [uncurry]
  rw [settled, bind_ok, asked, bind_ok]
  cases before with
  | none => cases same run; exact ⟨rfl, (settled_flow settled).trans (congrArg _ still)⟩
  | some b =>
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run; exact ⟨rfl, (settled_flow settled).trans (congrArg _ still)⟩

/-- A live one with a trace is a live one without, apart from the records. -/
private theorem quieted {res : scalar.selective.SelectiveTimeoutResult}
    (run : scalar.selective.timeout g r s node a flow cls stop full = ok (.Ok (some res), g', r', s')) :
    roce_selective.live_selective_timeout r s a.payload a.key.time_ns = ok true ∧
      scalar.selective.timeout g r s node a flow cls stop false =
        ok (.Ok (some ⟨res.timer_ns, res.tick_ns, none, none, res.remove_pause_park⟩), g', r', s') ∧
      g'.flow = g.flow := by
  unfold scalar.selective.timeout at run ⊢
  obtain ⟨live, due, run⟩ := bound run
  cases live with
  | false => simp only [Bool.false_eq_true, ite_false] at run; cases same run
  | true =>
  refine ⟨due, ?_⟩
  rw [due, bind_ok]
  simp only [ite_true] at run ⊢
  obtain ⟨before, _, run⟩ := bound run
  obtain ⟨limit, lifted, run⟩ := bound run
  obtain ⟨⟨o, ctrl⟩, applied, run⟩ := bound run
  obtain ⟨advance, gained, run⟩ := bound run
  obtain ⟨⟨r1, sender, s1⟩, armed, run⟩ := bound run
  have silent : scalar.selective.snapshot false g r s = ok none := by
    simp [scalar.selective.snapshot]
  rw [silent, bind_ok, lifted, bind_ok, applied, bind_ok]
  simp only [uncurry] at run ⊢
  simp only [uncurry] at gained
  rw [gained, bind_ok, armed, bind_ok]
  simp only [uncurry] at run ⊢
  cases r1 with
  | Err e => cases same run
  | Ok u =>
  dsimp only at run ⊢
  cases out : u.exhausted_now with
  | true =>
    simp only [out, ite_true] at run ⊢
    obtain ⟨b1, mode, run⟩ := bound run
    obtain ⟨⟨dc, advance1⟩, froze, run⟩ := bound run
    obtain ⟨row, _, run⟩ := bound run
    rw [mode, bind_ok, froze, bind_ok]
    simp only [Bool.false_eq_true, ite_false, bind_ok] at run ⊢
    exact reported run
  | false =>
    simp only [out, Bool.false_eq_true, ite_false] at run ⊢
    obtain ⟨⟨r2, g1, sender2⟩, restart, run⟩ := bound run
    rw [restart, bind_ok]
    simp only [uncurry] at run ⊢
    cases r2 with
    | Err e => simp at run
    | Ok tick =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run ⊢
    obtain ⟨⟨g2, sender3, row⟩, traced, run⟩ := bound run
    have still : g2 = g1 ∧ sender3 = sender2 := by
      split at traced
      · obtain ⟨b, _, traced⟩ := bound traced
        obtain ⟨⟨_, _⟩, pick, traced⟩ := bound traced
        have e := same traced
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        split at pick
        · obtain ⟨_, _, pick⟩ := bound pick
          cases same pick; exact ⟨rfl, rfl⟩
        · cases same pick; exact ⟨rfl, rfl⟩
      · cases same traced; exact ⟨rfl, rfl⟩
    rw [still.1, still.2] at run
    obtain ⟨step, kept⟩ := reported (row' := none) run
    exact ⟨step, kept.trans (restarted_flow restart)⟩

/-! ## The handler -/

/-- **`host_roce_selective_timeout` on the shipped code.** The dispatcher has
    read the token's flow already. -/
theorem selective_rung {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {flow : event.FlowId} {blank out : Children} (real : Real (hostStorage sentBits) x) (owner : node.id = a.target)
    (token : flow.val = flowOf a)
    (run : scalar.host.timeout.TransitionState.host_roce_selective_timeout x node a flow blank =
      ok (.Ok (), y, out)) :
    ∃ R N ops seq, Rung sentBits x y node.state_slot.val a R N ops seq blank out ∧
      Renews flowOf selectiveQp .host R.rest a N.rest ops := by
  unfold scalar.host.timeout.TransitionState.host_roce_selective_timeout at run
  obtain ⟨⟨r, x1, rows, out1⟩, expire, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok armed =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨transitions, rfl, rfl⟩ := closed run
  clear run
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
    obtain ⟨⟨r2, g1, q1, w1⟩, ran, expire⟩ := bound expire
    cases r2 with
    | Err e => simp at expire
    | Ok outcome =>
    simp only [bind_ok, uncurry] at expire
    cases outcome with
    | none =>
      cases same expire
      obtain ⟨due, rfl, rfl⟩ := passed ran
      rw [show ({ SourceTick.view s g1 x.packets with generator := g1, selective := put (some w1) } :
          scalar.SourceView) = SourceTick.view s g1 x.packets from by rw [put_back found]; rfl]
      exact ⟨_, _, _, _, (L.stale real).logged, flow, position, i, g1, none, token, L.index, L.first,
        L.generator, ⟨q, w1, put, kind, found, due⟩, rfl, rfl⟩
    | some res =>
      obtain ⟨due, quiet, kept⟩ := quieted ran
      obtain ⟨pfc, release, expire⟩ := bound expire
      obtain ⟨⟨r3, cursor, out2⟩, sent, expire⟩ := bound expire
      cases r3 with
      | Err e => simp at expire
      | Ok _ =>
      simp only [bind_ok, uncurry] at expire
      cases same expire
      have release' : released s.pfc cls (if res.remove_pause_park then some position else none) = ok pfc := by
        cases h : res.remove_pause_park <;> simpa [released, h, SourceTick.view] using release
      obtain ⟨release', records⟩ := released_unrecorded release'
      rw [owner] at sent
      obtain ⟨N, E, rest⟩ := L.live (y := { back _ with mechanism_transitions := transitions }) real
        (pfc := pfc) (sel := put (some w1)) (transitions := transitions) (g' := g1) kept records sent rfl
      exact ⟨_, N, _, _, E, flow, position, i, g,
        some ⟨g1, unrecorded pfc, put (some w1), res.tick_ns, res.timer_ns⟩, token, L.index, L.first, L.generator,
        ⟨q, w, put, kind, found, due, cls,
          ⟨res.timer_ns, res.tick_ns, none, none, res.remove_pause_park⟩, q1, w1, prio,
          by rw [← owner]; exact quiet, release', rfl, rfl, rfl⟩, rfl,
        rest⟩
  all_goals cases same expire

/-! ## The specification of the step -/

/-- **A live selective timeout is the specification's.** A sender out of retries
    stops and sends no timer. Any other sender repeats each packet between its
    oldest open packet and its highest sent one that is not acknowledged, counts
    one retry and starts one timer of a new generation. -/
theorem selectiveQp_refines {net : image.SimulationImage} {flow : event.FlowId}
    {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState}
    {back : Option roce_selective.RoceSelectiveSenderState → Option roce_selective.HostSelectiveRoceState}
    {a : Raw} {new : Renewal} (step : selectiveQp net flow pfc sel position g a (some new))
    (kind : g.kind = .Roce r) (found : scalar.selective.find_sender_mut sel flow = ok (some s, back))
    (valid : ∀ bound o ctrl, scalar.dcqcn_materialize r.controller false bound = ok (o, ctrl) →
      SelectiveProof.SenderInv g { r with controller := ctrl } s)
    (generation : s.timer_generation.val + 1 ≤ U64.max)
    (fits : a.key.time_ns.val + r.rto_ns.val ≤ U64.max) :
    ∃ s1, new.selective = back (some s1) ∧ s1.una_ord = s.una_ord ∧ s1.high_ord = s.high_ord ∧
      s1.acked = s.acked ∧
      if s.retry_count.val ≥ s.retry_limit.val then s1.exhausted = true ∧ new.deadline = none
      else s1.exhausted = false ∧ s1.retry_count.val = s.retry_count.val + 1 ∧
        s1.timer_generation.val = s.timer_generation.val + 1 ∧
        s1.active_timer_generation = s1.timer_generation ∧
        (∃ deadline, new.deadline = some deadline ∧ deadline.val = a.key.time_ns.val + r.rto_ns.val) ∧
        SelectiveProof.sliceSet s1.pending_repairs s1.una_ord.val s1.high_ord.val =
          SelectiveSpec.diffOrd (SelectiveSpec.rangeOrd s.una_ord.val s.high_ord.val)
            (SelectiveProof.sliceSet s.acked s.una_ord.val s.high_ord.val) := by
  obtain ⟨r', s', back', kind', found', live, cls, res, r1, s1, _, late, _, stored, _, due⟩ := step
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  have e := same (found.symm.trans found')
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨_, _, _, ctrl, upd, r2, ends, advanced, step, timer⟩ := applied live late
  cases ends
  rw [SelectiveProof.live_selective_timeout_refines (g := g)] at live
  have live := same live
  simp only [Bool.and_eq_true, SelectiveSpec.liveTimeout, SelectiveProof.selectiveSenderState,
    Bool.not_eq_true', decide_eq_true_eq] at live
  obtain ⟨upd', r3, s3, step', _, _, una, high, acked, post⟩ :=
    SelectiveProof.apply_selective_timeout_refines (valid _ _ _ advanced) live.1.1.1.1 (of_decide_eq_true live.1.1.1.2) a.key.time_ns
      generation fits
  have e := same (step.symm.trans step')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  refine ⟨s1, stored, una, high, acked, ?_⟩
  split at post
  · rename_i spent
    rw [ite_eq_left spent]
    exact ⟨post.2.2.1, by rw [due, timer, post.2.1]⟩
  · rename_i spent
    rw [ite_eq_right spent]
    obtain ⟨_, open', count, _, next, active, at', armed, repairs⟩ := post
    exact ⟨open', count, next, active, ⟨_, by rw [due, timer, armed], at'⟩, repairs⟩

end DispatchProof.HostArm
