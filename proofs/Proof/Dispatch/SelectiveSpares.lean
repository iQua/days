import Proof.Dispatch.TimeoutArm
import Proof.Dispatch.Recorded
import Proof.Dispatch.Settles

/-! # What a timer keeps of a selective pair

A selective pair has two records: one in its generator, and one in the host's table of selective senders. `Kin` says what a
step may do to them. `selective_kept` takes such a step to the host: the search in the table finds the same records as
before, except for the one that the step rewrote (`found_before`). `selective_spares` is the live timeout. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion Sizes FelProof.Live

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## A step of the pair -/

/-- **What a step keeps of the two records.** Packets may be acknowledged, and the timer runs while a packet is in flight. -/
structure Kin (r r' : image.RoceGenerator) (s s' : Record) : Prop where
  token : r'.pacing_timer_payload = r.pacing_timer_payload
  mtu : r'.pacer.mtu_bytes = r.pacer.mtu_bytes
  total : r'.pacer.total_bytes = r.pacer.total_bytes
  flow : s'.flow = s.flow
  una : s.una_ord.val ≤ s'.una_ord.val
  order : s.una_ord.val ≤ s.high_ord.val → s'.una_ord.val ≤ s'.high_ord.val
  timed : Timed r s → Timed r' s'

/-- **A selective pair that took such a step and settled**, on its host. `settle` may start from `g0`, which has the flow of
    `g`. `most` says that the pair sent no packet past its end. -/
theorem selective_moved {sel : Option roce_selective.HostSelectiveRoceState} {g g0 g1 : image.FlowGeneratorState}
    {r r1 : image.RoceGenerator} {s s1 : Record} {c c1 : Option nscc.NsccSender} {back} {tick due : Option U64} (counted : Counted sel g) (kind : g.kind = .Roce r)
    (found : scalar.selective.find_sender_mut sel g.flow = ok (some (s, c), back)) (shape : c1.isSome = c.isSome)
    (kin : Kin r r1 s s1)
    (most : ∀ total, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok total →
      s.high_ord.val ≤ total.val → s1.high_ord.val ≤ total.val) (kind1 : g1.kind = .Roce r1)
    (S : Settles (Received r1 s1) True g0 g1) (flow : g0.flow = g.flow) (idle : Idle g0 → Idle g) :
    Advanced sel g ⟨g1, back (some (s1, c1)), tick, due⟩ ∧
      (s1.high_ord = s.high_ord → ∀ other, Counted sel other → Counted (back (some (s1, c1))) other) := by
  have flow1 : g1.flow = g.flow := S.flow.trans flow
  have moved := found_before found kin.flow shape
  have now := moved.record
  have counted0 := counted
  unfold Counted at counted0
  rw [kind] at counted0
  obtain ⟨total, count, C, order, timed⟩ := counted0.2 _ _ found
  have count1 : roce_selective.total_packets r1.pacer.mtu_bytes r1.pacer.total_bytes = ok total := by
    rw [kin.mtu, kin.total]; exact count
  have received : Received r1 s1 ↔ total.val ≤ s1.una_ord.val :=
    received_iff.trans ⟨fun ⟨n, two, all⟩ => by cases same (count1.symm.trans two); exact all, fun all => ⟨total, count1, all⟩⟩
  have timed1 := kin.timed timed
  have una := kin.una
  have spared {other : image.FlowGeneratorState} (free : other.flow = g.flow → s1.high_ord = s.high_ord)
      (old : Counted sel other) : Counted (back (some (s1, c1))) other := by
    by_cases own : other.flow = g.flow
    swap; · exact old.of_record (moved.others _ own)
    unfold Counted at old ⊢
    split at old <;> try exact old
    rw [own] at old ⊢
    obtain ⟨total', count', C', order', timed'⟩ := old.2 _ _ found
    refine ⟨fun _ none' => (by rw [recordFor_none none'] at now; cases now), fun t _ some' => ?_⟩
    have eq := Option.some.inj ((recordFor_some some').symm.trans now)
    rw [eq]
    exact ⟨total', count', ⟨by rw [free own]; exact C'.within, fun done => (C'.all done).trans una⟩,
      kin.order order', timed'.1, timed1.2⟩
  refine ⟨?_, fun high other => spared fun _ => high⟩
  exact
    { fixed := by
        unfold fixedOf
        dsimp only
        rw [kind, kind1, flow1]
        dsimp only
        rw [kin.token, kin.mtu, kin.total]
      records := moved.records
      others := fun other apart => spared fun own => absurd own apart
      counted := by
        unfold Counted
        dsimp only
        rw [kind1, flow1]
        dsimp only
        refine ⟨fun _ none' => (by rw [recordFor_none none'] at now; cases now), fun t _ some' => ?_⟩
        have eq := Option.some.inj ((recordFor_some some').symm.trans now)
        rw [eq]
        exact ⟨total, count1, ⟨most total count C.within, fun done => (S.just done).elim received.mp fun old =>
          (C.all (idle old)).trans una⟩, kin.order order, timed1⟩
      rests := fun old => S.done (received.mpr ((C.all old).trans una)) }

/-- **A selective pair that sent nothing and settled**, on its host. -/
theorem selective_kept {sel : Option roce_selective.HostSelectiveRoceState} {g g0 g1 : image.FlowGeneratorState}
    {r r1 : image.RoceGenerator} {s s1 : Record} {c c1 : Option nscc.NsccSender} {back} {tick due : Option U64} (counted : Counted sel g) (kind : g.kind = .Roce r)
    (found : scalar.selective.find_sender_mut sel g.flow = ok (some (s, c), back)) (shape : c1.isSome = c.isSome)
    (kin : Kin r r1 s s1)
    (high : s1.high_ord = s.high_ord) (kind1 : g1.kind = .Roce r1)
    (S : Settles (Received r1 s1) True g0 g1) (flow : g0.flow = g.flow) (idle : Idle g0 → Idle g) :
    Spares sel g ⟨g1, back (some (s1, c1)), tick, due⟩ := by
  obtain ⟨moved, others⟩ := selective_moved (tick := tick) (due := due) counted kind found shape kin
    (fun _ _ most => by rw [high]; exact most) kind1 S flow idle
  exact ⟨moved.fixed, moved.records, others high, moved.counted, moved.rests⟩

/-! ## The timeout -/

/-- What the timeout keeps of a record. -/
private structure Same (s s' : Record) : Prop where
  flow : s'.flow = s.flow
  una : s'.una_ord = s.una_ord
  high : s'.high_ord = s.high_ord

private theorem cleared (s : Record) (i : Std.Usize) :
    Holds (roce_selective.exhaust_selective_sender_loop s i) fun res =>
      res.1 = s.flow ∧ res.2.2.2.1 = s.una_ord ∧ res.2.2.2.2.1 = s.high_ord := by
  revert s i
  refine roce_selective.exhaust_selective_sender_loop.fixpoint_induct
    (fun loop => ∀ s i, Holds (loop s i) fun res =>
      res.1 = s.flow ∧ res.2.2.2.1 = s.una_ord ∧ res.2.2.2.2.1 = s.high_ord) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih s i
    dsimp only
    split
    · exact Holds.bind fun pending _ => Holds.bind fun next _ => ih _ _
    · exact Holds.pure ⟨rfl, rfl, rfl⟩

/-- **The step of a due timer** keeps the size of the pair and the counters of its record. Then
    the sender is out of retries, or a timer is armed. -/
private theorem selective_expiry {r : image.RoceGenerator} {s : Record} {now : U64} :
    Holds (roce_selective.apply_selective_timeout r s now) fun res =>
      ∀ u, res.1 = .Ok u → Same s res.2.2 ∧ res.2.1.pacer = r.pacer ∧
        (res.2.1.pacing_timer_payload = r.pacing_timer_payload ∧ res.2.1.rto_ns = r.rto_ns) ∧
        (res.2.2.exhausted = false → res.2.2.active_timer_generation.val ≠ 0) ∧
        (res.2.2.exhausted = true ∨ u.armed_deadline_ns ≠ none) := by
  unfold roce_selective.apply_selective_timeout
  split
  · refine Holds.bind fun out ran => Holds.pair (Holds.pair ?_)
    have spent : ∀ v, out.1 = .Ok v → Same s out.2.2 ∧ out.2.1.pacer = r.pacer ∧
        (out.2.1.pacing_timer_payload = r.pacing_timer_payload ∧ out.2.1.rto_ns = r.rto_ns) ∧ out.2.2.exhausted = true := by
      refine (?_ : Holds (roce_selective.exhaust_selective_sender r s false) fun out => ∀ v, out.1 = .Ok v →
        Same s out.2.2 ∧ out.2.1.pacer = r.pacer ∧ (out.2.1.pacing_timer_payload = r.pacing_timer_payload ∧ out.2.1.rto_ns = r.rto_ns) ∧
          out.2.2.exhausted = true) out ran
      unfold roce_selective.exhaust_selective_sender
      refine Holds.bind fun fields loop => ?_
      obtain ⟨flow, una, high⟩ := cleared s _ fields loop
      simp only [Bool.false_eq_true, ite_false, bind_ok, uncurry]
      unwind
      all_goals intro v is
      all_goals first
        | exact ⟨⟨flow, una, high⟩, rfl, ⟨rfl, rfl⟩, rfl⟩
        | cases is
    cases ok' : out.1 with
    | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]; unwind; intro v is; cases is
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨kin, pacer, token, off⟩ := spent v ok'
      exact Holds.pure fun _ _ => ⟨kin, pacer, token, (fun on => by rw [off] at on; cases on), .inl off⟩
  · refine Holds.bind fun count _ => Holds.bind fun filled _ => Holds.pair (Holds.bind fun next more => ?_)
    have more := same more
    subst more
    cases gen : U64.checked_add s.timer_generation 1#u64 with
    | none =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      unwind; intro v is; cases is
    | some g =>
      have positive := plus gen
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      unwind
      all_goals intro v is
      all_goals first
        | (cases is
           exact ⟨⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, (fun _ => by change g.val ≠ 0; simp at positive; omega), .inr nofun⟩)
        | cases is

/-- The timer step acts on this flow and keeps the kind of its controller.
    These facts do not require the host invariant. -/
theorem selective_timeout_rows {g g' : image.FlowGeneratorState} {r r1 : image.RoceGenerator} {s s1 : Record}
    {c c1 : Option nscc.NsccSender} {a : Raw} {cls : U8} {stop : U64} {res : scalar.selective.SelectiveTimeoutResult}
    (live : roce_selective.live_selective_timeout r s a.payload a.key.time_ns = ok true)
    (late : scalar.selective.timeout g r s c a.target a g.flow cls stop false = ok (.Ok (some res), g', r1, s1, c1)) :
    c1.isSome = c.isSome ∧ Kin r r1 s s1 ∧ s1.high_ord = s.high_ord ∧ g'.kind = .Roce r1 ∧
      Settles (Received r1 s1) True g g' ∧ (s1.exhausted = true ∨ res.timer_ns ≠ none) := by
  have flight : s.una_ord.val < s.high_ord.val := by
    unfold roce_selective.live_selective_timeout at live
    split at live <;> [simp at live; skip]
    split at live <;> [scalar_tac; simp at live]
  unfold scalar.selective.timeout at late
  rw [live, bind_ok] at late
  simp only [ite_true] at late
  obtain ⟨before, _, late⟩ := bound late
  obtain ⟨limit, _, late⟩ := bound late
  obtain ⟨⟨o, ctrl⟩, _, late⟩ := bound late
  dsimp only [uncurry] at late
  obtain ⟨advance, _, late⟩ := bound late
  obtain ⟨⟨rp, waiting⟩, waited, late⟩ := bound late
  have rp_eq : rp = r.pacer := by
    split at waited
    · obtain ⟨_, _, waited⟩ := bound waited
      cases same waited; rfl
    · cases same waited; rfl
  subst rp
  dsimp only [uncurry] at late
  obtain ⟨⟨res1, r2, s2⟩, expire, late⟩ := bound late
  dsimp only [uncurry] at late
  cases res1 with
  | Err e => simp at late
  | Ok u =>
  obtain ⟨kin, pacer, token, timed, acted⟩ := selective_expiry _ expire u rfl
  dsimp only at kin pacer token timed acted late
  obtain ⟨⟨c2, put⟩, expired, late⟩ := bound late
  have shape : ∀ c', (put c').isSome = c.isSome := by
    cases c with
    | none => cases same expired; exact fun _ => rfl
    | some _ =>
      unfold scalar.selective.timed_out at expired
      obtain ⟨_, _, expired⟩ := bound expired
      cases same expired; exact fun _ => rfl
  dsimp only [uncurry] at late
  obtain ⟨⟨dc, advance1, froze⟩, _, late⟩ := bound late
  dsimp only [uncurry] at late
  obtain ⟨row, _, late⟩ := bound late
  obtain ⟨⟨res5, g5, r5, c5⟩, settle, late⟩ := bound late
  cases res5 with
  | Err e => simp [uncurry] at late
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at late
  obtain ⟨rfl, rfl, rfl, rfl, timer⟩ : g5 = g' ∧ r5 = r1 ∧ s2 = s1 ∧ put c5 = c1 ∧ res.timer_ns = u.armed_deadline_ns := by
    cases before with
    | none => cases same late; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, late⟩ := bound late
      obtain ⟨_, _, late⟩ := bound late
      cases same late; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, armed, rfl, kind1, S⟩ := selective_settles settle
  refine ⟨shape c5, ?_, kin.high, kind1, S, by rw [timer]; exact acted⟩
  exact
    { token := token.1
      mtu := congrArg (·.mtu_bytes) pacer
      total := congrArg (·.total_bytes) pacer
      flow := kin.flow
      una := Nat.le_of_eq (congrArg (·.val) kin.una.symm)
      order := fun old => by rw [kin.una, kin.high]; exact old
      timed := fun old => ⟨by dsimp only; rw [token.2]; exact old.1, fun left => by
        rw [kin.una, kin.high]; exact iff_of_true (timed left) flight⟩ }

/-- **What a live timeout of a selective pair keeps** of the pair and of the host. -/
theorem selective_spares {net : image.SimulationImage} {flow : event.FlowId}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {new : Renewal} (step : selectiveQp net flow sel position g a (some new)) (own : g.flow = flow)
    (counted : Counted sel g) : Spares sel g new := by
  obtain ⟨r, ⟨s, c⟩, back, kind, found, live, cls, res, r1, s1, c1, _, late, stored, _, _⟩ := step
  subst own
  dsimp only at live late
  obtain ⟨g', sel', t', d'⟩ := new
  dsimp only at stored late
  subst stored
  obtain ⟨shape, kin, high, kind1, S, _⟩ := selective_timeout_rows live late
  exact selective_kept counted kind found shape kin high kind1 S rfl id

/-- A pacing tick leaves the controller and the recovery row intact. -/
theorem selective_tick_rows {ctx : scalar.host.pair.Context} {g g2 : image.FlowGeneratorState} {r r2 : image.RoceGenerator}
    {s : Record} {c c2 : Option nscc.NsccSender} {rows rows' : scalar.host.RoceRows} {tick : Option U64}
    (ran : scalar.host.pair.selective_tick ctx g r s c rows = ok (.Ok tick, g2, r2, c2, rows')) :
    c2 = c ∧ Kin r r2 s s ∧ g2.kind = .Roce r2 ∧
      Settles (Received r2 s) True { g with next_emission := { g.next_emission with status := .Blocked } } g2 := by
  unfold scalar.host.pair.selective_tick at ran
  obtain ⟨before, _, ran⟩ := bound ran
  obtain ⟨⟨se, b⟩, freed, ran⟩ := bound ran
  dsimp only [uncurry] at ran
  obtain ⟨b1, _, ran⟩ := bound ran
  obtain ⟨⟨s1, frozen⟩, choose, ran⟩ := bound ran
  dsimp only [uncurry] at ran
  obtain ⟨⟨o, ctrl⟩, _, ran⟩ := bound ran
  dsimp only [uncurry] at ran
  obtain ⟨⟨res, g3, r3, c3⟩, settle, ran⟩ := bound ran
  cases res with
  | Err e => simp [uncurry] at ran
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at ran
  obtain rfl : s = s1 := by
    split at choose <;> (cases same choose; rfl)
  obtain ⟨rfl, rfl, rfl, rfl⟩ : t = tick ∧ g3 = g2 ∧ r3 = r2 ∧ c3 = c2 := by
    cases before with
    | none => cases same ran; exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, ran⟩ := bound ran
      obtain ⟨_, _, ran⟩ := bound ran
      cases same ran; exact ⟨rfl, rfl, rfl, rfl⟩
  cases same freed
  obtain ⟨control, armed, rfl, kind1, S⟩ := selective_settles settle
  exact ⟨control, ⟨rfl, rfl, rfl, rfl, le_refl _, id, id⟩, kind1, S⟩

end DispatchProof.HostArm
