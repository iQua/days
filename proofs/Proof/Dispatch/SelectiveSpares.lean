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
    {r r1 : image.RoceGenerator} {s s1 : Record} {back} {tick due : Option U64} (counted : Counted sel g) (kind : g.kind = .Roce r)
    (found : scalar.selective.find_sender_mut sel g.flow = ok (some s, back)) (kin : Kin r r1 s s1)
    (most : ∀ total, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok total →
      s.high_ord.val ≤ total.val → s1.high_ord.val ≤ total.val) (kind1 : g1.kind = .Roce r1)
    (S : Settles (Received r1 s1) True g0 g1) (flow : g0.flow = g.flow) (idle : Idle g0 → Idle g) :
    Advanced sel g ⟨g1, back (some s1), tick, due⟩ ∧
      (s1.high_ord = s.high_ord → ∀ other, Counted sel other → Counted (back (some s1)) other) := by
  have flow1 : g1.flow = g.flow := S.flow.trans flow
  obtain ⟨records, before, back1, now⟩ := found_before found (s' := s1) kin.flow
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
      (old : Counted sel other) : Counted (back (some s1)) other := by
    unfold Counted at old ⊢
    split at old <;> try exact old
    refine ⟨fun back' none' => ?_, fun t back' some' => ?_⟩
    · obtain ⟨_, back0, was, rel⟩ := before none'
      cases rel
      exact old.1 back0 was
    · obtain ⟨_, back0, was, rel⟩ := before some'
      cases rel with
      | some rel =>
      obtain ⟨total', count', C', order', timed'⟩ := old.2 _ back0 was
      rcases rel with rfl | ⟨rfl, rfl⟩
      · exact ⟨total', count', C', order', timed'⟩
      by_cases own : other.flow = g.flow
      · exact ⟨total', count', ⟨by rw [free own]; exact C'.within, fun idle => (C'.all idle).trans una⟩, kin.order order',
          timed'.1, timed1.2⟩
      · have same' := records_kept found kin.flow own
        rw [recordFor_some some', recordFor_some was] at same'
        cases same'
        exact ⟨total', count', C', order', timed'⟩
  refine ⟨?_, fun high other => spared fun _ => high⟩
  exact
    { fixed := by
        unfold fixedOf
        dsimp only
        rw [kind, kind1, flow1]
        dsimp only
        rw [kin.token, kin.mtu, kin.total]
      records
      others := fun other apart => spared fun own => absurd own apart
      counted := by
        unfold Counted
        dsimp only
        rw [kind1, flow1]
        dsimp only
        refine ⟨fun _ none' => (nomatch same (now.symm.trans none')), fun t back2 some' => ?_⟩
        have e := same (now.symm.trans some')
        simp only [Prod.mk.injEq, Option.some.injEq] at e
        obtain ⟨rfl, _⟩ := e
        exact ⟨total, count1, ⟨most total count C.within, fun done => (S.just done).elim received.mp fun old =>
          (C.all (idle old)).trans una⟩, kin.order order, timed1⟩
      rests := fun old => S.done (received.mpr ((C.all old).trans una)) }

/-- **A selective pair that sent nothing and settled**, on its host. -/
theorem selective_kept {sel : Option roce_selective.HostSelectiveRoceState} {g g0 g1 : image.FlowGeneratorState}
    {r r1 : image.RoceGenerator} {s s1 : Record} {back} {tick due : Option U64} (counted : Counted sel g) (kind : g.kind = .Roce r)
    (found : scalar.selective.find_sender_mut sel g.flow = ok (some s, back)) (kin : Kin r r1 s s1)
    (high : s1.high_ord = s.high_ord) (kind1 : g1.kind = .Roce r1)
    (S : Settles (Received r1 s1) True g0 g1) (flow : g0.flow = g.flow) (idle : Idle g0 → Idle g) :
    Spares sel g ⟨g1, back (some s1), tick, due⟩ := by
  obtain ⟨moved, others⟩ := selective_moved (tick := tick) (due := due) counted kind found kin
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
        (res.2.2.exhausted = false → res.2.2.active_timer_generation.val ≠ 0) := by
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
      exact Holds.pure fun _ _ => ⟨kin, pacer, token, fun on => by rw [off] at on; cases on⟩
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
        | exact ⟨⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, fun _ => by change g.val ≠ 0; simp at positive; omega⟩
        | cases is

/-- **What a live timeout of a selective pair keeps** of the pair and of the host. -/
theorem selective_spares {net : image.SimulationImage} {flow : event.FlowId}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {new : Renewal} (step : selectiveQp net flow sel position g a (some new)) (own : g.flow = flow)
    (counted : Counted sel g) : Spares sel g new := by
  obtain ⟨r, s, back, kind, found, live, cls, res, r1, s1, _, late, stored, _, _⟩ := step
  subst own
  have flight : s.una_ord.val < s.high_ord.val := by
    unfold roce_selective.live_selective_timeout at live
    split at live <;> [simp at live; skip]
    split at live <;> [scalar_tac; simp at live]
  obtain ⟨g', sel', t', d'⟩ := new
  dsimp only at stored late
  subst stored
  unfold scalar.selective.timeout at late
  rw [live, bind_ok] at late
  simp only [ite_true] at late
  obtain ⟨before, _, late⟩ := bound late
  obtain ⟨limit, _, late⟩ := bound late
  obtain ⟨⟨o, ctrl⟩, _, late⟩ := bound late
  dsimp only [uncurry] at late
  obtain ⟨advance, _, late⟩ := bound late
  obtain ⟨⟨res1, r2, s2⟩, expire, late⟩ := bound late
  dsimp only [uncurry] at late
  cases res1 with
  | Err e => simp at late
  | Ok u =>
  obtain ⟨kin, pacer, token, timed⟩ := selective_expiry _ expire u rfl
  dsimp only at kin pacer token timed late
  obtain ⟨⟨r3, s3, advance1, froze⟩, freeze, late⟩ := bound late
  dsimp only [uncurry] at late
  obtain ⟨c3, e3, e4⟩ : ∃ c, r3 = { r2 with controller := c } ∧ s2 = s3 := by
    split at freeze
    · obtain ⟨b1, _, freeze⟩ := bound freeze
      obtain ⟨⟨dc, da⟩, _, freeze⟩ := bound freeze
      cases same freeze; exact ⟨_, rfl, rfl⟩
    · cases same freeze; exact ⟨_, rfl, rfl⟩
  subst e3 e4
  obtain ⟨⟨r4, row⟩, trace, late⟩ := bound late
  dsimp only [uncurry] at late
  obtain rfl : r4 = { r2 with controller := c3 } := by
    cases same trace; rfl
  obtain ⟨⟨res5, g5, r5⟩, settle, late⟩ := bound late
  cases res5 with
  | Err e => simp [uncurry] at late
  | Ok t =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at late
  obtain ⟨rfl, rfl, rfl⟩ : g5 = g' ∧ r5 = r1 ∧ s2 = s1 := by
    cases before with
    | none => cases same late; exact ⟨rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, late⟩ := bound late
      obtain ⟨_, _, late⟩ := bound late
      cases same late; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨armed, rfl, kind1, S⟩ := selective_settles settle
  refine selective_kept counted kind found ?_ kin.high kind1 S rfl id
  exact
    { token := token.1
      mtu := congrArg (·.mtu_bytes) pacer
      total := congrArg (·.total_bytes) pacer
      flow := kin.flow
      una := Nat.le_of_eq (congrArg (·.val) kin.una.symm)
      order := fun old => by rw [kin.una, kin.high]; exact old
      timed := fun old => ⟨by dsimp only; rw [token.2]; exact old.1, fun left => by
        rw [kin.una, kin.high]; exact iff_of_true (timed left) flight⟩ }

end DispatchProof.HostArm
