import Proof.Dispatch.Sizes
import Proof.Dispatch.TimeoutArm
import Proof.Dispatch.Route

/-! # What a selective timeout keeps

A live timeout of a selective pair keeps the flow, the size and the counters of the
pair (`selective_timeout`), and the search in the host's table of selective records
finds the same records as before, except for the one that the timeout rewrote
(`found_before`). `selective_spares` puts the two together, for `Timing.spares`. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion Sizes FelProof.Live

abbrev Record := roce_selective.RoceSelectiveSenderState

/-! ## The timeout -/

/-- What the timeout keeps of a record. -/
structure Kin (s s' : Record) : Prop where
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
theorem selective_expiry {r : image.RoceGenerator} {s : Record} {now : U64} :
    Holds (roce_selective.apply_selective_timeout r s now) fun res =>
      ∀ u, res.1 = .Ok u → Kin s res.2.2 ∧ res.2.1.pacer = r.pacer ∧
        (res.2.1.pacing_timer_payload = r.pacing_timer_payload ∧ res.2.1.rto_ns = r.rto_ns) ∧
        (res.2.2.exhausted = false → res.2.2.active_timer_generation.val ≠ 0) := by
  unfold roce_selective.apply_selective_timeout
  split
  · refine Holds.bind fun out ran => Holds.pair (Holds.pair ?_)
    have spent : ∀ v, out.1 = .Ok v → Kin s out.2.2 ∧ out.2.1.pacer = r.pacer ∧
        (out.2.1.pacing_timer_payload = r.pacing_timer_payload ∧ out.2.1.rto_ns = r.rto_ns) ∧ out.2.2.exhausted = true := by
      refine (?_ : Holds (roce_selective.exhaust_selective_sender r s false) fun out => ∀ v, out.1 = .Ok v →
        Kin s out.2.2 ∧ out.2.1.pacer = r.pacer ∧ (out.2.1.pacing_timer_payload = r.pacing_timer_payload ∧ out.2.1.rto_ns = r.rto_ns) ∧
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

/-- A pair that is `Finished` after the timeout has all its packets acknowledged, or it was
    parked so before. -/
theorem settled {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : Record} {parked : image.GeneratorStatus} :
    Holds (scalar.selective.settle_selective_sender g r s parked) fun g' => g'.flow = g.flow ∧
      (Idle g' → parked = .Finished ∨ ∃ total, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes =
        ok total ∧ total.val ≤ s.una_ord.val) := by
  unfold scalar.selective.settle_selective_sender
  refine Holds.bind fun status ran => Holds.bind fun flight _ => Holds.pure ⟨rfl, ?_⟩
  intro idle
  have idle : status = .Finished := idle
  subst idle
  unfold roce_selective.settled_selective_status at ran
  obtain ⟨done, whole, ran⟩ := bound ran
  cases done with
  | true =>
    unfold roce_selective.is_complete at whole
    obtain ⟨total, count, whole⟩ := bound whole
    have := same whole
    exact .inr ⟨total, count, by simpa using this⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at ran
    split at ran
    · refine absurd rfl ((?_ : Holds (roce_selective.selective_armed_status r s) fun status => status ≠ .Finished) _ ran)
      unfold roce_selective.selective_armed_status
      unwind
      all_goals simp
    · split at ran
      · cases same ran
      · exact .inl (same ran)

/-- A restart of the pacer keeps the size and the token, and finishes no pair. -/
theorem restarted {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : Record} {now stop : U64} :
    Holds (scalar.selective.restart_selective_pacer g r s now stop false) fun res =>
      res.2.1.flow = g.flow ∧ (Idle res.2.1 → Idle g) ∧
        (res.2.2.pacer.mtu_bytes = r.pacer.mtu_bytes ∧ res.2.2.pacer.total_bytes = r.pacer.total_bytes) ∧
        res.2.2.pacing_timer_payload = r.pacing_timer_payload ∧ res.2.2.rto_ns = r.rto_ns := by
  intro res run
  unfold scalar.selective.restart_selective_pacer at run
  simp only [Bool.false_eq_true, ite_false] at run
  repeat' first
    | (cases same run; done)
    | (cases same run; exact ⟨rfl, id, ⟨rfl, rfl⟩, rfl, rfl⟩)
    | (cases same run; exact ⟨rfl, (fun idle => by cases idle), ⟨rfl, rfl⟩, rfl, rfl⟩)
    | split at run
    | (obtain ⟨_, _, run⟩ := bound run)

/-- **A live timeout of a selective pair** keeps the flow, the size and the token of the pair,
    and the counters of its record. If the pair is done afterwards, all is acknowledged. -/
theorem selective_timeout {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : Record} {node : event.NodeId}
    {a : event.Event} {flow : event.FlowId} {cls : U8} {stop : U64} {full : Bool} (busy : ¬Idle g) :
    Holds (scalar.selective.timeout g r s node a flow cls stop full) fun res =>
      ∀ out, res.1 = .Ok (some out) → res.2.1.flow = g.flow ∧ res.2.1.kind = .Roce res.2.2.1 ∧ Kin s res.2.2.2 ∧
        (res.2.2.1.pacer.mtu_bytes = r.pacer.mtu_bytes ∧ res.2.2.1.pacer.total_bytes = r.pacer.total_bytes) ∧
        (res.2.2.1.pacing_timer_payload = r.pacing_timer_payload ∧ res.2.2.1.rto_ns = r.rto_ns) ∧
        (res.2.2.2.exhausted = false → res.2.2.2.active_timer_generation.val ≠ 0) ∧
        (Idle res.2.1 → ∃ total, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok total ∧
          total.val ≤ s.una_ord.val) := by
  have close : ∀ {g1 g2 : image.FlowGeneratorState} {r1 : image.RoceGenerator} {s1 : Record} {parked : image.GeneratorStatus},
      g1.flow = g.flow → (r1.pacer.mtu_bytes = r.pacer.mtu_bytes ∧ r1.pacer.total_bytes = r.pacer.total_bytes) →
      Kin s s1 → parked ≠ .Finished → scalar.selective.settle_selective_sender g1 r1 s1 parked = ok g2 →
      g2.flow = g.flow ∧ (Idle g2 → ∃ total, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok total ∧
        total.val ≤ s.una_ord.val) := by
    intro g1 g2 r1 s1 parked flow size kin open' run
    obtain ⟨flow', done⟩ := settled _ run
    refine ⟨flow'.trans flow, fun idle => ?_⟩
    obtain ⟨total, count, all⟩ := (done idle).resolve_left open'
    exact ⟨total, by rw [← size.1, ← size.2]; exact count, by rw [← kin.una]; exact all⟩
  unfold scalar.selective.timeout
  refine Holds.bind fun live _ => ?_
  cases live with
  | false => exact Holds.pure fun out is => by cases is
  | true =>
  simp only [ite_true]
  refine Holds.bind fun before _ => Holds.bind fun limit _ => Holds.bind fun drawn _ => Holds.pair <|
    Holds.bind fun advance _ => Holds.bind fun ended ran => Holds.pair (Holds.pair ?_)
  have step := selective_expiry _ ran
  cases ok' : ended.1 with
  | Err e => exact Holds.pure fun out is => by cases is
  | Ok u =>
  obtain ⟨kin, pacer, token, timed⟩ := step u ok'
  dsimp only
  have size : ended.2.1.pacer.mtu_bytes = r.pacer.mtu_bytes ∧ ended.2.1.pacer.total_bytes = r.pacer.total_bytes := by
    rw [pacer]; exact ⟨rfl, rfl⟩
  cases u.exhausted_now with
  | true =>
    simp only [ite_true]
    refine Holds.bind fun mode _ => Holds.bind fun froze _ => Holds.pair <| Holds.bind fun row _ =>
      Holds.bind fun parked status => Holds.pair <| Holds.bind fun g2 settle => Holds.bind fun remove _ => ?_
    have calm : parked.1 = g ∧ parked.2 ≠ .Finished := by
      split at status <;> obtain rfl := same status
      · exact ⟨rfl, by simp⟩
      · exact ⟨rfl, busy⟩
    obtain ⟨flow', done⟩ := close (by rw [calm.1]) (by exact size) kin calm.2 settle
    cases before with
    | none => exact Holds.pure fun _ _ => ⟨flow', rfl, kin, size, token, timed, done⟩
    | some _ =>
      exact Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.pure fun _ _ => ⟨flow', rfl, kin, size, token, timed, done⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine Holds.bind fun begun restart => Holds.pair (Holds.pair ?_)
    obtain ⟨flow1, idle1, size1, token1⟩ := restarted _ restart
    cases begun.1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      unwind; intro out is; cases is
    | Ok tick =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine Holds.bind fun traced trace => Holds.pair (Holds.pair ?_)
    have stays : traced.1 = begun.2.1 ∧ traced.2.1 = begun.2.2 := by
      split at trace
      · obtain ⟨b, _, trace⟩ := bound trace
        obtain ⟨picked, pick, trace⟩ := bound trace
        obtain rfl := same trace
        refine ⟨rfl, ?_⟩
        split at pick
        · obtain ⟨_, _, pick⟩ := bound pick
          obtain rfl := same pick; rfl
        · obtain rfl := same pick; rfl
      · obtain rfl := same trace; exact ⟨rfl, rfl⟩
    refine Holds.bind fun parked status => Holds.pair <| Holds.bind fun g2 settle => Holds.bind fun remove _ => ?_
    have calm : parked.1 = traced.1 ∧ parked.2 ≠ .Finished := by
      split at status <;> obtain rfl := same status
      · exact ⟨rfl, by simp⟩
      · exact ⟨rfl, fun idle => busy (idle1 (by rw [← stays.1]; exact idle))⟩
    have size2 : traced.2.1.pacer.mtu_bytes = r.pacer.mtu_bytes ∧ traced.2.1.pacer.total_bytes = r.pacer.total_bytes := by
      rw [stays.2]; exact ⟨size1.1.trans size.1, size1.2.trans size.2⟩
    have token2 : traced.2.1.pacing_timer_payload = r.pacing_timer_payload ∧ traced.2.1.rto_ns = r.rto_ns := by
      rw [stays.2]; exact ⟨token1.1.trans token.1, token1.2.trans token.2⟩
    obtain ⟨flow', done⟩ := close (by rw [calm.1, stays.1, flow1]) size2 kin calm.2 settle
    cases before with
    | none => exact Holds.pure fun _ _ => ⟨flow', rfl, kin, size2, token2, timed, done⟩
    | some _ =>
      exact Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.pure fun _ _ => ⟨flow', rfl, kin, size2, token2, timed, done⟩

/-! ## The table of records -/

/-- **A search finds the same place** after one entry was rewritten that keeps its flow. -/
theorem place_kept {items items' : Slice Record} (same' : ∀ i : Nat, (items'.val[i]?).map (·.flow) = (items.val[i]?).map (·.flow))
    {flow : event.FlowId} {o : Option Usize}
    (run : scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items' flow = ok o) :
    scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow = ok o := by
  have length : items'.val.length = items.val.length := by
    have := congrArg List.length (List.ext_getElem? (l₁ := items'.val.map (·.flow)) (l₂ := items.val.map (·.flow))
      fun i => by simpa only [List.getElem?_map] using same' i)
    simpa using this
  have reads : ∀ {i : Usize} {t : Record}, Slice.index_usize items' i = ok t →
      ∃ t', Slice.index_usize items i = ok t' ∧ t'.flow = t.flow := by
    intro i t read
    have at' := DispatchProof.Route.slice_at read
    have one := same' i.val
    rw [at'] at one
    obtain ⟨t', here, eq⟩ := Option.map_eq_some_iff.mp one.symm
    exact ⟨t', by unfold Slice.index_usize; simp [here], eq⟩
  have loop : ∀ low high, Holds (scalar.flow_position_loop
      roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items' flow low high) fun res =>
      scalar.flow_position_loop roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow low high =
        ok res := by
    refine scalar.flow_position_loop.fixpoint_induct _ items' flow
      (fun loop => ∀ low high, Holds (loop low high) fun res =>
        scalar.flow_position_loop roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow low
          high = ok res) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step low high res run
      beta_reduce at run
      rw [scalar.flow_position_loop]
      split at run
      · rename_i less
        rw [ite_eq_left less]
        obtain ⟨_, one, run⟩ := bound run
        obtain ⟨_, two, run⟩ := bound run
        obtain ⟨_, three, run⟩ := bound run
        obtain ⟨t, read, run⟩ := bound run
        obtain ⟨t', read', eq⟩ := reads read
        obtain ⟨f, called, run⟩ := bound run
        have called' : scalar.OfFlow.flow roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow t' = ok f := by
          rw [← called]
          simp only [
            roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, eq]
        rw [one, bind_ok, two, bind_ok, three, bind_ok, read', bind_ok, called', bind_ok]
        split at run
        · rename_i below
          rw [ite_eq_left below]
          obtain ⟨_, four, run⟩ := bound run
          rw [four, bind_ok]
          exact step _ _ _ run
        · rename_i below
          rw [ite_eq_right below]
          exact step _ _ _ run
      · rename_i less
        rw [ite_eq_right less]; exact run
  unfold scalar.flow_position at run ⊢
  have len : Slice.len items' = Slice.len items := UScalar.eq_of_val_eq (by simpa using length)
  rw [len] at run
  obtain ⟨⟨f, low⟩, search, run⟩ := bound run
  dsimp only at run ⊢
  rw [loop _ _ _ search, bind_ok]
  change (if low < Slice.len items then _ else _) = _ at run
  change (if low < Slice.len items then _ else _) = _
  split at run
  · rename_i less
    rw [ite_eq_left less]
    obtain ⟨t, read, run⟩ := bound run
    obtain ⟨t', read', eq⟩ := reads read
    obtain ⟨f', called, run⟩ := bound run
    have called' : scalar.OfFlow.flow roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow t' = ok f' := by
      rw [← called]
      simp only [
        roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow.flow, eq]
    rw [read', bind_ok]
    exact (congrArg (fun m => Aeneas.Std.bind m _) called').trans ((bind_ok _ _).trans run)
  · rename_i less
    rw [ite_eq_right less]; exact run

/-- **The record that was found, rewritten.** The table has the same flows, and a search in it
    finds the record that the old table has for this flow, or the new one in place of `s`. -/
theorem found_before {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {s s' : Record} {back}
    (found : scalar.selective.find_sender_mut sel flow = ok (some s, back)) (keeps : s'.flow = s.flow) :
    recorded (back (some s')) = recorded sel ∧
      (∀ {other o back'}, scalar.selective.find_sender_mut (back (some s')) other = ok (o, back') →
        ∃ o0 back0, scalar.selective.find_sender_mut sel other = ok (o0, back0) ∧ Option.Rel (fun a b => a = b ∨ a = s ∧ b = s') o0 o) ∧
      ∃ back', scalar.selective.find_sender_mut (back (some s')) flow = ok (some s', back') := by
  cases sel with
  | none => cases same found
  | some state =>
  unfold scalar.selective.find_sender_mut at found
  dsimp only at found
  obtain ⟨o, search, found⟩ := bound found
  cases o with
  | none => cases same found
  | some position =>
  dsimp only at found
  obtain ⟨⟨s0, put⟩, index, found⟩ := bound found
  have e := same found
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold Slice.index_mut_usize at index
  obtain ⟨s1, read, index⟩ := bound index
  have e := same index
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have at' := DispatchProof.Route.slice_at read
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at'
  dsimp only
  have value : (state.senders.set position s').val = state.senders.val.set position.val s' := Slice.set_val_eq _ _ _
  have flows : ∀ i : Nat, ((state.senders.set position s').val[i]?).map (·.flow) = (state.senders.val[i]?).map (·.flow) := by
    intro i
    rw [value]
    by_cases here : position.val = i
    · subst here
      rw [List.getElem?_set_self inside, at']; exact congrArg some keeps
    · rw [List.getElem?_set_ne here]
  have entry : ∀ (p : Usize) (t : Record), Slice.index_usize (state.senders.set position s') p = ok t →
      ∃ t0, Slice.index_usize state.senders p = ok t0 ∧ (t0 = t ∨ t0 = s1 ∧ t = s') := by
    intro p t got
    have now := DispatchProof.Route.slice_at got
    rw [value] at now
    by_cases here : position.val = p.val
    · obtain rfl := UScalar.eq_of_val_eq here
      rw [List.getElem?_set_self inside] at now
      obtain rfl := Option.some.inj now
      exact ⟨_, read, .inr ⟨rfl, rfl⟩⟩
    · rw [List.getElem?_set_ne here] at now
      exact ⟨t, by unfold Slice.index_usize; simp [now], .inl rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold recorded
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [value]; exact List.ext_getElem? fun i => by simpa only [List.getElem?_map, value] using flows i
  · intro other o back' run
    unfold scalar.selective.find_sender_mut at run ⊢
    dsimp only at run ⊢
    obtain ⟨o1, search', run⟩ := bound run
    rw [place_kept flows search', bind_ok]
    cases o1 with
    | none => obtain ⟨rfl, _⟩ := Prod.mk.inj (same run); exact ⟨_, _, rfl, .none⟩
    | some p =>
      dsimp only at run ⊢
      obtain ⟨⟨t, put⟩, index', run⟩ := bound run
      obtain ⟨rfl, _⟩ := Prod.mk.inj (same run)
      unfold Slice.index_mut_usize at index' ⊢
      obtain ⟨t1, got, index'⟩ := bound index'
      obtain ⟨rfl, _⟩ := Prod.mk.inj (same index')
      obtain ⟨t0, was, kin'⟩ := entry p t1 got
      rw [was]
      exact ⟨_, _, by simp only [bind_tc_ok, bind_ok, uncurry]; rfl, .some kin'⟩
  · unfold scalar.selective.find_sender_mut
    dsimp only
    rw [place_kept (items := state.senders.set position s') (fun i => (flows i).symm) search, bind_ok]
    unfold Slice.index_mut_usize
    have now : Slice.index_usize (state.senders.set position s') position = ok s' := by
      unfold Slice.index_usize; simp [value, inside]
    dsimp only
    rw [now]
    exact ⟨_, by simp only [bind_tc_ok, bind_ok, uncurry]; rfl⟩

/-! ## The timeout in the host's table -/

/-- **What a live timeout of a selective pair keeps** of the pair and of the host. -/
theorem selective_spares {net : image.SimulationImage} {flow : event.FlowId} {pfc : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {new : Renewal} (step : selectiveQp net flow pfc sel position g a (some new)) (own : g.flow = flow)
    (counted : Counted sel g) : Spares sel g new := by
  have busy : ¬Idle g := anyQp_live (.inr (.inl step)) own counted
  obtain ⟨r, s, back, kind, found, live, cls, res, r1, s1, _, late, _, stored, _, _⟩ := step
  have flight : s.una_ord.val < s.high_ord.val := by
    unfold roce_selective.live_selective_timeout at live
    split at live <;> [simp at live; skip]
    split at live <;> [scalar_tac; simp at live]
  subst own
  obtain ⟨flow', kind', kin, size, token, timed, done⟩ := selective_timeout busy _ late _ rfl
  dsimp only at flow' kind' kin size token timed done
  have runs : s1.exhausted = false → (s1.active_timer_generation.val ≠ 0 ↔ s1.una_ord.val < s1.high_ord.val) := fun left => by
    rw [kin.una, kin.high]; exact iff_of_true (timed left) flight
  obtain ⟨records, before, now⟩ := found_before found kin.flow
  rw [← stored] at records before now
  have others : ∀ other, Counted sel other → Counted new.selective other := by
    intro other old
    unfold Counted at old ⊢
    split at old <;> try exact old
    refine ⟨fun back' none' => ?_, fun t back' some' => ?_⟩
    · obtain ⟨_, back0, was, rel⟩ := before none'
      cases rel
      exact old.1 back0 was
    · obtain ⟨_, back0, was, rel⟩ := before some'
      cases rel with
      | some rel =>
      obtain ⟨total, count, C, order, clock⟩ := old.2 _ back0 was
      rcases rel with rfl | ⟨rfl, rfl⟩
      · exact ⟨total, count, C, order, clock⟩
      · exact ⟨total, count, by rw [kin.una, kin.high]; exact C, by rw [kin.una, kin.high]; exact order, clock.1, runs⟩
  refine ⟨?_, records, others, ?_⟩
  · unfold fixedOf
    rw [kind, kind', flow']
    dsimp only
    rw [token.1, size.1, size.2]
  · obtain ⟨back', now⟩ := now
    unfold Counted at counted ⊢
    rw [kind] at counted
    rw [kind', flow']
    dsimp only at counted ⊢
    refine ⟨fun _ none' => ?_, fun t back1 some' => ?_⟩
    · cases same (now.symm.trans none')
    · have e := same (now.symm.trans some')
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨rfl, _⟩ := e
      obtain ⟨total, count, C, order, clock⟩ := counted.2 _ _ found
      refine ⟨total, by rw [size.1, size.2]; exact count, ⟨by rw [kin.high]; exact C.within, fun idle => ?_⟩,
        by rw [kin.una, kin.high]; exact order, by rw [token.2]; exact clock.1, runs⟩
      obtain ⟨total', count', all⟩ := done idle
      obtain rfl := same (count.symm.trans count')
      rw [kin.una]; exact all

end DispatchProof.HostArm
