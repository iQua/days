import Proof.Bisect
import Proof.Dispatch.PairKeeps
import Proof.Dispatch.PairQuiet

/-! # What a pacing tick keeps of a pair with selective retransmission

The pair counts packets in its own record, which is one entry of the host's table. A tick
sends one packet that is due again, or the next new one. It keeps the count of
acknowledged packets, and the table finds each flow as before. -/

namespace DispatchProof.PairTick

open Aeneas Aeneas.Std Result RustTime Sizes
open HostArm (Counted Idle Counts fixedOf recorded)

/-! ## The table of the records -/

section Table

variable {T : Type} {inst : scalar.OfFlow T} {f : T → event.FlowId}

private theorem lends {α : Type} {v : Slice α} {i : Usize} {a : α} (here : v.val[i.val]? = some a) :
    Slice.index_mut_usize v i = ok (a, Slice.set v i) := by
  unfold Slice.index_mut_usize Slice.index_usize
  rw [Slice.getElem?_Usize_eq, here]
  simp only [bind_tc_ok]

private theorem along {α β : Type} {m : Result α} {f g : α → Result β} (h : ∀ a, f a = g a) : (m >>= f) = (m >>= g) := by
  rw [funext h]

private theorem probe {α : Type} (pure : ∀ t, inst.flow t = ok (f t)) {items items' : Slice T}
    (same : items'.val.map f = items.val.map f) (i : Usize) (k : event.FlowId → Result α) :
    (Slice.index_usize items' i >>= fun t => inst.flow t >>= k) = (Slice.index_usize items i >>= fun t => inst.flow t >>= k) := by
  have at' := congrArg (·[i.val]?) same
  simp only [List.getElem?_map] at at'
  unfold Slice.index_usize
  cases one : items.val[i.val]? with
  | none =>
    rw [one] at at'
    cases two : items'.val[i.val]? with
    | none => rfl
    | some t' => rw [two] at at'; cases at'
  | some t =>
    rw [one] at at'
    cases two : items'.val[i.val]? with
    | none => rw [two] at at'; cases at'
    | some t' =>
      rw [two] at at'
      have eq : f t' = f t := Option.some.inj at'
      simp only [bind_tc_ok, pure, eq]

/-- **The search reads only the flows of the table.** -/
theorem searches (pure : ∀ t, inst.flow t = ok (f t)) {items items' : Slice T}
    (same : items'.val.map f = items.val.map f) (flow : event.FlowId) :
    scalar.flow_position inst items' flow = scalar.flow_position inst items flow := by
  have loop : ∀ (n : Nat) (low high : Usize), high.val - low.val ≤ n →
      scalar.flow_position_loop inst items' flow low high = scalar.flow_position_loop inst items flow low high := by
    intro n
    induction n with
    | zero =>
      intro low high small
      rw [scalar.flow_position_loop.eq_def, scalar.flow_position_loop.eq_def inst items]
      rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    | succ n more =>
      intro low high small
      rw [scalar.flow_position_loop.eq_def, scalar.flow_position_loop.eq_def inst items]
      split
      · rename_i less
        obtain ⟨_, _, middle, next, one, two, three, four, _, _, _⟩ := Protocols.midpoint (UScalar.lt_equiv .. |>.mp less)
        simp only [one, two, three, four, bind_ok]
        refine Eq.trans (along fun t => along fun fi => ?_) (probe pure same middle fun fi =>
          if fi < flow then scalar.flow_position_loop inst items flow next high
          else scalar.flow_position_loop inst items flow low middle)
        rw [more next high (by scalar_tac), more low middle (by scalar_tac)]
      · rfl
  have size : Slice.len items' = Slice.len items := by
    have := congrArg List.length same
    simp only [List.length_map] at this
    apply UScalar.eq_of_val_eq
    simpa using this
  unfold scalar.flow_position
  dsimp only
  rw [size, loop _ _ _ (Nat.le_refl _)]
  refine along fun p => ?_
  obtain ⟨flow1, low⟩ := p
  dsimp only [uncurry]
  split
  · exact probe pure same low fun fi => do
      let b ← event.FlowId.Insts.CoreCmpPartialEqFlowId.eq fi flow1
      if b then ok (some low) else ok none
  · rfl

/-- What the search finds has the flow. -/
theorem searched (pure : ∀ t, inst.flow t = ok (f t)) {items : Slice T} {flow : event.FlowId} {position : Usize}
    (run : scalar.flow_position inst items flow = ok (some position)) :
    ∃ t, items.val[position.val]? = some t ∧ f t = flow := by
  have loop : ∀ (n : Nat) (low high : Usize), high.val - low.val ≤ n →
      Holds (scalar.flow_position_loop inst items flow low high) (·.1 = flow) := by
    intro n
    induction n with
    | zero =>
      intro low high small
      rw [scalar.flow_position_loop.eq_def, ite_eq_right (by scalar_tac)]
      exact .pure rfl
    | succ n more =>
      intro low high small
      rw [scalar.flow_position_loop.eq_def]
      split
      · rename_i less
        obtain ⟨_, _, middle, next, one, two, three, four, _, _, _⟩ := Protocols.midpoint (UScalar.lt_equiv .. |>.mp less)
        simp only [one, two, three, four, bind_ok]
        refine .bind fun t _ => .bind fun fi _ => ?_
        split
        · exact more next high (by scalar_tac)
        · exact more low middle (by scalar_tac)
      · exact .pure rfl
  unfold scalar.flow_position at run
  obtain ⟨⟨flow1, low⟩, searched, run⟩ := Completion.bound run
  have own1 : flow1 = flow := loop _ _ _ (Nat.le_refl _) _ searched
  dsimp only [uncurry] at run
  rw [own1] at run
  split at run
  · obtain ⟨t, read, run⟩ := Completion.bound run
    obtain ⟨fi, own, run⟩ := Completion.bound run
    obtain ⟨b, equal, run⟩ := Completion.bound run
    split at run
    · rename_i yes
      cases Completion.same run
      rw [pure] at own
      cases Completion.same own
      refine ⟨t, ?_, ?_⟩
      · unfold Slice.index_usize at read
        rw [Slice.getElem?_Usize_eq] at read
        cases here : items.val[position.val]? with
        | none => rw [here] at read; simp at read
        | some t => rw [here] at read; cases Completion.same read; rfl
      · unfold event.FlowId.Insts.CoreCmpPartialEqFlowId.eq at equal
        cases Completion.same equal
        simpa using yes
    · cases Completion.same run
  · cases Completion.same run

end Table

private abbrev flows := roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow

/-- **The record `s'` in the place of `s`.** The table finds it for its flow, and finds
    for each other flow what it found before. -/
theorem relent {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {s s' : roce_selective.RoceSelectiveSenderState} {back}
    (run : scalar.selective.find_sender_mut sel flow = ok (some s, back)) (own : s'.flow = s.flow) :
    recorded (back (some s')) = recorded sel ∧
    (∃ back', scalar.selective.find_sender_mut (back (some s')) flow = ok (some s', back')) ∧
    ∀ f, f ≠ flow → ∀ o b, scalar.selective.find_sender_mut (back (some s')) f = ok (o, b) →
      ∃ b', scalar.selective.find_sender_mut sel f = ok (o, b') := by
  unfold scalar.selective.find_sender_mut at run
  cases sel with
  | none => cases Completion.same run
  | some state =>
  dsimp only at run
  obtain ⟨o, found, run⟩ := Completion.bound run
  cases o with
  | none => cases Completion.same run
  | some position =>
  obtain ⟨⟨s0, put⟩, lent, run⟩ := Completion.bound run
  cases Completion.same run
  have at' : state.senders.val[position.val]? = some s ∧ ∀ b, (put b).val = state.senders.val.set position.val b := by
    unfold Slice.index_mut_usize at lent
    obtain ⟨t, read, lent⟩ := Completion.bound lent
    cases Completion.same lent
    unfold Slice.index_usize at read
    rw [Slice.getElem?_Usize_eq] at read
    cases here : state.senders.val[position.val]? with
    | none => rw [here] at read; simp at read
    | some t => rw [here] at read; cases Completion.same read; exact ⟨rfl, fun b => Slice.set_val_eq ..⟩
  obtain ⟨here, put'⟩ := at'
  have same : (put s').val.map (·.flow) = state.senders.val.map (·.flow) := by
    rw [put']
    exact HostArm.set_view here _ own
  have find : ∀ f, scalar.flow_position flows (put s') f = scalar.flow_position flows state.senders f :=
    searches (f := (·.flow)) (fun _ => rfl) same
  dsimp only
  refine ⟨?_, ?_, fun f away o b look => ?_⟩
  · simp only [recorded, Option.map_some, same]
  · unfold scalar.selective.find_sender_mut
    dsimp only
    rw [find, found, bind_ok]
    dsimp only
    have now : (put s').val[position.val]? = some s' := by
      rw [put', List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]
    rw [lends now, bind_ok]
    exact ⟨_, rfl⟩
  · unfold scalar.selective.find_sender_mut at look ⊢
    dsimp only at look ⊢
    rw [find] at look
    obtain ⟨o1, found1, look⟩ := Completion.bound look
    rw [found1, bind_ok]
    cases o1 with
    | none => cases Completion.same look; exact ⟨_, rfl⟩
    | some q =>
      obtain ⟨t, at1, own1⟩ := searched (inst := flows) (f := (·.flow)) (fun _ => rfl) found1
      obtain ⟨t0, at0, own0⟩ := searched (inst := flows) (f := (·.flow)) (fun _ => rfl) found
      have apart : position.val ≠ q.val := fun eq => by
        rw [← eq, at0] at at1
        exact away (own1.symm.trans (congrArg (·.flow) (Option.some.inj at1).symm |>.trans own0))
      obtain ⟨⟨s1, put1⟩, lent1, look⟩ := Completion.bound look
      cases Completion.same look
      have old : (put s').val[q.val]? = some t := by rw [put', List.getElem?_set_ne apart, at1]
      rw [lends old] at lent1
      cases Completion.same lent1
      dsimp only
      rw [lends at1, bind_ok]
      exact ⟨_, rfl⟩

/-! ## One tick -/

/-- What a step leaves of the pair and of its record. -/
structure Counters (r r' : image.RoceGenerator) (s s' : roce_selective.RoceSelectiveSenderState) : Prop where
  mtu : r'.pacer.mtu_bytes = r.pacer.mtu_bytes
  total : r'.pacer.total_bytes = r.pacer.total_bytes
  token : r'.pacing_timer_payload = r.pacing_timer_payload
  flow : s'.flow = s.flow
  una : s'.una_ord = s.una_ord
  /-- One more packet was sent, and the flow has it. -/
  high : s'.high_ord = s.high_ord ∨ s'.high_ord.val = s.high_ord.val + 1 ∧
    ∃ n, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok n ∧ s.high_ord.val < n.val
  rto : r'.rto_ns = r.rto_ns
  exhausted : s'.exhausted = s.exhausted
  /-- A new packet starts the timer if none was in flight. Else the timer stays. -/
  timer : (s'.active_timer_generation = s.active_timer_generation ∧
      (s'.high_ord = s.high_ord ∨ s.una_ord.val < s.high_ord.val)) ∨
    s'.active_timer_generation.val ≠ 0 ∧ s'.high_ord.val = s.high_ord.val + 1

theorem Counters.same {r r1 r2 : image.RoceGenerator} {s s1 : roce_selective.RoceSelectiveSenderState}
    (c : Counters r r1 s s1) (mtu : r2.pacer.mtu_bytes = r1.pacer.mtu_bytes)
    (total : r2.pacer.total_bytes = r1.pacer.total_bytes)
    (token : r2.pacing_timer_payload = r1.pacing_timer_payload) (rto : r2.rto_ns = r1.rto_ns) : Counters r r2 s s1 :=
  ⟨mtu.trans c.mtu, total.trans c.total, token.trans c.token, c.flow, c.una, c.high, rto.trans c.rto, c.exhausted, c.timer⟩

theorem Counters.refl {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} : Counters r r s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl, rfl, rfl, .inl ⟨rfl, .inl rfl⟩⟩

/-- Without a packet that is due again, the next packet is the first new one. -/
theorem newest {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {ord : U64}
    (run : roce_selective.next_ordinal r s = ok (some ord)) (none' : ¬s.pending_repair_count > 0#u32) :
    ∃ n, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok n ∧ s.high_ord.val < n.val := by
  unfold roce_selective.next_ordinal at run
  split at run
  · cases Completion.same run
  · obtain ⟨b, _, run⟩ := Completion.bound run
    split at run
    · cases Completion.same run
    · try rw [ite_eq_right none'] at run
      obtain ⟨n, total, run⟩ := Completion.bound run
      split at run
      · rename_i less; exact ⟨n, total, UScalar.lt_equiv .. |>.mp less⟩
      · cases Completion.same run

/-- A new timer has a generation that is not 0. -/
private theorem generation {E : Type} {x v : U64} {o : Option U64} {e : E} {r : core.result.Result U64 E}
    (go : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) (some' : core.option.Option.ok_or o e = ok r)
    (more : lift (U64.checked_add x 1#u64) = ok o) : v.val ≠ 0 := by
  have := Sizes.plus ((Completion.same more).trans (Sizes.present go some'))
  have one : (1#u64 : U64).val = 1 := rfl
  omega

theorem selective_counts {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {next sourced count now : U64} {node : event.NodeId}
    {flow : event.FlowId} :
    Holds (scalar.selective.send g r s next sourced node count now flow) fun res =>
      ∀ v, res.1 = .Ok v → Counters r res.2.2.1 s res.2.2.2.1 ∧ res.2.1.kind = g.kind := by
  unfold scalar.selective.send
  unwind
  all_goals intro v eq
  all_goals first
    | (simp at eq; done)
    | exact ⟨Counters.refl.same rfl rfl rfl rfl, rfl⟩
    | exact ⟨⟨rfl, rfl, rfl, rfl, rfl, .inl rfl, rfl, rfl, .inl ⟨rfl, .inl rfl⟩⟩, rfl⟩
    | (have up := grows ‹s.high_ord + 1#u64 = ok _›
       have more := newest ‹roce_selective.next_ordinal _ _ = _› ‹¬s.pending_repair_count > 0#u32›
       first
         | exact ⟨⟨rfl, rfl, rfl, rfl, rfl, .inr ⟨up, more⟩, rfl, rfl, .inl ⟨rfl, .inr ‹s.una_ord < s.high_ord›⟩⟩, rfl⟩
         | (refine ⟨⟨rfl, rfl, rfl, rfl, rfl, .inr ⟨up, more⟩, rfl, rfl, .inr ⟨?_, up⟩⟩, rfl⟩
            dsimp only
            apply generation <;> with_reducible assumption))

/-- `settle` writes the status and the feedback only. The status is `Finished` exactly if
    all packets are acknowledged. -/
theorem selective_settles {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {status : image.GeneratorStatus} (parked : status ≠ .Finished) :
    Holds (scalar.selective.settle_selective_sender g r s status) fun g' => g'.kind = g.kind ∧
      ∃ n, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok n ∧ (Idle g' ↔ n.val ≤ s.una_ord.val) := by
  have ends : Holds (roce_selective.settled_selective_status r s status) fun now =>
      ∃ n, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok n ∧
        (now = .Finished ↔ n.val ≤ s.una_ord.val) := by
    unfold roce_selective.settled_selective_status roce_selective.is_complete
    intro now run
    obtain ⟨b, complete, run⟩ := Completion.bound run
    obtain ⟨n, total, complete⟩ := Completion.bound complete
    cases Completion.same complete
    refine ⟨n, total, ?_⟩
    split at run <;> rename_i all <;> simp only [decide_eq_true_eq, ge_iff_le, UScalar.le_equiv] at all
    · cases Completion.same run; simp [all]
    · refine ⟨fun is => ?_, fun is => absurd is all⟩
      split at run
      · have live : Holds (roce_selective.selective_armed_status r s) (· ≠ .Finished) := by
          unfold roce_selective.selective_armed_status
          unwind
          all_goals simp
        exact absurd is (live _ run)
      · split at run <;> cases Completion.same run
        · cases is
        · exact absurd is parked
  unfold scalar.selective.settle_selective_sender
  refine .bind fun now settled => .bind fun _ _ => .pure ⟨rfl, ends _ settled⟩

/-- **What a tick keeps of its pair and of its record.** -/
structure Repeats (g' : image.FlowGeneratorState) (r r' : image.RoceGenerator)
    (s s' : roce_selective.RoceSelectiveSenderState) : Prop where
  after : g'.kind = .Roce r'
  counters : Counters r r' s s'
  idle : ∃ n, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok n ∧ (Idle g' ↔ n.val ≤ s.una_ord.val)

theorem Repeats.of {g1 g' : image.FlowGeneratorState} {r r1 : image.RoceGenerator}
    {s s' : roce_selective.RoceSelectiveSenderState} (c : Counters r r1 s s')
    (settled : ∃ n, roce_selective.total_packets r1.pacer.mtu_bytes r1.pacer.total_bytes = ok n ∧
      (Idle g1 ↔ n.val ≤ s'.una_ord.val)) (status : g'.next_emission = g1.next_emission) (kind : g'.kind = .Roce r1) :
    Repeats g' r r1 s s' := by
  obtain ⟨n, total, idle⟩ := settled
  rw [c.mtu, c.total] at total
  rw [c.una] at idle
  exact ⟨kind, c, n, total, by unfold Idle at idle ⊢; rw [status]; exact idle⟩

/-- The next tick is set, or the pair waits. -/
private theorem waits {c : Prop} [Decidable c] {P : image.GeneratorStatus → Prop} {a b v : image.GeneratorStatus}
    (run : (if c then ok a else ok b) = ok v) (one : P a) (two : P b) : P v := by
  split at run <;> cases Completion.same run
  · exact one
  · exact two

theorem selective_keeps {T : Type} {cls : core.ops.function.FnOnce T Unit (core.result.Result U8 scalar.ExecutionError)}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {next sourced count stop : U64} {node : event.NodeId} {flow : event.FlowId} {parent : event.Event} {priority : T} :
    Holds (scalar.selective.pace cls g r s next sourced node count parent flow stop none priority) fun res =>
      ∀ step, res.1 = .Ok step → Repeats res.2.1 r res.2.2.1 s res.2.2.2.1 := by
  unfold scalar.selective.pace
  dsimp only
  unwind
  all_goals intro v eq
  all_goals first
    | (simp at eq; done)
    | (have settled := fun live => selective_settles live _ ‹scalar.selective.settle_selective_sender _ _ _ _ = _›
       refine .of (Counters.refl.same rfl rfl rfl rfl) (settled ?_).2 rfl rfl
       first
         | (simp; done)
         | (cases Completion.same ‹ok image.GeneratorStatus.Stopped = ok _›; simp)
         | (refine waits (P := (· ≠ .Finished)) ‹(if s.exhausted = true then ok _ else ok _) = ok _› ?_ ?_ <;> simp))
    | (have settled := fun live => selective_settles live _ ‹scalar.selective.settle_selective_sender _ _ _ _ = _›
       have sent := (selective_counts _ ‹scalar.selective.send _ _ _ _ _ _ _ _ _ = _› _ (went ‹_›)).1
       refine .of (sent.same rfl rfl rfl rfl) (settled ?_).2 rfl rfl
       first
         | (simp; done)
         | (rename_i run _ _
            refine (fun live => live _ run : Holds _ (fun res => res.2.2.2.2.1 ≠ .Finished) → _) ?_
            unwind <;> simp))

/-- A closed link commits the park. An open link leaves the pair. -/
theorem selective_parks {a : event.Event} {flow : event.FlowId} {position : Usize}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {link : Option image.HostPfcState} {net : image.SimulationImage} :
    Holds (scalar.selective.gate_tick a flow position g r s link net none) fun res =>
      ∀ step, res.1 = .Ok step → (step = none ∧ res.2.1 = g) ∨ (step ≠ none ∧ Repeats res.2.1 r r s s) := by
  unfold scalar.selective.gate_tick
  unwind
  all_goals intro step eq
  all_goals first
    | (simp at eq; done)
    | (cases eq; exact .inl ⟨rfl, rfl⟩)
    | (cases eq
       have settled := fun live => selective_settles live _ ‹scalar.selective.settle_selective_sender _ _ _ _ = _›
       rename_i run _ _ _ _ _ _ _ _ _
       have own : _ = r := (by
         unwind
         · rfl
         · rename_i pick
           exact (by unwind <;> rfl : Holds _ (fun res => res.1 = r)) _ pick : Holds _ (fun res => res.1 = r)) _ run
       rw [own] at settled
       refine .inr ⟨Option.some_ne_none _, .of .refl (settled ?_).2 rfl (congrArg _ own)⟩
       refine waits (P := (· ≠ .Finished)) ‹(if s.exhausted = true then ok _ else ok _) = ok _› ?_ ?_ <;> simp)

/-- **What a tick with selective repeat keeps.** The records of the host are as before,
    but for the one of this pair. -/
theorem selective_repeat_keeps {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState} {sel sel' : Option roce_selective.HostSelectiveRoceState}
    {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.selective_repeat c g next v link sel rows = ok (.Ok step, g', seq, sourced, pfc, sel', rows')) :
    ∃ r r' s s' back, g.kind = .Roce r ∧ scalar.selective.find_sender_mut sel c.flow = ok (some s, back) ∧
      sel' = back (some s') ∧ Repeats g' r r' s s' := by
  have run := (selective_repeat_quiet run).1
  unfold scalar.host.pair.selective_repeat at run
  dsimp only at run
  obtain ⟨o, _, run⟩ := Completion.bound run
  cases o with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases kind : g.kind <;> rw [kind] at run <;> dsimp only at run
  case Roce r =>
    obtain ⟨⟨o, back⟩, find, run⟩ := Completion.bound run
    dsimp only [uncurry] at run
    cases o with
    | none => obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
    | some s =>
      dsimp only at run
      rw [show scalar.selective.snapshot false g r s = ok none from rfl, bind_ok] at run
      obtain ⟨b, _, run⟩ := Completion.bound run
      obtain ⟨⟨s0, frozen⟩, pick, run⟩ := Completion.bound run
      have own : s0 = s := by split at pick <;> cases Completion.same pick <;> rfl
      dsimp only [uncurry] at run
      rw [own] at run
      obtain ⟨⟨o1, dc⟩, _, run⟩ := Completion.bound run
      dsimp only [uncurry] at run
      obtain ⟨⟨r1, g1, r', s', n1, v1, link1⟩, tick, run⟩ := Completion.bound run
      dsimp only [uncurry] at run
      cases r1 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok t =>
      simp only [bind_ok] at run
      obtain ⟨_, _, run⟩ := Completion.bound run
      obtain ⟨_, _, run⟩ := Completion.bound run
      obtain ⟨_, _, run⟩ := Completion.bound run
      cases Completion.same run
      refine ⟨r, r', s, s', back, rfl, find, rfl, ?_⟩
      unfold scalar.selective.tick at tick
      obtain ⟨⟨o2, g2, link2⟩, gate, tick⟩ := Completion.bound tick
      dsimp only [uncurry] at tick
      cases o2 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tick
      | Ok o3 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at tick
      have parked := selective_parks _ gate _ rfl
      have start : ∀ {r2 : image.RoceGenerator} {s2}, Repeats g' { r with controller := dc, pacer_armed := false } r2 s s2 →
          Repeats g' r r2 s s2 := fun k =>
        ⟨k.after, ⟨k.counters.mtu, k.counters.total, k.counters.token, k.counters.flow, k.counters.una, k.counters.high,
          k.counters.rto, k.counters.exhausted, k.counters.timer⟩, k.idle⟩
      cases o3 with
      | some t =>
        cases Completion.same tick
        rcases parked with ⟨off, _⟩ | ⟨_, kept⟩
        · cases off
        · exact start kept
      | none =>
        obtain ⟨⟨r3, g3, r4, s4, n4, v4⟩, pace, tick⟩ := Completion.bound tick
        cases Completion.same tick
        rcases parked with ⟨_, rfl⟩ | ⟨off, _⟩
        · exact start (selective_keeps _ pace _ rfl)
        · exact absurd rfl off
  all_goals (obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run)

/-- **The timer after the tick** runs while a packet is in flight. -/
theorem Counters.keeps_timer {r r' : image.RoceGenerator} {s s' : roce_selective.RoceSelectiveSenderState}
    (c : Counters r r' s s') (order : s.una_ord.val ≤ s.high_ord.val) (old : HostArm.Timed r s) : HostArm.Timed r' s' := by
  refine ⟨by rw [c.rto]; exact old.1, fun more => ?_⟩
  have was := old.2 (c.exhausted.symm.trans more)
  rw [c.una]
  rcases c.timer with ⟨same, high | flight⟩ | ⟨on, high⟩
  · rw [same, high]; exact was
  · rw [same]
    refine iff_of_true (was.mpr flight) ?_
    rcases c.high with high | ⟨high, _⟩
    · rw [high]; exact flight
    · omega
  · exact iff_of_true on (by omega)

/-- **The counters after the tick.** -/
theorem Repeats.renews {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {s s' : roce_selective.RoceSelectiveSenderState} {sel : Option roce_selective.HostSelectiveRoceState} {back}
    (K : Repeats g' r r' s s') (kind : g.kind = .Roce r) (flow : g'.flow = g.flow)
    (find : scalar.selective.find_sender_mut sel g.flow = ok (some s, back)) :
    fixedOf g' = fixedOf g ∧ recorded (back (some s')) = recorded sel ∧
      (Counted sel g → (Idle g → Idle g') ∧ Counted (back (some s')) g') ∧
      ∀ other, other.flow ≠ g.flow → Counted sel other → Counted (back (some s')) other := by
  have m := K.counters
  obtain ⟨table, ⟨_, mine⟩, others⟩ := relent find m.flow
  obtain ⟨n, total, idle⟩ := K.idle
  refine ⟨?_, table, fun counted => ?_, fun other away counted => ?_⟩
  · simp only [fixedOf, kind, K.after, flow, m.token, m.mtu, m.total]
  · unfold Counted at counted
    rw [kind] at counted
    obtain ⟨n', total', counts, order, clock⟩ := counted.2 s back find
    obtain rfl : n' = n := Completion.same (total'.symm.trans total)
    refine ⟨fun done => idle.mpr (counts.all done), ?_⟩
    unfold Counted
    rw [K.after]
    refine ⟨fun back' none' => ?_, fun s2 back' some' => ?_⟩
    · rw [flow, mine] at none'; cases Completion.same none'
    · rw [flow, mine] at some'
      cases Completion.same some'
      refine ⟨n', by rw [m.mtu, m.total]; exact total, ⟨?_, fun done => m.una ▸ idle.mp done⟩, ?_, m.keeps_timer order clock⟩
      · rcases m.high with same | ⟨value, n2, total2, less⟩
        · rw [same]; exact counts.within
        · obtain rfl : n2 = n' := Completion.same (total2.symm.trans total)
          omega
      · rw [m.una]
        rcases m.high with same | ⟨value, _⟩
        · rw [same]; exact order
        · omega
  · unfold Counted at counted ⊢
    cases k : other.kind <;> rw [k] at counted <;> try exact counted
    refine ⟨fun back' none' => ?_, fun s2 back' some' => ?_⟩
    · obtain ⟨b, old⟩ := others _ away _ _ none'; exact counted.1 b old
    · obtain ⟨b, old⟩ := others _ away _ _ some'; exact counted.2 _ b old

end DispatchProof.PairTick
