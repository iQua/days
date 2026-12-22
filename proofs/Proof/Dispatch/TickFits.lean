import Proof.Dispatch.PairTurn
import Proof.Dispatch.SourceTurn
import Proof.Selective.Ring

/-! # The packet of a pacing tick meets the size condition

`Edges.Fits` asks two things of a new data packet: its sender was not done when the run began, and the
packet has at least the least size of its flow. A tick makes a packet only if the sender has more to
send. The packet starts where the sender's counters say, so its size follows from `Counted`. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm PairTick Sizes
open SourceTick hiding Children Kept

/-! ## The choice of selective repeat -/

/-- **The search in the ring finds a place below its limit**, for any words. -/
theorem ring_below {words : Slice U64} {start limit : U64} : Holds (roce_selective.ring_find_first_set words start limit)
    fun o => ∀ ord, o = some ord → ord.val < limit.val := by
  have loop : ∀ count cur, Holds (roce_selective.ring_find_first_set_loop words limit count cur)
      fun o => ∀ ord, o = some ord → ord.val < limit.val := by
    intro count
    refine roce_selective.ring_find_first_set_loop.fixpoint_induct words limit count
      (fun loop => ∀ cur, Holds (loop cur) fun o => ∀ ord, o = some ord → ord.val < limit.val) ?_ ?_
    · apply Lean.Order.admissible_pi; intro; exact Holds.call _
    · intro loop ih cur
      dsimp only
      split
      swap
      · exact .pure nofun
      refine .bind fun i _ => .bind fun bit _ => .bind fun rem sub => .bind fun i1 _ => .bind fun word sub' =>
        .bind fun take pick => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun shifted _ =>
        .bind fun masked mask => ?_
      obtain ⟨_, rem⟩ := minus sub
      obtain ⟨_, word⟩ := minus sub'
      have pick := lesser rfl pick
      split
      swap
      · exact .bind fun cur1 _ => ih cur1
      rename_i some'
      refine .bind fun low count => .bind fun wide cast => .bind fun ord add => .pure fun _ eq => ?_
      cases eq
      obtain ⟨low', count', _, _, set', whole⟩ := SelectiveProof.ctz64_spec masked
      obtain rfl := same (count.symm.trans count')
      have some' : masked.val ≠ 0 := fun zero => by
        have : masked = 0#u64 := UScalar.eq_of_val_eq zero
        simp [this] at some'
      have inside : low.val < 64 := by
        have := mt whole.mp some'
        omega
      have set' := set' inside
      have below : low.val < take.val := by
        split at mask
        · rename_i all; rw [all]; exact inside
        · rename_i part
          have part : take.val ≠ 64 := fun is => part (UScalar.eq_of_val_eq is)
          have small : take.val < 64 := by have : (64#u64 : U64).val = 64 := rfl; omega
          obtain ⟨i5, narrow, rest⟩ := bound mask
          obtain ⟨i6, shift, rest'⟩ := bound rest
          obtain ⟨i7, less, last⟩ := bound rest'
          have narrow : i5.val = take.val := by
            rw [← same narrow, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨_, shift', value, _⟩ := SelectiveProof.bit_mask_spec i5 (by omega)
          have two : i6.val = 2 ^ i5.val := by rw [same (shift.symm.trans shift'), value]
          obtain ⟨_, less⟩ := minus less
          rw [← same last, SelectiveProof.bitAt_and _ _ _ inside, Bool.and_eq_true] at set'
          by_contra high
          have none' : i7.val < 2 ^ low.val := by
            have : (1#u64 : U64).val = 1 := rfl
            have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.not_lt.mp high)
            have := Nat.two_pow_pos take.val
            rw [less, two, narrow]; omega
          have := set'.2
          simp [SelectiveProof.bitAt, Nat.div_eq_of_lt none'] at this
      have wide' : wide.val = low.val := by
        rw [← same cast, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
      have := grows add
      omega
  unfold roce_selective.ring_find_first_set
  refine .bind fun _ _ => ?_
  split
  · exact .pure nofun
  · split
    · exact .pure nofun
    · exact .bind fun _ _ => loop _ _

/-- **The next packet of selective repeat is one of the flow**, and the flow has data that is not
    acknowledged. A packet that is due again was sent before. -/
theorem ordinal_inside {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {ord n : U64}
    (total : roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok n) (sent : s.high_ord.val ≤ n.val)
    (run : roce_selective.next_ordinal r s = ok (some ord)) : s.una_ord.val < n.val ∧ ord.val < n.val := by
  unfold roce_selective.next_ordinal at run
  split at run
  · cases same run
  obtain ⟨b, all, run⟩ := bound run
  unfold roce_selective.is_complete at all
  rw [total, bind_ok] at all
  split at run
  · cases same run
  rename_i more
  have more : s.una_ord.val < n.val := by
    rw [← same all] at more
    simpa using more
  refine ⟨more, ?_⟩
  split at run
  · obtain ⟨start, _, run⟩ := bound run
    obtain ⟨o, search, run⟩ := bound run
    cases o with
    | none => exact (ring_below _ run _ rfl).trans_le sent
    | some ord' => cases same run; exact (ring_below _ search _ rfl).trans_le sent
  · rw [total, bind_ok] at run
    split at run
    · rename_i below; cases same run; exact UScalar.lt_equiv .. |>.mp below
    · cases same run

/-- A packet of the flow starts before its end. -/
theorem ordinal_starts {mtu total n : U64} (run : roce_selective.total_packets mtu total = ok n) {ord : Nat}
    (inside : ord < n.val) : ord * mtu.val < total.val := by
  unfold roce_selective.total_packets core.num.U64.div_ceil UScalar.div_ceil at run
  split at run
  · simp at run
  · rename_i some'
    rw [← same run] at inside
    simp only [UScalar.ofNatCore_val_eq] at inside
    by_contra past
    refine absurd ((ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero some')).mpr ?_) (Nat.not_le.mpr inside)
    rw [Nat.mul_comm]; exact Nat.not_lt.mp past

/-! ## The tick of a queue pair -/

/-- The packet of a selective tick is the send step of the same pair, before it. -/
theorem selective_picked {T : Type} {cls : core.ops.function.FnOnce T Unit (core.result.Result U8 scalar.ExecutionError)}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {next sourced count stop : U64} {node : event.NodeId} {flow : event.FlowId} {parent : event.Event}
    {before : Option roce_selective.RoceSelectiveSenderView} {priority : T} :
    Holds (scalar.selective.pace cls g r s next sourced node count parent flow stop before priority) fun res =>
      ∀ tick e, res.1 = .Ok tick → tick.emission = some e → ∃ timer now out,
        scalar.selective.send g r s next sourced node count now flow = ok (.Ok (some e, timer), out) := by
  unfold scalar.selective.pace
  unwind
  all_goals intro tick e eq has
  all_goals first
    | (simp at eq; done)
    | (cases eq; simp at has; done)
    | (cases eq
       exact ⟨_, _, _, by
         rw [‹scalar.selective.send _ _ _ _ _ _ _ _ _ = ok _›]
         exact congrArg (fun x => ok (x, _)) (Sizes.carried ‹_› has)⟩)

/-- **The new packet of a queue pair's tick** is of a sender that is not done, and has the size of its place. -/
theorem pair_new {HPCC : Bool} {found : Option roce_selective.RoceSelectiveSenderState} {c : scalar.host.pair.Context}
    {g g' : image.FlowGeneratorState} {next seq v sourced : U64} {link pfc : Option image.HostPfcState}
    {sel sel' : Option roce_selective.HostSelectiveRoceState} {rows rows' : scalar.host.RoceRows}
    {step : scalar.host.pair.Tick} (full : c.full = false) (own : g.flow = c.flow)
    (look : scalar.selective.find_sender sel c.flow = ok found) (counted : Counted sel g)
    (run : scalar.host.pair.tick (transportOf g.kind found.isSome) HPCC c g next v link sel rows =
      ok (.Ok step, g', seq, sourced, pfc, sel', rows')) {d : image.PacketDescriptor} (data : step.data = some d) :
    ¬Idle g ∧ Edges.Made (fixedOf g).2 d := by
  by_cases hpcc : ∃ q, g.kind = .Hpcc q
  · obtain ⟨q, kind⟩ := hpcc
    rw [transport_hpcc kind, tick_hpcc] at run
    obtain ⟨⟨r, a, b, d', e⟩, one, run⟩ := bound run
    cases same run
    exact hpcc_tick_new counted one data
  by_cases swift : ∃ q, g.kind = .Swift q
  · obtain ⟨q, kind⟩ := swift
    rw [transport_swift kind, tick_swift] at run
    obtain ⟨⟨r, a, b, d', e, f⟩, one, run⟩ := bound run
    cases same run
    exact swift_tick_new counted one data
  rw [transport_other hpcc swift] at run
  obtain ⟨back, find⟩ := mut_found look
  unfold scalar.host.pair.tick at run
  cases found with
  | none =>
    rw [show protocolOf (none : Option roce_selective.RoceSelectiveSenderState).isSome = scalar.host.pair.GO_BACK_N from rfl, ite_eq_left rfl] at run
    obtain ⟨⟨r, a, b, d', e, f⟩, one, run⟩ := bound run
    cases same run
    obtain ⟨roce, controller, due, g1, kind, _, active, ⟨_, _, rfl, _⟩ | ⟨_, paced, roce', pace, _, _, sent⟩⟩ := go_back_n_ticked one
    · simp [scalar.host.pair.PARKED] at data
    have tally := Edges.roce_tally counted kind (own ▸ find)
    have marks : Edges.roce due = Edges.roce roce := by
      unfold scalar.pfc.host.activate at active
      obtain ⟨⟨o, dc⟩, _, active⟩ := bound active
      cases same active
      rfl
    have fixed : (fixedOf g).2 = (Edges.roce due).fixed := by rw [marks]; simp only [fixedOf, kind, Edges.roce]
    cases emission : paced.emission with
    | none => rw [emission] at sent; cases sent.symm.trans data
    | some e =>
      rw [emission] at sent
      obtain ⟨d1, built, is⟩ := sent
      cases is.symm.trans data
      obtain ⟨start, inside, _⟩ := roce_pace pace emission
      have more : (Edges.roce roce).next.val < (Edges.roce roce).total.val := by
        rw [← marks]
        change due.next_psn.val < due.pacer.total_bytes.val
        rw [← start]; exact inside
      exact ⟨tally.busy more, fixed ▸ Edges.roce_new pace emission built (marks ▸ tally.whole)⟩
  | some s =>
    have ne : scalar.host.pair.SELECTIVE ≠ scalar.host.pair.GO_BACK_N := fun eq => by
      have := congrArg UScalar.val eq; simp [scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N] at this
    rw [show protocolOf (some s).isSome = scalar.host.pair.SELECTIVE from rfl, ite_eq_right ne, ite_eq_left rfl] at run
    unfold scalar.host.pair.selective_repeat at run
    dsimp only at run
    obtain ⟨o, _, run⟩ := bound run
    cases o with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases kind : g.kind <;> rw [kind] at run <;> dsimp only at run
    case Roce r =>
      rw [find, bind_ok] at run
      dsimp only [uncurry] at run
      rw [full, show scalar.selective.snapshot false g r s = ok none from rfl, bind_ok] at run
      obtain ⟨b, _, run⟩ := bound run
      obtain ⟨⟨s0, frozen⟩, pick, run⟩ := bound run
      have own' : s0 = s := by split at pick <;> cases same pick <;> rfl
      dsimp only [uncurry] at run
      rw [own'] at run
      obtain ⟨⟨o1, dc⟩, _, run⟩ := bound run
      dsimp only [uncurry] at run
      obtain ⟨⟨r1, g1, r', s', n1, v1, link1⟩, tick, run⟩ := bound run
      dsimp only [uncurry] at run
      cases r1 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok t =>
      simp only [bind_ok] at run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨o3, map, run⟩ := bound run
      cases same run
      obtain rfl : o3 = some d := data
      cases emission : t.emission with
      | none => rw [emission] at map; cases same map
      | some e =>
      rw [emission] at map
      obtain ⟨d1, built, map⟩ := bound map
      cases same map
      unfold scalar.selective.tick at tick
      obtain ⟨⟨o2, g2, link2⟩, gate, tick⟩ := bound tick
      dsimp only [uncurry] at tick
      cases o2 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tick
      | Ok o3 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at tick
      cases o3 with
      | some t' =>
        cases same tick
        cases ((selective_gated _ gate _ rfl).2 _ rfl).symm.trans emission
      | none =>
        obtain ⟨⟨r3, g3, r4, s4, n4, v4⟩, pace, tick⟩ := bound tick
        cases same tick
        obtain ⟨timer, now, ⟨g5, r5, s5, n5, v5⟩, send⟩ := selective_picked _ pace _ _ rfl emission
        obtain ⟨credit, ord, choice, starts, _⟩ := selective_send send
        unfold Counted at counted
        rw [kind] at counted
        obtain ⟨n, total, counts, _⟩ := counted.2 s back (own ▸ find)
        obtain ⟨more, inside⟩ := ordinal_inside total counts.within choice
        have product := UScalar.mul_equiv ord r.pacer.mtu_bytes
        rw [show UScalar.mul ord r.pacer.mtu_bytes = ok e.psn from starts] at product
        simp only [Result.match.ok] at product
        refine ⟨fun done => absurd (counts.all done) (Nat.not_le.mpr more), ?_⟩
        have new := Edges.selective_new send (show scalar.qp.data c.flow c.parent.key.time_ns e = ok d from built)
          (product.2.1 ▸ ordinal_starts total inside)
        simpa only [fixedOf, kind, Edges.roce] using new
    all_goals (obtain ⟨_, _, run⟩ := bound run; cases same run)

/-- **The new packets of a pair's tick.** -/
theorem PairTicks.new {sentBits : SentBits} {HPCC : Bool} {x y : Rust} {slot : Nat} {h : image.HostState} {flow : event.FlowId} {free : Bool}
    {a : Raw} {b : Born} (does : PairTicks HPCC flow (rowOf sentBits x slot h).rest free a b)
    (finds : ∀ {i : stage_index.HostStageSlot} {position : Usize} {g}, (indices x.hosts)[slot]? = some i →
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) →
      h.generators.val[position.val]? = some g → g.flow = flow)
    (counted : ∀ g ∈ h.generators.val, Counted h.roce_selective g)
    (stored : ∀ d ∈ b.fresh, ∃ time resident, packets y d.id.val = some ⟨d, time, resident⟩) : New y h b := by
  obtain ⟨found, position, g, count, step, g', seq, sourced, pfc, sel, ⟨i, index, first⟩, at', look, _, run, rfl⟩ := does
  intro p inside e now
  obtain ⟨d, is, rfl⟩ : ∃ d, step.data = some d ∧ d.id.val = p := by simpa [Born.ids] using inside
  obtain ⟨_, _, here⟩ := stored d (by simp [is])
  obtain rfl := Option.some.inj (here.symm.trans now)
  have own := finds index first at'
  obtain ⟨busy, new⟩ := pair_new rfl own look (counted g (List.mem_of_getElem? at')) run is
  exact ⟨position.val, g, at', busy, ((ticked run).packet d is).1.trans own.symm, new⟩

end DispatchProof.HostArm
