import Proof.Selective.Tick
import Proof.Credit.Units

/-! # The gate of the pacing tick, and the whole tick

Before a selective sender paces, the host tests its link: a pause of the data class, or a credit
balance below the cost of the next packet, stops the tick. `tick_refines` is the whole shipped
`scalar::selective::tick`: `onBlockedTick` when the gate stops it, `onTick` otherwise. -/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce RustTime.event
  RustTime.roce_selective RustTime.scalar RustTime.scalar.selective SelectiveSpec
open PfcControl.Grid (senderConfig status)
open RoceProof (emitted)

theorem units_ok {k : CreditEgressState} {b n : U64} (run : k.packet_units b = ok n) :
    n.val = CreditSpec.cost k.unit_bytes.val b.val := by
  by_cases z : 0 < k.unit_bytes.val
  · obtain ⟨m, run', value⟩ := CreditProof.egress_units k b z
    rw [run'] at run
    obtain rfl : m = n := by simpa using run
    exact value
  · unfold CreditEgressState.packet_units at run
    split at run
    · rename_i e
      subst e
      obtain rfl : 0#u64 = n := by simpa using run
      simp [CreditSpec.cost, DaysExecutor.ceilDiv]
    · simp [core.num.U64.div_ceil, UScalar.div_ceil, show k.unit_bytes.val = 0 by omega] at run

/-- The link of the host stops the next packet of this sender. -/
def Stops (c : Config) (s : SelectiveSenderState) (network : SimulationImage) (flow : FlowId) :
    Option HostPfcState → Prop
  | none => False
  | some link => ∃ paused parked credit back cls,
      HostPfcState.link_tick_parts_mut false link = ok (some (paused, parked, credit), back) ∧
      image_flow_priority network flow = ok (.Ok cls) ∧
      match credit with
      | some k => ∃ ord, nextOrdinal c s = some ord ∧
          k.available_credits.val <
            CreditSpec.cost k.unit_bytes.val (sizeOfOrd c.sender.mtuBytes c.sender.totalBytes ord)
      | none => ∃ holders n, Array.index_usize paused (core.convert.num.FromUsizeU8.from cls) = ok holders ∧
          alloc.collections.btree.set.BTreeSet.len alloc.alloc.Global.Insts.CoreAllocAllocatorClone holders =
            ok n ∧ n.val ≠ 0

/-- The next packet of a sender, as the shipped code finds it, has the size of the specification. -/
theorem next_sized {g r s} (ack : Nat) (h : SenderInv g r s) (cursor : CursorLeMin s) :
    ∃ o, next_ordinal r s = ok o ∧ o.map UScalar.val = nextOrdinal (selectiveConfig r s ack) (selectiveSenderState g r s) ∧
      ∀ ord, o = some ord → ∃ size, size_of_ord r.pacer.mtu_bytes r.pacer.total_bytes ord = ok size ∧
        size.val = sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val ord.val := by
  have f := h.facts
  obtain ⟨o, pick, view⟩ := next_ordinal_refines (ackSize := ack) h cursor
  obtain ⟨o', pick', what⟩ := next_ordinal_spec h
  obtain rfl : o = o' := by rw [pick] at pick'; simpa using pick'
  refine ⟨o, pick, view, fun ord is => ?_⟩
  subst is
  have below : ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    obtain ⟨_, _, what⟩ := what
    split at what
    · have m := what.1
      rw [mem_sliceSet _ _ _ _ f.repairRing.1] at m
      simp only [Bool.and_eq_true, decide_eq_true_eq] at m
      have := f.high; omega
    · rw [what.1]; exact what.2
  have start := packet_start f.mtu below
  exact size_of_ord_refines r.pacer.mtu_bytes r.pacer.total_bytes ord (by omega)

theorem gate_refines {g r s g'} {parent : Event} {flow : FlowId} {position : Usize}
    {link link' : Option HostPfcState} {network : SimulationImage}
    {before : Option RoceSelectiveSenderView} {o : Option SelectiveTick} (ack : Nat)
    (h : SenderInv g r s) (cursor : CursorLeMin s) (consumed : r.pacer_armed = false)
    (run : gate_tick parent flow position g r s link network before = ok (.Ok o, g', link')) :
    (o.isSome = true ↔ Stops (selectiveConfig r s ack) (selectiveSenderState g r s) network flow link) ∧
    match o with
    | none => g' = g
    | some step =>
      step.emission = none ∧ step.tick_ns = none ∧ step.timer_ns = none ∧
      (∃ e f, g' = {g with next_emission := {g.next_emission with status := e}, feedback := f, kind := .Roce r}) ∧
      selectiveSenderState g' r s =
        (onBlockedTick (selectiveConfig r s ack) (rate r) (selectiveSenderState g r s)).state := by
  have f := h.facts
  unfold gate_tick at run
  cases link with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨by simp [Stops], rfl⟩
  | some link =>
  simp only at run
  obtain ⟨⟨parts, back⟩, hparts, run⟩ := bind_eq_ok run
  cases parts with
  | none =>
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    refine ⟨⟨fun x => by simp at x, ?_⟩, rfl⟩
    rintro ⟨_, _, _, _, _, other, _⟩
    rw [hparts] at other
    simp at other
  | some parts =>
  obtain ⟨paused, parked, credit⟩ := parts
  simp only [uncurry_apply_pair] at run
  obtain ⟨a, hclass, run⟩ := bind_eq_ok run
  cases a with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok cls =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r₁, blocked⟩, test, run⟩ := bind_eq_ok run
  -- The test is the condition of `Stops`, and it returns the same sender.
  have tested : r₁ = r ∧ (blocked = true ↔
      Stops (selectiveConfig r s ack) (selectiveSenderState g r s) network flow (some link)) := by
    have same : ∀ {paused' parked' credit' back' cls'},
        HostPfcState.link_tick_parts_mut false link = ok (some (paused', parked', credit'), back') →
        image_flow_priority network flow = ok (.Ok cls') → paused' = paused ∧ credit' = credit ∧ cls' = cls := by
      intro _ _ _ _ _ a b
      rw [hparts] at a
      rw [hclass] at b
      simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq, core.result.Result.Ok.injEq] at a b
      exact ⟨a.1.1.symm, a.1.2.2.symm, b.symm⟩
    cases credit with
    | none =>
      simp only [lift, bind_ok] at test
      obtain ⟨holders, hh, test⟩ := bind_eq_ok test
      obtain ⟨n, hn, test⟩ := bind_eq_ok test
      simp only [ok.injEq, Prod.mk.injEq] at test
      obtain ⟨rfl, rfl⟩ := test
      refine ⟨rfl, fun on => ⟨paused, parked, none, back, cls, hparts, hclass, holders, n, hh, hn, ?_⟩, ?_⟩
      · intro z; simp [UScalar.eq_equiv, z] at on
      · rintro ⟨_, _, _, _, _, a, b, rest⟩
        obtain ⟨rfl, rfl, rfl⟩ := same a b
        obtain ⟨holders', n', hh', hn', nz⟩ := rest
        rw [hh] at hh'
        obtain rfl : holders = holders' := by simpa using hh'
        rw [hn] at hn'
        obtain rfl : n = n' := by simpa using hn'
        simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv]
        exact nz
    | some k =>
      obtain ⟨ord, pick, view, sized⟩ := next_sized ack h cursor
      simp only [pick, bind_ok] at test
      cases ord with
      | none =>
        simp only [bind_ok, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at test
        obtain ⟨rfl, rfl⟩ := test
        refine ⟨rfl, fun on => by simp [UScalar.lt_equiv] at on, ?_⟩
        rintro ⟨_, _, _, _, _, a, b, rest⟩
        obtain ⟨rfl, rfl, rfl⟩ := same a b
        obtain ⟨_, next, _⟩ := rest
        rw [← view] at next; cases next
      | some ord =>
        obtain ⟨size, hsize, vsize⟩ := sized ord rfl
        simp only [hsize, bind_ok] at test
        obtain ⟨⟨r₂, needed⟩, cost, test⟩ := bind_eq_ok test
        obtain ⟨units, hunits, cost⟩ := bind_eq_ok cost
        simp only [ok.injEq, Prod.mk.injEq] at cost
        obtain ⟨rfl, rfl⟩ := cost
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at test
        obtain ⟨rfl, rfl⟩ := test
        have value := units_ok hunits
        rw [vsize] at value
        refine ⟨rfl, fun on => ⟨paused, parked, some k, back, cls, hparts, hclass, ord.val, view.symm, ?_⟩, ?_⟩
        · rw [decide_eq_true_eq, UScalar.lt_equiv, value] at on
          exact on
        · rintro ⟨_, _, _, _, _, a, b, rest⟩
          obtain ⟨rfl, rfl, rfl⟩ := same a b
          obtain ⟨_, next, short⟩ := rest
          rw [← view] at next
          obtain rfl := Option.some.inj next
          rw [decide_eq_true_eq, UScalar.lt_equiv, value]
          exact short
  obtain ⟨rfl, tested⟩ := tested
  rw [← tested]
  cases blocked with
  | false =>
    simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false, ok.injEq, Prod.mk.injEq,
      core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨by simp, rfl⟩
  | true =>
    simp only [uncurry_apply_pair, ite_true] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨P, hP, run⟩ := bind_eq_ok run
    obtain ⟨G, settled, run⟩ := bind_eq_ok run
    have hP' : status P = if s.exhausted then .stopped else .blocked := by
      cases dead : s.exhausted <;> simp only [dead, Bool.false_eq_true, ite_true, ite_false, ok.injEq] at hP <;>
        subst hP <;> rfl
    obtain ⟨⟨_, _, rfl⟩, eq⟩ := settle_run h cursor P ack .parked none
      (selectiveSenderState g r₁ s).status (by simp [consumed]) (by
        rintro (on | ⟨live, on⟩)
        · rw [consumed] at on; cases on
        · rw [hP', live] at on; cases on) settled
    have state := eq (.Roce r₁)
    rw [hP'] at state
    cases before with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact ⟨by simp, rfl, rfl, rfl, ⟨_, _, rfl⟩, state⟩
    | some b =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact ⟨by simp, rfl, rfl, rfl, ⟨_, _, rfl⟩, state⟩

theorem tick_refines {g r s g' r' s'} {next sourced next' sourced' count : U64} {node : NodeId}
    {parent : Event} {flow : FlowId} {position : Usize} {link link' : Option HostPfcState}
    {network : SimulationImage} {before : Option RoceSelectiveSenderView} {step : SelectiveTick}
    (ack : Nat) (v : Valid g r s) (consumed : r.pacer_armed = false) (free : r.window_parked = false)
    (time : g.next_emission.departure_time_ns = parent.key.time_ns)
    (run : scalar.selective.tick g r s next sourced link network node count parent flow position before =
      ok (.Ok step, g', r', s', next', sourced', link')) :
    let c := selectiveConfig r s ack
    let state := selectiveSenderState g r s
    let out := onTick c (rate r) parent.key.time_ns.val (due r)
      (decide (parent.key.time_ns.val + r.pacer.pacing_interval_ns.val ≤ network.stop_time_ns.val)) state
    (Stops c state network flow link → Ticked g g' r r' s s' ack node count next sourced next' sourced' step
      (onBlockedTick c (rate r) state) none) ∧
    (¬Stops c state network flow link → Ticked g g' r r' s s' ack node count next sourced next' sourced' step
      out (tickFloor c (rate r) parent.key.time_ns.val out)) := by
  unfold scalar.selective.tick at run
  obtain ⟨⟨a, g₁, link₁⟩, gate, run⟩ := bind_eq_ok run
  cases a with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok o =>
  obtain ⟨iff, gated⟩ := gate_refines ack v.inv v.cursor consumed gate
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases o with
  | none =>
    have gated := gated.symm
    subst gated
    obtain ⟨⟨a, g₂, r₂, s₂, n₂, q₂⟩, paced, run⟩ := bind_eq_ok run
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    refine ⟨fun stop => ?_, fun _ => pace_refines ack v consumed time paced⟩
    exact absurd (iff.mpr stop) (by simp)
  | some step₁ =>
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    refine ⟨fun _ => ?_, fun no => absurd (iff.mp rfl) no⟩
    obtain ⟨he, ht, hw, ⟨_, _, rfl⟩, state⟩ := gated
    refine ⟨state, by rw [he]; rfl, by rw [hw]; rfl, ?_, by simp [floor, free],
      by rw [he]; exact ⟨rfl, rfl⟩, ⟨v.inv, v.cursor, v.parked⟩, ⟨⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩,
        ⟨_, _, _, _, _, _, _, rfl⟩⟩, rfl⟩
    rw [ht, ite_eq_right]
    · rfl
    · intro on
      have := (settle_armed _ _ _ _).mp on
      cases this

end SelectiveProof
