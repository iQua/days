import Proof.Dcqcn.Advance
import Proof.Dcqcn.Defs

/-! An unreliable DCQCN flow's pacing tick (`scalar::dcqcn::tick`), first as the composition of
its parts: the controller advance at `now + 1`, the rate source's credit decision, counters and
next tick (`source::{spend,count,successor}`, proved in the Source group) at the controller's
rate, and the freeze. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Dcqcn

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or lift

/-- A tick's generator: a DCQCN sender due at this event's time and payload. -/
def TickDue (g : FlowGeneratorState) (d : DcqcnGenerator) (parent : Event) : Prop :=
  g.kind = .Dcqcn d ∧ (g.next_emission.status = .Scheduled ∨ g.next_emission.status = .Blocked) ∧
    g.next_emission.payload = parent.payload ∧ g.next_emission.departure_time_ns = parent.key.time_ns

/-- The shipped tick, step by step: the advanced controller `c1`, the credit decision at its
rate, the counters, the next tick, and the final controller `cF` with counts `aF`: the freeze from
the controller before when no tick follows, the advance otherwise. -/
def Ticked (node : NodeId) (nc stop : U64) (full : Bool) (parent : Event)
    (packet : PacketDescriptor) (g : FlowGeneratorState) (d : DcqcnGenerator) (seq sourced : U64)
    (rec : Option dcqcn.DcqcnTransitionRecord) (t : scalar.dcqcn.Tick) (g' : FlowGeneratorState)
    (seq' sourced' : U64) (rec' : Option dcqcn.DcqcnTransitionRecord) : Prop :=
  let b := later parent.key.time_ns.val 1
  ∃ c1 : dcqcn.DcqcnController, ∃ a1 : dcqcn.DcqcnAdvance,
    (state c1, counts a1) = materialize (cfg d.controller.config) (state d.controller) b ∧
    c1.config = d.controller.config ∧
  ∃ scale tick : U128, scale.val = d.rate.rate_denominator.val * 1000000000 ∧
    tick.val = c1.current_rate_bps.val * d.rate.pacing_interval_ns.val ∧
  ∃ c' : U128,
    d.rate.credit_quanta.val + tick.val ≤ U128.max ∧
    t.emitted = decide (packet.size_bytes.val * 8 * scale.val ≤ d.rate.credit_quanta.val + tick.val) ∧
    c'.val = (if t.emitted then d.rate.credit_quanta.val + tick.val - packet.size_bytes.val * 8 * scale.val
      else d.rate.credit_quanta.val + tick.val) ∧
  ∃ g1 : FlowGeneratorState, ∃ g2 : FlowGeneratorState,
    (if t.emitted then
      g1.flow = g.flow ∧ g1.next_emission = g.next_emission ∧ g1.rng_state = g.rng_state ∧
        g1.feedback = g.feedback ∧ g1.kind = g.kind ∧
        g1.packets_emitted.val = g.packets_emitted.val + 1 ∧
        g1.bytes_emitted.val = g.bytes_emitted.val + packet.size_bytes.val ∧
        sourced'.val = sourced.val + 1
    else g1 = g ∧ sourced' = sourced) ∧
    SourceProof.Succeeds node nc stop parent packet g1 { d.rate with credit_quanta := c' } scale tick
      t.emitted seq ⟨t.next, t.fresh, t.terminal⟩ g2 seq' ∧
  ∃ cF : dcqcn.DcqcnController, ∃ aF : dcqcn.DcqcnAdvance,
    (state cF, counts aF) = (if t.next.isNone then settle (cfg d.controller.config) (state d.controller) b
      else materialize (cfg d.controller.config) (state d.controller) b) ∧
    cF.config = d.controller.config ∧ cF.alpha_q63.val ≤ alphaOne ∧
    g' = { g2 with kind := .Dcqcn { d with
      rate := { d.rate with rate_numerator_bits_per_second := cF.current_rate_bps, credit_quanta := c' },
      controller := cF } } ∧
    rec' = (if full then some ⟨parent.key, node, packet.flow, .Tick,
      core.num.U64.saturating_add parent.key.time_ns 1#u64, aF, t.next.isNone, d.controller, cF⟩
      else rec)

/-- The controller is copied only for a full trace. -/
private theorem pick {T : Type} (full : Bool) (x : T) :
    (if full then ok (some x) else ok none : Result (Option T)) =
      ok (if full then some x else none) := by cases full <;> rfl

/-- The next tick neither reads nor writes the generator's kind. -/
private theorem rekind {node : NodeId} {nc stop : U64} {parent : Event} {packet : PacketDescriptor}
    {g g' : FlowGeneratorState} {r : RateGenerator} {scale tick : U128} {emitted : Bool}
    {seq seq' : U64} {s : scalar.source.Successor} (k : FlowGeneratorKind)
    (h : SourceProof.Succeeds node nc stop parent packet g r scale tick emitted seq s g' seq') :
    SourceProof.Succeeds node nc stop parent packet { g with kind := k } r scale tick emitted seq s
      { g' with kind := k } seq' := by
  unfold SourceProof.Succeeds at h ⊢
  obtain ⟨a, b, c, d, e, -, rest⟩ := h
  exact ⟨a, b, c, d, e, rfl, rest⟩

theorem tick_composes (node : NodeId) (nc stop : U64) (full : Bool) (parent : Event)
    (packet : PacketDescriptor) (g : FlowGeneratorState) (d : DcqcnGenerator) (seq sourced : U64)
    (rec : Option dcqcn.DcqcnTransitionRecord) (due : TickDue g d parent)
    (hv : validConfig (cfg d.controller.config) = true)
    (hs : validState (cfg d.controller.config) (state d.controller) = true) :
    ∃ res g' seq' sourced' rec',
      scalar.dcqcn.tick node nc stop full parent packet g seq sourced rec =
        ok (res, g', seq', sourced', rec') ∧
      match res with
      | .Ok (some t) => SourceProof.Next packet d.rate g ∧
          Ticked node nc stop full parent packet g d seq sourced rec t g' seq' sourced' rec'
      | .Ok none => False
      | .Err e => e = .GeneratorTimeOverflow packet.flow ∨ e = .PayloadSequenceOverflow node ∨
          e = .CounterOverflow node ∨
          ¬ SourceProof.Next packet d.rate g ∧ e = .InconsistentSourcePacket packet.flow packet.id := by
  obtain ⟨kind, hst, hp, ht⟩ := due
  have ha := valid_alpha hs
  have hbv := sat_val parent.key.time_ns 1#u64
  rw [show (1#u64).val = 1 from rfl] at hbv
  obtain ⟨o, c1, a1, hmat, hoa, hc1, he1, hα1, hcnt1, hstop1⟩ :=
    advance_spec d.controller (core.num.U64.saturating_add parent.key.time_ns 1#u64) hv ha

  have hstop1' := hstop1
  rw [hbv] at he1 hstop1'
  have hv1 : validConfig (cfg c1.config) = true := hc1 ▸ hv
  obtain ⟨scale, hscale, hsv⟩ := SourceProof.scale_spec d.rate.rate_denominator
  obtain ⟨tick, htick, htv⟩ := SourceProof.tick_spec c1.current_rate_bps d.rate.pacing_interval_ns
  have hpend : ∀ t, core.cmp.PartialEq.ne.trait_default
      GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus g.next_emission.status t =
        ok (decide (SourceProof.status g.next_emission.status ≠ SourceProof.status t)) :=
    fun t => SourceProof.ne_status _ t
  have hdflt : o = none → dcqcn.DcqcnAdvance.Insts.CoreDefaultDefault.default = ok a1 := by
    rintro rfl
    rcases hoa with ⟨-, rfl⟩ | h
    · exact default_eq
    · cases h
  obtain ⟨passes, refuses⟩ := SourceProof.next_packet_spec packet d.rate g
  by_cases token : SourceProof.Next packet d.rate g
  case neg =>
    unfold scalar.dcqcn.tick
    simp only [bind_ok, hpend]
    rcases hst with hs' | hs' <;>
    simp [kind, hs', SourceProof.status, SourceProof.ne_payload, hp, ht, refuses token, token,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
  have going : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := ExecutionError) ()) =
      ok (.Continue ()) := rfl
  unfold scalar.dcqcn.tick
  simp only [bind_ok, hpend]
  rcases hoa with ⟨rfl, -⟩ | rfl <;>
  rcases hst with hs' | hs' <;>
  simp only [kind, pick, hs', SourceProof.status, uncurry, ne_eq, not_true_eq_false, decide_false, decide_true,
    reduceCtorEq, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, SourceProof.ne_payload, hp, ht,
    bne_self_eq_false, bind_ok, passes token, going, lift, hmat, hdflt, hscale, htick, Bool.and_false, Bool.false_and,
    Bool.or_false, Bool.false_or]
  all_goals
    obtain ⟨rs, c', hspend, hsv'⟩ := SourceProof.spend_spec node d.rate.credit_quanta tick scale
      packet.size_bytes
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      hscale, htick, hspend, uncurry]
    -- The sender after its controller advance and credit decision, in place.
    let sent : DcqcnGenerator :=
      { d with rate := { d.rate with credit_quanta := c' }, controller := c1 }
    let g0 : FlowGeneratorState := { g with kind := .Dcqcn sent }
    cases rs with
    | Err e => simp at hsv' ⊢; simp [hsv']
    | Ok em =>
      obtain ⟨hroom, hcost, hem, hc'⟩ := hsv'
      cases em with
      | true =>
        obtain ⟨rc, g1, s1, hcount, hcv⟩ := SourceProof.count_spec node g0 packet.size_bytes sourced
        simp only [g0, sent] at hcount
        simp only [↓reduceIte, hcount, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry]
        cases rc with
        | Err e => simp at hcv ⊢; simp [hcv]
        | Ok u =>
          obtain ⟨hf, hn, hr, hfb, hk, hpk, hby, hso⟩ := hcv
          have htok : true = false → packet.size_bytes.val =
              min d.rate.packet_size_bytes.val (d.rate.total_bytes.val - g1.bytes_emitted.val) := by
            simp
          obtain ⟨rq, g2, seq', hsucc, hsv2⟩ := SourceProof.successor_spec node nc stop parent packet g1
            { d.rate with credit_quanta := c' } scale tick true seq htok
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hsucc, uncurry]
          cases rq with
          | Err e => simp at hsv2 ⊢; rcases hsv2 with h | h | h <;> simp [h]
          | Ok sc =>
            have kind2 : g2.kind = .Dcqcn sent := by
              have same : g2.kind = g1.kind := hsv2.2.2.2.2.2.1
              exact same.trans hk
            simp only [bind_ok, kind2, sent]
            by_cases hfz : sc.next = none
            · obtain ⟨a2, c2, hset, hc2, he2, hα2, hsum, hinc, hdec⟩ := freeze_spec c1 a1
                (core.num.U64.saturating_add parent.key.time_ns 1#u64) hv1 hα1 hcnt1 hstop1
              obtain ⟨i1, h1, h1v⟩ := add64 (x := a1.alpha_ticks) (y := a2.alpha_ticks)
                (by have h := hsum; rw [U64.max_eq] at h; simp only [maxU64]; omega)
              obtain ⟨i2, h2, h2v⟩ := add64 (x := a1.increase_fires) (y := a2.increase_fires)
                (by rw [hinc, Nat.add_zero]; exact u64_le _)
              obtain ⟨i3, h3, h3v⟩ := add64 (x := a1.decrease_cuts) (y := a2.decrease_cuts)
                (by rw [hdec, Nat.add_zero]; exact u64_le _)
              have hcF : (state c2, counts ⟨i1, i2, i3⟩) =
                  settle (cfg d.controller.config) (state d.controller) (later parent.key.time_ns.val 1) := by
                rw [settle_split _ _ _ hv hs (by simp [later]), ← he1]
                simp only
                rw [hbv, hc1] at he2
                rw [← he2]
                simp [counts, Counts.add, h1v, h2v, h3v]
              have hnone : core.option.Option.is_none sc.next = true := by simp [hfz, core.option.Option.is_none]
              simp only [hnone, ite_true, hset, bind_ok, h1, h2, h3, uncurry]
              cases full
              · simp only [Bool.false_eq_true, ite_false]
                refine ⟨_, _, _, _, _, rfl, ?_⟩
                refine ⟨token, c1, a1, he1, hc1, scale, tick, hsv, htv, c', hroom, hem, hc', { g1 with kind := g.kind },
                  { g2 with kind := g.kind }, (by simp only [↓reduceIte]; exact ⟨hf, hn, hr, hfb, trivial, hpk, hby, hso⟩), ?_,
                  c2, ⟨i1, i2, i3⟩, ?_, hc2.trans hc1, hα2, rfl, ?_⟩
                · exact rekind g.kind hsv2
                · simp [hfz, hcF]
                · simp
              · simp only [ite_true, scalar.dcqcn_record, bind_ok]
                refine ⟨_, _, _, _, _, rfl, ?_⟩
                refine ⟨token, c1, a1, he1, hc1, scale, tick, hsv, htv, c', hroom, hem, hc', { g1 with kind := g.kind },
                  { g2 with kind := g.kind }, (by simp only [↓reduceIte]; exact ⟨hf, hn, hr, hfb, trivial, hpk, hby, hso⟩), ?_,
                  c2, ⟨i1, i2, i3⟩, ?_, hc2.trans hc1, hα2, rfl, ?_⟩
                · exact rekind g.kind hsv2
                · simp [hfz, hcF]
                · simp [hfz]
            · have hsome : core.option.Option.is_none sc.next = false := by
                cases h : sc.next <;> simp_all [core.option.Option.is_none]
              simp only [hsome, Bool.false_eq_true, ite_false, bind_ok, uncurry]
              cases full
              · simp only [Bool.false_eq_true, ite_false]
                refine ⟨_, _, _, _, _, rfl, ?_⟩
                refine ⟨token, c1, a1, he1, hc1, scale, tick, hsv, htv, c', hroom, hem, hc', { g1 with kind := g.kind },
                  { g2 with kind := g.kind }, (by simp only [↓reduceIte]; exact ⟨hf, hn, hr, hfb, trivial, hpk, hby, hso⟩), ?_,
                  c1, a1, ?_, hc1, hα1, rfl, ?_⟩
                · exact rekind g.kind hsv2
                · simp [hfz, he1]
                · simp
              · simp only [ite_true, scalar.dcqcn_record, bind_ok]
                refine ⟨_, _, _, _, _, rfl, ?_⟩
                refine ⟨token, c1, a1, he1, hc1, scale, tick, hsv, htv, c', hroom, hem, hc', { g1 with kind := g.kind },
                  { g2 with kind := g.kind }, (by simp only [↓reduceIte]; exact ⟨hf, hn, hr, hfb, trivial, hpk, hby, hso⟩), ?_,
                  c1, a1, ?_, hc1, hα1, rfl, ?_⟩
                · exact rekind g.kind hsv2
                · simp [hfz, he1]
                · simp [hfz, Option.isSome_iff_ne_none]

      | false =>
        have htok : false = false → packet.size_bytes.val =
            min d.rate.packet_size_bytes.val (d.rate.total_bytes.val - g.bytes_emitted.val) :=
          fun _ => token
        simp only [Bool.false_eq_true, ↓reduceIte, uncurry]
        obtain ⟨rq, g2, seq', hsucc, hsv2⟩ := SourceProof.successor_spec node nc stop parent packet g0
          { d.rate with credit_quanta := c' } scale tick false seq htok
        simp only [g0, sent] at hsucc
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hsucc, uncurry]
        cases rq with
        | Err e => simp at hsv2 ⊢; rcases hsv2 with h | h | h <;> simp [h]
        | Ok sc =>
          have kind2 : g2.kind = .Dcqcn sent := hsv2.2.2.2.2.2.1
          simp only [bind_ok, kind2, sent]
          by_cases hfz : sc.next = none
          · obtain ⟨a2, c2, hset, hc2, he2, hα2, hsum, hinc, hdec⟩ := freeze_spec c1 a1
              (core.num.U64.saturating_add parent.key.time_ns 1#u64) hv1 hα1 hcnt1 hstop1
            obtain ⟨i1, h1, h1v⟩ := add64 (x := a1.alpha_ticks) (y := a2.alpha_ticks)
              (by have h := hsum; rw [U64.max_eq] at h; simp only [maxU64]; omega)
            obtain ⟨i2, h2, h2v⟩ := add64 (x := a1.increase_fires) (y := a2.increase_fires)
              (by rw [hinc, Nat.add_zero]; exact u64_le _)
            obtain ⟨i3, h3, h3v⟩ := add64 (x := a1.decrease_cuts) (y := a2.decrease_cuts)
              (by rw [hdec, Nat.add_zero]; exact u64_le _)
            have hcF : (state c2, counts ⟨i1, i2, i3⟩) =
                settle (cfg d.controller.config) (state d.controller) (later parent.key.time_ns.val 1) := by
              rw [settle_split _ _ _ hv hs (by simp [later]), ← he1]
              simp only
              rw [hbv, hc1] at he2
              rw [← he2]
              simp [counts, Counts.add, h1v, h2v, h3v]
            have hnone : core.option.Option.is_none sc.next = true := by simp [hfz, core.option.Option.is_none]
            simp only [hnone, ite_true, hset, bind_ok, h1, h2, h3, uncurry]
            cases full
            · simp only [Bool.false_eq_true, ite_false]
              refine ⟨_, _, _, _, _, rfl, ?_⟩
              refine ⟨token, c1, a1, he1, hc1, scale, tick, hsv, htv, c', hroom, hem, hc', g, { g2 with kind := g.kind }, (by simp), ?_,
                c2, ⟨i1, i2, i3⟩, ?_, hc2.trans hc1, hα2, rfl, ?_⟩
              · exact rekind (g := g0) g.kind hsv2
              · simp [hfz, hcF]
              · simp
            · simp only [ite_true, scalar.dcqcn_record, bind_ok]
              refine ⟨_, _, _, _, _, rfl, ?_⟩
              refine ⟨token, c1, a1, he1, hc1, scale, tick, hsv, htv, c', hroom, hem, hc', g, { g2 with kind := g.kind }, (by simp), ?_,
                c2, ⟨i1, i2, i3⟩, ?_, hc2.trans hc1, hα2, rfl, ?_⟩
              · exact rekind (g := g0) g.kind hsv2
              · simp [hfz, hcF]
              · simp [hfz]
          · have hsome : core.option.Option.is_none sc.next = false := by
              cases h : sc.next <;> simp_all [core.option.Option.is_none]
            simp only [hsome, Bool.false_eq_true, ite_false, bind_ok, uncurry]
            cases full
            · simp only [Bool.false_eq_true, ite_false]
              refine ⟨_, _, _, _, _, rfl, ?_⟩
              refine ⟨token, c1, a1, he1, hc1, scale, tick, hsv, htv, c', hroom, hem, hc', g, { g2 with kind := g.kind }, (by simp), ?_,
                c1, a1, ?_, hc1, hα1, rfl, ?_⟩
              · exact rekind (g := g0) g.kind hsv2
              · simp [hfz, he1]
              · simp
            · simp only [ite_true, scalar.dcqcn_record, bind_ok]
              refine ⟨_, _, _, _, _, rfl, ?_⟩
              refine ⟨token, c1, a1, he1, hc1, scale, tick, hsv, htv, c', hroom, hem, hc', g, { g2 with kind := g.kind }, (by simp), ?_,
                c1, a1, ?_, hc1, hα1, rfl, ?_⟩
              · exact rekind (g := g0) g.kind hsv2
              · simp [hfz, he1]
              · simp [hfz, Option.isSome_iff_ne_none]


end DcqcnProof
