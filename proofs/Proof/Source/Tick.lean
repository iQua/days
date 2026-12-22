import Proof.Source.Rate

/-! The rate source's whole tick (`scalar::source::rate`) composes the
credit decision, the counters and the next tick, and records the
transition. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or lift

/-- The generator a pending tick may run on: a rate source due at this
event's time and payload. -/
def Due (g : FlowGeneratorState) (r : RateGenerator) (parent : Event) : Prop :=
  g.kind = .Rate r ∧ (g.next_emission.status = .Scheduled ∨ g.next_emission.status = .Blocked) ∧
    g.next_emission.payload = parent.payload ∧ g.next_emission.departure_time_ns = parent.key.time_ns

/-- The packet of a pending tick is its flow's next packet: the packet size, or what is left. -/
def Next (packet : PacketDescriptor) (r : RateGenerator) (g : FlowGeneratorState) : Prop :=
  packet.size_bytes.val = min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val)

/-- **The step checks that packet itself.** So a tick that ends has the next packet. -/
theorem next_packet_spec (packet : PacketDescriptor) (r : RateGenerator) (g : FlowGeneratorState) :
    (Next packet r g → source.next_packet packet r g.bytes_emitted = ok (.Ok ())) ∧
      (¬ Next packet r g → source.next_packet packet r g.bytes_emitted =
        ok (.Err (.InconsistentSourcePacket packet.flow packet.id))) := by
  have left := saturating r.total_bytes g.bytes_emitted
  have least := core.cmp.impls.OrdU64.min_val r.packet_size_bytes (core.num.U64.saturating_sub r.total_bytes g.bytes_emitted)
  rw [left] at least
  unfold source.next_packet
  constructor <;> intro next <;>
    simp_all [Next, lift, UScalar.eq_equiv]

/-- The typed observation of a tick. -/
def record (node : NodeId) (stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g g' : FlowGeneratorState) (r : RateGenerator) (credit : U128) :
    mechanism_trace.RateTransitionRecord :=
  ⟨parent.key, node, packet.flow, packet.id, stop, packet.size_bytes,
    ⟨r.pacing_interval_ns, r.packet_size_bytes, r.total_bytes, r.rate_numerator_bits_per_second,
      r.rate_denominator⟩,
    ⟨g.packets_emitted, g.bytes_emitted, r.credit_quanta, g.next_emission.status,
      g.next_emission.departure_time_ns⟩,
    ⟨g'.packets_emitted, g'.bytes_emitted, credit, g'.next_emission.status,
      g'.next_emission.departure_time_ns⟩⟩

/-- The tick as the composition of its three parts. -/
def Composed (node : NodeId) (nc stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g : FlowGeneratorState) (r : RateGenerator) (seq sourced : U64) (t : source.Tick)
    (g' : FlowGeneratorState) (seq' sourced' : U64) : Prop :=
  ∃ scale tick : U128, scale.val = r.rate_denominator.val * 1000000000 ∧
    tick.val = r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ∧
  ∃ c' : U128,
    r.credit_quanta.val + tick.val ≤ U128.max ∧
    t.emitted = decide (packet.size_bytes.val * 8 * scale.val ≤ r.credit_quanta.val + tick.val) ∧
    c'.val = (if t.emitted then r.credit_quanta.val + tick.val - packet.size_bytes.val * 8 * scale.val
      else r.credit_quanta.val + tick.val) ∧
  ∃ g1 : FlowGeneratorState, ∃ g2 : FlowGeneratorState,
    (if t.emitted then
      g1.flow = g.flow ∧ g1.next_emission = g.next_emission ∧ g1.rng_state = g.rng_state ∧
        g1.feedback = g.feedback ∧ g1.kind = g.kind ∧
        g1.packets_emitted.val = g.packets_emitted.val + 1 ∧
        g1.bytes_emitted.val = g.bytes_emitted.val + packet.size_bytes.val ∧
        sourced'.val = sourced.val + 1
    else g1 = g ∧ sourced' = sourced) ∧
    Succeeds node nc stop parent packet g1 {r with credit_quanta := c'} scale tick t.emitted seq
      ⟨t.next, t.fresh, t.terminal⟩ g2 seq' ∧
    g' = {g2 with kind := .Rate {r with credit_quanta := c'}} ∧
    t.record = record node stop parent packet g g2 r c'

theorem rate_composes (node : NodeId) (nc stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g : FlowGeneratorState) (r : RateGenerator) (seq sourced : U64) (due : Due g r parent) :
    ∃ res g' seq' sourced',
      source.rate node nc stop parent packet g seq sourced = ok (res, g', seq', sourced') ∧
      match res with
      | .Ok (some t) => Next packet r g ∧
          Composed node nc stop parent packet g r seq sourced t g' seq' sourced'
      | .Ok none => False
      | .Err e => e = .GeneratorTimeOverflow packet.flow ∨ e = .PayloadSequenceOverflow node ∨
          e = .CounterOverflow node ∨
          ¬ Next packet r g ∧ e = .InconsistentSourcePacket packet.flow packet.id := by
  obtain ⟨kind, hst, hp, ht⟩ := due
  obtain ⟨scale, hscale, hsv⟩ := scale_spec r.rate_denominator
  obtain ⟨tick, htick, htv⟩ := tick_spec r.rate_numerator_bits_per_second r.pacing_interval_ns
  have hpend : ∀ t, core.cmp.PartialEq.ne.trait_default
      GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus g.next_emission.status t =
        ok (decide (status g.next_emission.status ≠ status t)) := fun t => ne_status _ t
  obtain ⟨passes, refuses⟩ := next_packet_spec packet r g
  by_cases token : Next packet r g
  case neg =>
    refine ⟨.Err (.InconsistentSourcePacket packet.flow packet.id), g, seq, sourced, ?_, by simp [token]⟩
    unfold source.rate
    simp only [kind, bind_ok, hpend]
    rcases hst with hs | hs <;>
    simp [hs, status, ne_payload, hp, ht, refuses token]
  unfold source.rate
  simp only [kind, bind_ok, hpend]
  rcases hst with hs | hs <;>
  simp only [hs, status, ne_eq, not_true_eq_false, decide_false, decide_true, reduceCtorEq,
    not_false_eq_true, Bool.false_eq_true, ↓reduceIte, ne_payload, hp, ht, bne_self_eq_false,
    bind_ok, passes token, core.result.Result.Insts.CoreOpsTry.branch, hscale, htick, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]
  all_goals
    obtain ⟨rs, c', hspend, hsv'⟩ := spend_spec node r.credit_quanta tick scale packet.size_bytes
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      hspend, uncurry]
    cases rs with
    | Err e => simp at hsv' ⊢; simp [hsv']
    | Ok b =>
      obtain ⟨hroom, hcost, hb, hc'⟩ := hsv'
      cases b with
      | true =>
        obtain ⟨rc, g1, s1, hcount, hcv⟩ := count_spec node g packet.size_bytes sourced
        simp only [↓reduceIte, hcount, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
        cases rc with
        | Err e => simp at hcv ⊢; simp [hcv]
        | Ok u =>
          obtain ⟨hf, hn, hr, hfb, hk, hpk, hby, hso⟩ := hcv
          have htok : true = false → packet.size_bytes.val =
              min r.packet_size_bytes.val (r.total_bytes.val - g1.bytes_emitted.val) := by simp
          obtain ⟨rq, g2, seq', hsucc, hsv2⟩ := successor_spec node nc stop parent packet g1
            {r with credit_quanta := c'} scale tick true seq htok
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hsucc, uncurry]
          cases rq with
          | Err e => simp at hsv2 ⊢; rcases hsv2 with h | h | h <;> simp [h]
          | Ok sc =>
            simp only [bind_ok]
            refine ⟨_, _, _, _, rfl, ?_⟩
            refine ⟨token, scale, tick, hsv, htv, c', hroom, hb, by simp [hc'], g1, g2, ?_, ?_, rfl, ?_⟩
            · simp only [← hb, ↓reduceIte]; exact ⟨hf, hn, hr, hfb, hk, hpk, hby, hso⟩
            · simpa [← hb] using hsv2
            · simp [record, hs, ht]
      | false =>
        have htok : false = false → packet.size_bytes.val =
            min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) := fun _ => token
        obtain ⟨rq, g2, seq', hsucc, hsv2⟩ := successor_spec node nc stop parent packet g
          {r with credit_quanta := c'} scale tick false seq htok
        simp only [Bool.false_eq_true, ↓reduceIte, hsucc, bind_ok, uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]
        cases rq with
        | Err e => simp at hsv2 ⊢; rcases hsv2 with h | h | h <;> simp [h]
        | Ok sc =>
          simp only [bind_ok]
          refine ⟨_, _, _, _, rfl, ?_⟩
          refine ⟨token, scale, tick, hsv, htv, c', hroom, hb, by simp [hc'], g, g2, ?_, ?_, rfl, ?_⟩
          · simp
          · simpa [← hb] using hsv2
          · simp [record, hs, ht]

end SourceProof
