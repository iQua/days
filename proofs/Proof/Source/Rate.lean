import Proof.Source.Arith

/-! The rate source's tick, piece by piece: the credit and emission
decision (`spend`), the counters (`count`) and the next tick (`successor`). -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or lift

/-- One tick's credit and the emission decision in quanta. -/
theorem spend_spec (node : NodeId) (credit tick scale : U128) (size : U64) :
    ∃ r c', source.spend node credit tick scale size = ok (r, c') ∧
      match r with
      | .Ok b => credit.val + tick.val ≤ U128.max ∧ size.val * 8 * scale.val ≤ U128.max ∧
          b = decide (size.val * 8 * scale.val ≤ credit.val + tick.val) ∧
          c'.val = if b then credit.val + tick.val - size.val * 8 * scale.val
            else credit.val + tick.val
      | .Err e => e = .CounterOverflow node := by
  obtain ⟨o, ho, hov⟩ := cost_spec size scale
  simp only [source.spend, ho, bind_ok]
  cases o with
  | none => simp
  | some cost =>
    simp only at hov
    have h := U128.checked_add_bv_spec credit tick
    cases e : U128.checked_add credit tick <;> rw [e] at h
    · simp [lift, e]
    rename_i total
    obtain ⟨hle, hv, _⟩ := h
    have hcm := U128.le_max cost
    simp only [lift, e, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok]
    by_cases hc : total ≥ cost
    · have hc' : cost.val ≤ total.val := hc
      obtain ⟨d, hd, hdv⟩ := Protocols.success (U128.sub_spec (x := total) (y := cost) hc')
      simp only [hc, ↓reduceIte, hd, bind_ok]
      refine ⟨_, _, rfl, ?_⟩
      simp only
      have hb : size.val * 8 * scale.val ≤ credit.val + tick.val := by omega
      refine ⟨hle, by rw [← hov]; scalar_tac, by simp [hb], ?_⟩
      simp only [hb, decide_true, ↓reduceIte]
      omega
    · have hc' : ¬ cost.val ≤ total.val := hc
      simp only [hc, ↓reduceIte]
      refine ⟨_, _, rfl, ?_⟩
      simp only
      have hb : ¬ size.val * 8 * scale.val ≤ credit.val + tick.val := by omega
      refine ⟨hle, by rw [← hov]; scalar_tac, by simp [hb], ?_⟩
      simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-- The counters of an emitted packet. -/
theorem count_spec (node : NodeId) (g : FlowGeneratorState) (size sourced : U64) :
    ∃ r g' sourced', source.count node g size sourced = ok (r, g', sourced') ∧
      match r with
      | .Ok () => g'.flow = g.flow ∧ g'.next_emission = g.next_emission ∧
          g'.rng_state = g.rng_state ∧ g'.feedback = g.feedback ∧ g'.kind = g.kind ∧
          g'.packets_emitted.val = g.packets_emitted.val + 1 ∧
          g'.bytes_emitted.val = g.bytes_emitted.val + size.val ∧
          sourced'.val = sourced.val + 1
      | .Err e => e = .CounterOverflow node := by
  have h1 := U64.checked_add_bv_spec g.packets_emitted 1#u64
  have h2 := U64.checked_add_bv_spec g.bytes_emitted size
  have h3 := U64.checked_add_bv_spec sourced 1#u64
  simp only [source.count, lift, bind_ok]
  cases e1 : U64.checked_add g.packets_emitted 1#u64 <;> rw [e1] at h1
  · simp
  cases e2 : U64.checked_add g.bytes_emitted size <;> rw [e2] at h2
  · simp
  cases e3 : U64.checked_add sourced 1#u64 <;> rw [e3] at h3
  · simp
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine ⟨_, _, _, rfl, ?_⟩
  simp only at h1 h2 h3 ⊢
  exact ⟨trivial, trivial, trivial, trivial, trivial, h1.2.1, h2.2.1, h3.2.1⟩

/-- The next tick after a counted tick at `now`, in quanta and bytes. `credit` is the
generator's credit after the tick and `tick` one tick's credit. -/
def Succeeds (node : NodeId) (nc stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g : FlowGeneratorState) (r : RateGenerator) (scale tick : U128) (emitted : Bool)
    (seq : U64) (s : source.Successor) (g' : FlowGeneratorState) (seq' : U64) : Prop :=
  let now := parent.key.time_ns.val
  let head := min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val)
  g'.packets_emitted = g.packets_emitted ∧ g'.bytes_emitted = g.bytes_emitted ∧
  g'.flow = g.flow ∧ g'.rng_state = g.rng_state ∧ g'.feedback = g.feedback ∧ g'.kind = g.kind ∧
  if r.total_bytes.val ≤ g.bytes_emitted.val then
    s = ⟨none, none, !emitted⟩ ∧ g'.next_emission = {g.next_emission with status := .Finished} ∧
      seq' = seq
  else if stop.val < now + r.pacing_interval_ns.val then
    s = ⟨none, none, !emitted⟩ ∧ g'.next_emission.status = .Stopped ∧
      g'.next_emission.departure_time_ns.val = now + r.pacing_interval_ns.val ∧
      g'.next_emission.payload = g.next_emission.payload ∧ seq' = seq
  else
    g'.next_emission.departure_time_ns.val = now + r.pacing_interval_ns.val ∧
    g'.next_emission.status =
      (if r.credit_quanta.val + tick.val ≤ U128.max ∧
          head * 8 * scale.val ≤ r.credit_quanta.val + tick.val then .Scheduled else .Blocked) ∧
    s.next = some (g'.next_emission.payload, g'.next_emission.departure_time_ns) ∧
    s.terminal = false ∧
    if emitted then
      g'.next_emission.payload.val = node.val + nc.val * seq.val ∧ seq'.val = seq.val + 1 ∧
        ∃ size : U64, size.val = head ∧
          s.fresh = some ⟨g'.next_emission.payload, packet.flow, size, false, .Data⟩
    else g'.next_emission.payload = packet.id ∧ seq' = seq ∧ s.fresh = none

theorem successor_spec (node : NodeId) (nc stop : U64) (parent : Event)
    (packet : PacketDescriptor) (g : FlowGeneratorState) (r : RateGenerator) (scale tick : U128)
    (emitted : Bool) (seq : U64)
    (token : emitted = false → packet.size_bytes.val =
      min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val)) :
    ∃ res g' seq', source.successor node nc stop parent packet g r scale tick emitted seq =
        ok (res, g', seq') ∧
      match res with
      | .Ok s => Succeeds node nc stop parent packet g r scale tick emitted seq s g' seq'
      | .Err e => e = .GeneratorTimeOverflow packet.flow ∨ e = .PayloadSequenceOverflow node ∨
          e = .CounterOverflow node := by
  unfold source.successor
  by_cases hfin : g.bytes_emitted ≥ r.total_bytes
  · have hfin' : r.total_bytes.val ≤ g.bytes_emitted.val := hfin
    simp only [hfin, ↓reduceIte, bind_ok]
    refine ⟨_, _, _, rfl, ?_⟩
    simp only [Succeeds, hfin', ↓reduceIte]
    simp
  have hfin' : ¬ r.total_bytes.val ≤ g.bytes_emitted.val := hfin
  simp only [hfin, ↓reduceIte]
  have h1 := U64.checked_add_bv_spec parent.key.time_ns r.pacing_interval_ns
  cases e1 : U64.checked_add parent.key.time_ns r.pacing_interval_ns <;> rw [e1] at h1
  · simp
  rename_i t
  obtain ⟨_, ht, _⟩ := h1
  simp only [lift, e1, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok]
  by_cases hst : t ≤ stop
  case neg =>
    have hst' : stop.val < parent.key.time_ns.val + r.pacing_interval_ns.val := by
      have : ¬ t.val ≤ stop.val := hst; omega
    simp only [hst, ↓reduceIte, hfin, bind_ok]
    refine ⟨_, _, _, rfl, ?_⟩
    simp only [Succeeds, hfin', hst', ↓reduceIte]
    simp [ht]
  have hst' : ¬ stop.val < parent.key.time_ns.val + r.pacing_interval_ns.val := by
    have : t.val ≤ stop.val := hst; omega
  simp only [hst, ↓reduceIte]
  have hadd := U128.checked_add_bv_spec r.credit_quanta tick
  cases emitted
  case false =>
    have htok := token rfl
    obtain ⟨o, ho, hov⟩ := cost_spec packet.size_bytes scale
    simp only [Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
    cases o with
    | none => simp
    | some cost =>
      simp only [bind_ok] at hov ⊢
      cases e2 : U128.checked_add r.credit_quanta tick <;> rw [e2] at hadd
      · simp only [core.option.Option.is_some_and_none, bind_ok, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, _, rfl, ?_⟩
        simp only [Succeeds, hfin', hst', ↓reduceIte]
        have hno : ¬ (r.credit_quanta.val + tick.val ≤ U128.max ∧
            min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) * 8 * scale.val ≤
              r.credit_quanta.val + tick.val) := fun h => by simp at hadd; omega
        simp only [hno, ↓reduceIte]
        simp [ht]
      · rename_i total
        obtain ⟨hle, hv, _⟩ := hadd
        simp only [core.option.Option.is_some_and_some,
          source.successor.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool,
          source.successor.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool.call_once, bind_ok]
        have hiff : (total ≥ cost) ↔ (r.credit_quanta.val + tick.val ≤ U128.max ∧
            min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) * 8 * scale.val ≤
              r.credit_quanta.val + tick.val) := by
          have hge' : total ≥ cost ↔ cost.val ≤ total.val := Iff.rfl
          rw [hge', hov, hv, htok]
          exact ⟨fun h => ⟨hle, h⟩, fun h => h.2⟩
        by_cases hge : total ≥ cost
        · simp only [hge, decide_true, ↓reduceIte, bind_ok]
          refine ⟨_, _, _, rfl, ?_⟩
          simp only [Succeeds, hfin', hst', ↓reduceIte, hiff.mp hge]
          simp [ht]
        · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
          refine ⟨_, _, _, rfl, ?_⟩
          simp only [Succeeds, hfin', hst', ↓reduceIte, (iff_false_left hge).mp hiff]
          simp [ht]
  case true =>
    have halloc := EventProof.from_node_sequence_refines node nc seq
    dsimp only at halloc
    have hseq := U64.checked_add_bv_spec seq 1#u64
    rw [show (1#u64).val = 1 from rfl] at hseq
    simp only [↓reduceIte, allocate_payload_id]
    split at halloc
    case isFalse => simp [halloc]
    obtain ⟨pid, hpid, hpv⟩ := halloc
    cases e4 : U64.checked_add seq 1#u64 <;> rw [e4] at hseq
    · simp [hpid, e4]
    rename_i seq'
    obtain ⟨_, hseq', _⟩ := hseq
    have hlt : g.bytes_emitted.val ≤ r.total_bytes.val := by omega
    obtain ⟨rem, hrem, hremv, -⟩ := Protocols.success
      (U64.sub_spec (x := r.total_bytes) (y := g.bytes_emitted) hlt)
    have hmin := core.cmp.impls.OrdU64.min_val r.packet_size_bytes rem
    simp only [hpid, e4, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, hrem]
    obtain ⟨o, ho, hov⟩ := cost_spec (core.cmp.impls.OrdU64.min r.packet_size_bytes rem) scale
    simp only [ho, bind_ok]
    cases o with
    | none => simp
    | some cost =>
      simp only at hov
      simp only [bind_ok]
      cases e2 : U128.checked_add r.credit_quanta tick <;> rw [e2] at hadd
      · simp only [core.option.Option.is_some_and_none, bind_ok, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, _, rfl, ?_⟩
        simp only [Succeeds, hfin', hst', ↓reduceIte]
        have hno : ¬ (r.credit_quanta.val + tick.val ≤ U128.max ∧
            min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) * 8 * scale.val ≤
              r.credit_quanta.val + tick.val) := fun h => by simp at hadd; omega
        simp only [hno, ↓reduceIte]
        simp [ht, hpv, hseq', hmin, hremv]
      · rename_i total
        obtain ⟨hle, hv, _⟩ := hadd
        simp only [core.option.Option.is_some_and_some,
          source.successor.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool,
          source.successor.closure.Insts.CoreOpsFunctionFnOnceTupleU128Bool.call_once, bind_ok]
        have hiff : (total ≥ cost) ↔ (r.credit_quanta.val + tick.val ≤ U128.max ∧
            min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) * 8 * scale.val ≤
              r.credit_quanta.val + tick.val) := by
          have hge' : total ≥ cost ↔ cost.val ≤ total.val := Iff.rfl
          rw [hge', hov, hv, hmin, hremv]
          exact ⟨fun h => ⟨hle, h⟩, fun h => h.2⟩
        by_cases hge : total ≥ cost
        · simp only [hge, decide_true, ↓reduceIte, bind_ok]
          refine ⟨_, _, _, rfl, ?_⟩
          simp only [Succeeds, hfin', hst', ↓reduceIte, hiff.mp hge]
          simp [ht, hpv, hseq', hmin, hremv]
        · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
          refine ⟨_, _, _, rfl, ?_⟩
          simp only [Succeeds, hfin', hst', ↓reduceIte, (iff_false_left hge).mp hiff]
          simp [ht, hpv, hseq', hmin, hremv]

end SourceProof
