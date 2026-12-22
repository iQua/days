import Proof.Source.Spec
import Proof.Time.Key
import Proof.Words

/-! The constant source's arrival step (`scalar::source::constant`) emits
the specification's packet `k` and moves the generator to packet `k + 1`. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

def spec (c : ConstantGenerator) : SourceSpec.Constant :=
  ⟨c.first_departure_ns.val, c.interval_ns.val, c.packet_size_bytes.val,
    match c.termination with
    | .Bytes b => .bytes b.val
    | .DurationNs d => .duration d.val⟩

def status : GeneratorStatus → SourceSpec.Status
  | .Scheduled => .scheduled
  | .Blocked => .blocked
  | .Finished => .finished
  | .Stopped => .stopped

def next (e : ScheduledEmission) : SourceSpec.Next := ⟨status e.status, e.departure_time_ns.val⟩

theorem ne_status (s t : GeneratorStatus) :
    core.cmp.PartialEq.ne.trait_default GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus
      s t = ok (decide (status s ≠ status t)) := by
  cases s <;> cases t <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, status] <;> decide

theorem ne_payload (a b : PayloadId) :
    core.cmp.PartialEq.ne.trait_default PayloadId.Insts.CoreCmpPartialEqPayloadId a b =
      ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, UScalar.eq_equiv]

/-- The step's result for an admitted scheduled arrival: the counters and
next emission of `emit`, the generator's other fields unchanged, and a fresh
payload for a scheduled successor. -/
def Emitted (c : ConstantGenerator) (stop : U64) (node : NodeId) (nc seq : U64)
    (packet : PacketDescriptor) (g g' : FlowGeneratorState) (out : Option (PacketDescriptor × U64))
    (seq' : U64) : Prop :=
  let e := (spec c).emit stop.val g.packets_emitted.val
  g'.packets_emitted.val = e.packets ∧ g'.bytes_emitted.val = e.bytes ∧
  next g'.next_emission = e.next ∧
  g'.flow = g.flow ∧ g'.rng_state = g.rng_state ∧ g'.feedback = g.feedback ∧ g'.kind = g.kind ∧
  if e.next.status = .scheduled then
    g'.next_emission.payload.val = node.val + nc.val * seq.val ∧ seq'.val = seq.val + 1 ∧
    out = some (⟨g'.next_emission.payload, packet.flow, c.packet_size_bytes, false, .Data⟩,
      g'.next_emission.departure_time_ns)
  else out = none ∧ seq' = seq ∧ g'.next_emission.payload = g.next_emission.payload

theorem saturating (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  have := U64.le_max a
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

/-- **A step checks its packet itself**: the packet size, or what is left. -/
theorem next_packet_checks (packet : PacketDescriptor) (size total sent : U64) :
    source.next_packet packet size total sent =
      if packet.size_bytes.val = min size.val (total.val - sent.val) then ok (.Ok ())
      else ok (.Err (.InconsistentSourcePacket packet.flow packet.id)) := by
  have left := saturating total sent
  have least := core.cmp.impls.OrdU64.min_val size (core.num.U64.saturating_sub total sent)
  rw [left] at least
  unfold source.next_packet
  split <;> simp_all [lift, UScalar.eq_equiv]

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame

theorem constant_refines (node : NodeId) (nc stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g : FlowGeneratorState) (c : ConstantGenerator) (seq : U64)
    (kind : g.kind = .Constant c)
    (due : g.next_emission.status = .Scheduled ∧
      g.next_emission.departure_time_ns = parent.key.time_ns ∧ g.next_emission.payload = parent.payload)
    (size : packet.size_bytes = c.packet_size_bytes)
    (consistent : (spec c).Consistent stop.val g.packets_emitted.val g.bytes_emitted.val
      (next g.next_emission)) :
    ∃ r g' seq', source.constant node nc stop parent packet g seq = ok (r, g', seq') ∧
      match r with
      | .Ok out => Emitted c stop node nc seq packet g g' out seq'
      | .Err e => e = .CounterOverflow node ∨ e = .GeneratorTimeOverflow packet.flow ∨
          e = .PayloadSequenceOverflow node := by
  obtain ⟨hs, ht, hp⟩ := due
  obtain ⟨hb, hcons⟩ := consistent
  simp only [next, hs, status] at hcons
  obtain ⟨hsend, htime⟩ := hcons
  unfold source.constant
  simp only [ne_status, ne_payload, hs, ht, hp, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, lift, bind_ok, kind]
  have h1 := U64.checked_add_bv_spec g.packets_emitted 1#u64
  have h2 := U64.checked_add_bv_spec g.bytes_emitted packet.size_bytes
  cases e1 : U64.checked_add g.packets_emitted 1#u64 <;> rw [e1] at h1
  · simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  rename_i packets
  cases e2 : U64.checked_add g.bytes_emitted packet.size_bytes <;> rw [e2] at h2
  · simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  rename_i bytes
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  simp only at h1 h2
  obtain ⟨_, hpk, _⟩ := h1
  obtain ⟨_, hby, _⟩ := h2
  rw [show (1#u64).val = 1 from rfl] at hpk
  have hnow : parent.key.time_ns.val = (spec c).departure g.packets_emitted.val := by
    rw [← ht]; exact htime
  have halloc := EventProof.from_node_sequence_refines node nc seq
  dsimp only at halloc
  have hseq := U64.checked_add_bv_spec seq 1#u64
  rw [show (1#u64).val = 1 from rfl] at hseq
  simp only [allocate_payload_id]
  cases hterm : c.termination with
  | Bytes bound =>
    simp only [hterm]
    have hk : (spec c).departure (g.packets_emitted.val + 1) =
        parent.key.time_ns.val + c.interval_ns.val := by
      rw [hnow]; simp only [SourceSpec.Constant.departure, spec]; ring
    have hsends : (spec c).sends (g.packets_emitted.val + 1) ↔ bytes.val < bound.val := by
      simp only [SourceSpec.Constant.sends, spec, hterm]
      rw [hby, hb, size]; simp only [spec]; constructor <;> intro h <;> linarith
    by_cases hlt : bytes < bound
    · have hlt' : bytes.val < bound.val := hlt
      simp only [hlt, ↓reduceIte]
      have h3 := U64.checked_add_bv_spec parent.key.time_ns c.interval_ns
      cases e3 : U64.checked_add parent.key.time_ns c.interval_ns <;> rw [e3] at h3
      · simp [e3]
      rename_i t
      obtain ⟨_, ht3, _⟩ := h3
      simp only [e3, bind_ok]
      by_cases hst : t ≤ stop
      · have hst' : t.val ≤ stop.val := hst
        simp only [hst, ↓reduceIte]
        split at halloc
        · obtain ⟨pid, hpid, hpv⟩ := halloc
          cases e4 : U64.checked_add seq 1#u64 <;> rw [e4] at hseq
          · simp [hpid, e4]
          rename_i seq'
          obtain ⟨_, hseq', _⟩ := hseq
          simp only [hpid, e4, bind_ok]
          refine ⟨_, _, _, rfl, ?_⟩
          have hsk := hsends.mpr hlt'
          simp only [Emitted, SourceSpec.Constant.emit, SourceSpec.Constant.after, hsk,
            ↓reduceIte, hk, next, status]
          have hc : parent.key.time_ns.val + c.interval_ns.val ≤ stop.val := by omega
          simp only [hc, ↓reduceIte, ht3, hpk, hby, hb, size, spec, kind, hpv, hseq', true_and,
            and_true]
          ring
        · simp [halloc]
      · have hst' : ¬ t.val ≤ stop.val := hst
        simp only [hst, ↓reduceIte, bind_ok]
        refine ⟨_, _, _, rfl, ?_⟩
        have hsk := hsends.mpr hlt'
        simp only [Emitted, SourceSpec.Constant.emit, SourceSpec.Constant.after, hsk,
          ↓reduceIte, hk, next, status]
        have hc : ¬ parent.key.time_ns.val + c.interval_ns.val ≤ stop.val := by omega
        simp only [hc, ↓reduceIte, ht3, hpk, hby, hb, size, spec, kind, hp, true_and, and_true]
        refine ⟨by ring, by simp⟩
    · have hlt' : ¬ bytes.val < bound.val := hlt
      simp only [hlt, ↓reduceIte]
      refine ⟨_, _, _, rfl, ?_⟩
      have hsk : ¬ (spec c).sends (g.packets_emitted.val + 1) := fun h => hlt' (hsends.mp h)
      simp only [Emitted, SourceSpec.Constant.emit, SourceSpec.Constant.after, hsk,
        ↓reduceIte, next, status]
      simp only [hpk, hby, hb, size, spec, kind, hnow, hp, true_and, and_true]
      refine ⟨by ring, by simp⟩
  | DurationNs d =>
    simp only [hterm]
    have h3 := U64.checked_add_bv_spec c.first_departure_ns d
    cases e3 : U64.checked_add c.first_departure_ns d <;> rw [e3] at h3
    · simp
    rename_i fin
    obtain ⟨_, hf, _⟩ := h3
    simp only [bind_ok]
    have hsat := saturating fin parent.key.time_ns
    have hk : (spec c).departure (g.packets_emitted.val + 1) =
        parent.key.time_ns.val + c.interval_ns.val := by
      rw [hnow]; simp only [SourceSpec.Constant.departure, spec]; ring
    have hsends : (spec c).sends (g.packets_emitted.val + 1) ↔
        c.interval_ns.val < fin.val - parent.key.time_ns.val := by
      have hd : (spec c).limit = .duration d.val := by simp [spec, hterm]
      unfold SourceSpec.Constant.sends; rw [hd]; simp only
      rw [hk]; simp only [spec]; omega
    by_cases hlt : c.interval_ns < core.num.U64.saturating_sub fin parent.key.time_ns
    · have hlt' : c.interval_ns.val < fin.val - parent.key.time_ns.val := by
        have : c.interval_ns.val < (core.num.U64.saturating_sub fin parent.key.time_ns).val := hlt
        omega
      simp only [hlt, ↓reduceIte]
      obtain ⟨t, hadd, ht3⟩ := Protocols.success
        (U64.add_spec (x := parent.key.time_ns) (y := c.interval_ns) (by
          have := U64.le_max fin; omega))
      simp only [hadd, bind_ok]
      have hsk := hsends.mpr hlt'
      by_cases hst : t ≤ stop
      · have hst' : t.val ≤ stop.val := hst
        simp only [hst, ↓reduceIte]
        split at halloc
        · obtain ⟨pid, hpid, hpv⟩ := halloc
          cases e4 : U64.checked_add seq 1#u64 <;> rw [e4] at hseq
          · simp [hpid]
          rename_i seq'
          obtain ⟨_, hseq', _⟩ := hseq
          simp only [hpid, bind_ok]
          refine ⟨_, _, _, rfl, ?_⟩
          simp only [Emitted, SourceSpec.Constant.emit, SourceSpec.Constant.after, hsk,
            ↓reduceIte, hk, next, status]
          have hc : parent.key.time_ns.val + c.interval_ns.val ≤ stop.val := by omega
          simp only [hc, ↓reduceIte, ht3, hpk, hby, hb, size, spec, kind, hpv, hseq', true_and,
            and_true]
          ring
        · simp [halloc]
      · have hst' : ¬ t.val ≤ stop.val := hst
        simp only [hst, ↓reduceIte]
        refine ⟨_, _, _, rfl, ?_⟩
        simp only [Emitted, SourceSpec.Constant.emit, SourceSpec.Constant.after, hsk,
          ↓reduceIte, hk, next, status]
        have hc : ¬ parent.key.time_ns.val + c.interval_ns.val ≤ stop.val := by omega
        simp only [hc, ↓reduceIte, ht3, hpk, hby, hb, size, spec, kind, hp, true_and, and_true]
        refine ⟨by ring, by simp⟩
    · have hlt' : ¬ c.interval_ns.val < fin.val - parent.key.time_ns.val := by
        have : ¬ c.interval_ns.val < (core.num.U64.saturating_sub fin parent.key.time_ns).val := hlt
        omega
      simp only [hlt, ↓reduceIte, bind_ok]
      refine ⟨_, _, _, rfl, ?_⟩
      have hsk : ¬ (spec c).sends (g.packets_emitted.val + 1) := fun h => hlt' (hsends.mp h)
      simp only [Emitted, SourceSpec.Constant.emit, SourceSpec.Constant.after, hsk,
        ↓reduceIte, next, status]
      simp only [hpk, hby, hb, size, spec, kind, hnow, hp, true_and, and_true]
      refine ⟨by ring, by simp⟩

end SourceProof

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

/-- A sourced packet is counted at its host, and claims the transmitter for a `TxReady` at the
same instant exactly when nothing is in service and none is pending
(`SourceSpec.claims`). -/
theorem inject_spec (node : NodeId) (sourced : U64) (busy : Option PayloadId) (pending : Bool) :
    ∃ r sourced' pending', source.inject node sourced busy pending = ok (r, sourced', pending') ∧
      if sourced.val + 1 ≤ U64.max then
        sourced'.val = sourced.val + 1 ∧
          r = .Ok (SourceSpec.claims busy.isSome pending) ∧
          pending' = (pending || SourceSpec.claims busy.isSome pending)
      else r = .Err (.CounterOverflow node) ∧ sourced' = sourced ∧ pending' = pending := by
  have h := U64.checked_add_bv_spec sourced 1#u64
  rw [show (1#u64).val = 1 from rfl] at h
  simp only [source.inject, lift, bind_ok]
  cases e : U64.checked_add sourced 1#u64 with
  | none =>
    rw [e] at h
    refine ⟨.Err (.CounterOverflow node), sourced, pending, by simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame], ?_⟩
    simp [show ¬ sourced.val + 1 ≤ U64.max by omega]
  | some v =>
    rw [e] at h
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      source.claim]
    cases busy <;> cases pending <;>
      simp [core.option.Option.is_none, h.1, h.2.1, SourceSpec.claims]

end SourceProof
