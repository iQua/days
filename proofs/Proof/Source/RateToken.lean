import Proof.Source.Admit
import Proof.Source.Arith
import Proof.Source.Bucket

/-! The validator's status and token checks for a rate source. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or

/-- A rate source is finished exactly when no bytes remain. -/
theorem rate_status_ok (st : GeneratorStatus) (rem : U64) (a : Bool)
    (h : validate.source.rate_status st rem = ok (.Ok a)) :
    (a = true ↔ (st = .Scheduled ∨ st = .Blocked)) ∧
    ((st = .Scheduled ∨ st = .Blocked) → rem.val ≠ 0) ∧ (st = .Finished ↔ rem.val = 0) := by
  unfold validate.source.rate_status at h
  have h0 : rem = 0#u64 ↔ rem.val = 0 := ⟨fun e => by rw [e]; rfl,
    fun e => UScalar.eq_of_val_eq (by rw [e]; rfl)⟩
  by_cases hr : rem = 0#u64 <;> cases st <;>
    simp [status_eq, ne_status, status, hr] at h <;> subst h <;> simp_all

/-- The rate bookkeeping: every packet so far was full but the one that completed the flow, and
the remaining count is the specification's number of packets still to send. -/
theorem rate_remaining_ok (g : FlowGeneratorState) (r : RateGenerator) (n : U64)
    (hS : 0 < r.packet_size_bytes.val)
    (h : validate.source.rate_remaining g r = ok (.Ok n)) :
    g.bytes_emitted.val = min (g.packets_emitted.val * r.packet_size_bytes.val) r.total_bytes.val ∧
      g.bytes_emitted.val ≤ r.total_bytes.val ∧
      (SourceProof.rspec r).RemainingPackets g.bytes_emitted.val n.val := by
  unfold validate.source.rate_remaining at h
  by_cases hb : g.bytes_emitted > r.total_bytes
  · simp only [hb, ↓reduceIte] at h; simp at h
  have hb' : g.bytes_emitted.val ≤ r.total_bytes.val := by
    have : ¬ r.total_bytes.val < g.bytes_emitted.val := hb; omega
  simp only [hb, ↓reduceIte, lift, bind_ok] at h
  have m := U128.checked_mul_bv_spec (core.convert.num.FromU128U64.from g.packets_emitted)
    (core.convert.num.FromU128U64.from r.packet_size_bytes)
  rw [wide, wide] at m
  cases e : U128.checked_mul (core.convert.num.FromU128U64.from g.packets_emitted)
    (core.convert.num.FromU128U64.from r.packet_size_bytes) with
  | none =>
    rw [e] at m
    have hp := U64.le_max g.packets_emitted
    have hz := U64.le_max r.packet_size_bytes
    simp [U128.max, U128.numBits, UScalarTy.U128_numBits_eq, U64.max_eq] at m hp hz
    have := Nat.mul_le_mul hp hz; omega
  | some prod =>
  rw [e] at m
  simp only [e, core.option.Option.map,
    validate.source.rate_remaining.closure.Insts.CoreOpsFunctionFnOnceTupleU128U128,
    validate.source.rate_remaining.closure.Insts.CoreOpsFunctionFnOnceTupleU128U128.call_once,
    lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at h
  have hmin := core.cmp.impls.OrdU128.min_val prod (core.convert.num.FromU128U64.from r.total_bytes)
  rw [wide] at hmin
  by_cases heq : g.bytes_emitted.val = min prod.val r.total_bytes.val
  case neg => simp [wide, hmin, heq] at h
  simp [wide, hmin, heq] at h
  obtain ⟨x, hx, hxv, -⟩ := Protocols.success
    (U64.sub_spec (x := r.total_bytes) (y := g.bytes_emitted) hb')
  simp only [hx, bind_ok] at h
  obtain ⟨z, hz, hzb⟩ := Protocols.success
    (UScalar.div_ceil.spec_bounds x r.packet_size_bytes (by omega))
  simp only [core.num.U64.div_ceil, hz, bind_ok] at h
  simp at h; subst h
  rw [m.2.1] at heq
  refine ⟨heq, hb', ?_, ?_⟩
  · simp only [SourceProof.rspec]; omega
  · intro k hk
    simp only [SourceProof.rspec]
    have : k * r.packet_size_bytes.val + r.packet_size_bytes.val ≤ z.val * r.packet_size_bytes.val := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
    omega

/-- **The counts of a paced source agree**: its bytes are those of its packets, and it is finished exactly when it
has sent all bytes. -/
def Counted (g : FlowGeneratorState) (r : RateGenerator) : Prop :=
  (∃ left, validate.source.rate_remaining g r = ok (.Ok left)) ∧
    (g.next_emission.status = .Finished ↔ g.bytes_emitted.val = r.total_bytes.val)

variable {T0 T1 : Type} (pinst : core.ops.function.Fn T0 PayloadId (Option PacketDescriptor))
  (tinst : core.ops.function.Fn T1 (PayloadId × U64) Usize) (pk : T0) (tk : T1)

/-- What the token check establishes about a pending rate source. -/
def TokenAdmitted (g : FlowGeneratorState) (r : RateGenerator) (cr : validate.source.Credit)
    (rem : U64) : Prop :=
  ∃ p, pinst.call pk g.next_emission.payload = ok (some p) ∧ p.ecn_marked = false ∧
    p.flow = g.flow ∧ p.kind = .Data ∧
    p.size_bytes.val = min r.packet_size_bytes.val rem.val ∧
    r.credit_quanta.val + cr.tick.val ≤ U128.max ∧
    (g.next_emission.status = .Scheduled ↔
      min r.packet_size_bytes.val rem.val * 8 * cr.scale.val ≤ r.credit_quanta.val + cr.tick.val) ∧
    (g.next_emission.status = .Scheduled ∨ g.next_emission.status = .Blocked) ∧
    (∃ j, g.next_emission.departure_time_ns.val =
      r.first_pacing_time_ns.val + j * r.pacing_interval_ns.val) ∧
    tinst.call tk (p.id, g.next_emission.departure_time_ns) = ok 1#usize

theorem status_inj {s t : GeneratorStatus} (h : status s = status t) : s = t := by
  cases s <;> cases t <;> simp_all [status]

theorem rate_token_ok (g : FlowGeneratorState) (r : RateGenerator) (cr : validate.source.Credit)
    (rem : U64) (hI : 0 < r.pacing_interval_ns.val)
    (h : validate.source.rate_token pinst tinst g r cr rem pk tk = ok (.Ok ())) :
    TokenAdmitted pinst tinst pk tk g r cr rem := by
  unfold validate.source.rate_token at h
  cases hp : pinst.call pk g.next_emission.payload with
  | vis => simp [hp] at h
  | div => simp [hp] at h
  | ret o =>
  replace hp : pinst.call pk g.next_emission.payload = ok o := hp
  cases o with
  | none => simp [hp] at h
  | some p =>
  simp only [hp, bind_ok] at h
  by_cases he : p.ecn_marked = true
  · simp only [he, ↓reduceIte] at h; simp at h
  simp only [he, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, ne_flow, plain_data_eq] at h
  have hmin := core.cmp.impls.OrdU64.min_val r.packet_size_bytes rem
  by_cases hf : p.flow = g.flow
  case neg => simp [hf] at h
  by_cases hd : isData p.kind = true
  case neg => simp [hf, hd] at h
  by_cases hz : p.size_bytes = core.cmp.impls.OrdU64.min r.packet_size_bytes rem
  case neg => simp [hf, hd, hz] at h
  simp only [hf, hd, hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
    ↓reduceIte, bne_self_eq_false] at h
  obtain ⟨o, ho, hov⟩ := cost_spec (core.cmp.impls.OrdU64.min r.packet_size_bytes rem) cr.scale
  simp only [ho, bind_ok] at h
  cases o with
  | none => simp at h
  | some cost =>
  simp only at hov
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok] at h
  have m5 := U128.checked_add_bv_spec r.credit_quanta cr.tick
  cases e5 : U128.checked_add r.credit_quanta cr.tick with
  | none => simp only [e5] at h; simp at h
  | some next =>
  rw [e5] at m5
  simp only [e5, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok] at h
  have hcost : cost.val = min r.packet_size_bytes.val rem.val * 8 * cr.scale.val := by
    rw [hov, hmin]
  -- the status
  have hstat : g.next_emission.status =
      if next ≥ cost then GeneratorStatus.Scheduled else GeneratorStatus.Blocked := by
    by_cases hge : next ≥ cost
    · simp only [hge, ↓reduceIte, bind_ok, ne_status] at h
      by_cases hs : status g.next_emission.status = status .Scheduled
      · simp only [hge, ↓reduceIte]; exact status_inj hs
      · simp [hs] at h
    · simp only [hge, ↓reduceIte, bind_ok, ne_status] at h
      by_cases hs : status g.next_emission.status = status .Blocked
      · simp only [hge, ↓reduceIte]; exact status_inj hs
      · simp [hs] at h
  have hge' : (next ≥ cost) ↔ min r.packet_size_bytes.val rem.val * 8 * cr.scale.val ≤
      r.credit_quanta.val + cr.tick.val := by
    rw [← hcost, ← m5.2.1]; rfl
  have hstat' := hstat
  by_cases hge : next ≥ cost <;> simp only [hge, ↓reduceIte, bind_ok] at h hstat' <;>
    simp only [ne_status, hstat', status, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    by_cases hlt : g.next_emission.departure_time_ns < r.first_pacing_time_ns
    · simp [hlt] at h
    simp only [hlt, ↓reduceIte] at h
    have hle : r.first_pacing_time_ns.val ≤ g.next_emission.departure_time_ns.val := by
      have : ¬ g.next_emission.departure_time_ns.val < r.first_pacing_time_ns.val := hlt; omega
    obtain ⟨d, hsub, hdv, -⟩ := Protocols.success (U64.sub_spec
      (x := g.next_emission.departure_time_ns) (y := r.first_pacing_time_ns) hle)
    simp only [hsub, bind_ok] at h
    obtain ⟨m, hm, hmv⟩ := Protocols.success (U64.rem_spec d (y := r.pacing_interval_ns) (by omega))
    simp only [hm, bind_ok] at h
    by_cases hm0 : m = 0#u64
    case neg => simp [hm0] at h
    simp only [hm0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    cases ht : tinst.call tk (p.id, g.next_emission.departure_time_ns) with
    | vis => simp [ht] at h
    | div => simp [ht] at h
    | ret c =>
    replace ht : tinst.call tk (p.id, g.next_emission.departure_time_ns) = ok c := ht
    simp only [ht, bind_ok] at h
    by_cases hc1 : c = 1#usize
    case neg => simp [hc1] at h
    subst hc1
    have hm0' : m.val = 0 := by rw [hm0]; rfl
    refine ⟨p, hp, by simpa using he, hf, (isData_iff _).mp hd, by rw [hz, hmin], m5.1, ?_, ?_,
      ⟨d.val / r.pacing_interval_ns.val, ?_⟩, ht⟩
    · rw [hstat, ← hge']; by_cases hge : next ≥ cost <;> simp [hge]
    · rw [hstat]; by_cases hge : next ≥ cost <;> simp [hge]
    · have := Nat.div_add_mod d.val r.pacing_interval_ns.val
      rw [← hmv, hm0'] at this
      rw [Nat.mul_comm] at this
      omega

end SourceProof
