import Proof.Source.Admit
import Proof.Endpoints.Funs

/-! Lowering builds constant sources the validator admits.

For a `TrafficKind::Constant` flow, `src/scenario/compile.rs` builds a `ConstantGenerator` that
copies the flow's traffic key (`lowered`), with no emissions, and a first emission that is
`Finished` at time 0 when `packet_count` is zero and otherwise `Scheduled` at `initial_delay_ns`
with a fresh `Data` packet of the packet size and one `PacketArrival` there (`Fresh`).
`packet_count` (extracted from the `days` crate) is the number of packets the generator sends,
and the validator's three constant checks accept every such state: it is consistent before its
first emission, starts as `SourceSpec.Constant.start`, and has all its packets to send. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

abbrev TrafficKey := RustEndpoints.scenario.compile.TrafficKey

/-- The constant generator lowering builds from a flow's traffic key (`compile.rs`, the
`TrafficKind::Constant` arm of the generator's `kind`). -/
def lowered (t : TrafficKey) : ConstantGenerator :=
  ⟨t.initial_delay_ns, t.interval_ns, t.packet_size_bytes,
    match t.termination with
    | .Bytes b => .Bytes b
    | .DurationNs d => .DurationNs d⟩

/-- Lowering's packet count of a constant flow is the validator's total of the lowered
generator. -/
theorem lowered_count_eq (t : TrafficKey) (hk : t.kind = .Constant) :
    RustEndpoints.scenario.compile.packet_count t = validate.source.constant_total (lowered t) := by
  unfold RustEndpoints.scenario.compile.packet_count validate.source.constant_total lowered
  cases t.termination <;> simp [hk]

/-- Lowering's packet count of a constant flow is the number of packets its generator sends. -/
theorem lowered_count_spec (t : TrafficKey) (hk : t.kind = .Constant)
    (hI : 0 < t.interval_ns.val) (hS : 0 < t.packet_size_bytes.val) :
    ∃ n, RustEndpoints.scenario.compile.packet_count t = ok n ∧
      ∀ k, (spec (lowered t)).sends k ↔ k < n.val := by
  rw [lowered_count_eq t hk]
  exact total_spec (lowered t) hI hS

theorem start_consistent (c : SourceSpec.Constant) (stop : ℕ) :
    c.Consistent stop 0 0 c.start := by
  unfold SourceSpec.Constant.start
  split_ifs with h
  · exact ⟨by simp, h, by simp [SourceSpec.Constant.departure]⟩
  · exact ⟨by simp, h⟩

variable {T0 T1 : Type} (pinst : core.ops.function.Fn T0 PayloadId (Option PacketDescriptor))
  (ainst : core.ops.function.Fn T1 (PayloadId × U64) Usize) (pk : T0) (ar : T1)

/-- The state lowering builds for a constant source that sends `n` packets: no emissions, and
either finished at time 0 (`n = 0`), or scheduled at the first departure with its own data packet
of the configured size and one matching arrival, as the validator's lookups report them. -/
def Fresh (g : FlowGeneratorState) (c : ConstantGenerator) (n : U64) : Prop :=
  g.packets_emitted = 0#u64 ∧ g.bytes_emitted = 0#u64 ∧
  if n.val = 0 then g.next_emission.status = .Finished ∧ g.next_emission.departure_time_ns = 0#u64
  else g.next_emission.status = .Scheduled ∧
    g.next_emission.departure_time_ns = c.first_departure_ns ∧
    ∃ p, pinst.call pk g.next_emission.payload = ok (some p) ∧ p.flow = g.flow ∧
      p.kind = .Data ∧ p.size_bytes = c.packet_size_bytes ∧
      ainst.call ar (p.id, c.first_departure_ns) = ok 1#usize

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or lift

theorem u64_ne_zero (x : U64) (h : 0 < x.val) : x ≠ 0#u64 := fun e => by
  rw [e] at h; simp at h

theorem shape_accepts (c : ConstantGenerator) (hI : 0 < c.interval_ns.val)
    (hS : 0 < c.packet_size_bytes.val)
    (hD : ∀ d, c.termination = .DurationNs d → c.first_departure_ns.val + d.val ≤ U64.max) :
    validate.source.constant_shape c = ok (.Ok ()) := by
  unfold validate.source.constant_shape
  simp only [u64_ne_zero _ hI, u64_ne_zero _ hS, ↓reduceIte]
  cases h : c.termination with
  | Bytes b => rfl
  | DurationNs d =>
    have m := U64.checked_add_bv_spec c.first_departure_ns d
    cases e : U64.checked_add c.first_departure_ns d with
    | none => rw [e] at m; exact absurd (hD d h) (by simpa using m)
    | some w => simp [e]

theorem remaining_accepts (g : FlowGeneratorState) (c : ConstantGenerator) (n : U64)
    (htot : validate.source.constant_total c = ok n)
    (hB : n.val * c.packet_size_bytes.val ≤ U64.max)
    (h0 : g.packets_emitted = 0#u64) (h0b : g.bytes_emitted = 0#u64) :
    validate.source.constant_remaining g c = ok (.Ok n) := by
  unfold validate.source.constant_remaining
  simp only [htot, bind_ok]
  have m1 := U64.checked_mul_bv_spec n c.packet_size_bytes
  cases e1 : U64.checked_mul n c.packet_size_bytes with
  | none => rw [e1] at m1; exact absurd hB (by simpa using m1)
  | some v =>
    have m2 := U64.checked_mul_bv_spec g.packets_emitted c.packet_size_bytes
    rw [h0] at m2
    cases e2 : U64.checked_mul 0#u64 c.packet_size_bytes with
    | none => rw [e2] at m2; simp at m2
    | some w =>
      rw [e2] at m2
      have hw : w = 0#u64 := UScalar.eq_of_val_eq (by simpa using m2.2.1)
      have s := U64.checked_sub_bv_spec n 0#u64
      cases e3 : U64.checked_sub n 0#u64 with
      | none => rw [e3] at s; simp at s
      | some r =>
        rw [e3] at s
        have hr : r = n := UScalar.eq_of_val_eq (by simpa using s.2.1)
        simp [h0, h0b, e2, hw, e3, hr]

theorem recurrence_first (g : FlowGeneratorState) (c : ConstantGenerator)
    (h0 : g.packets_emitted = 0#u64) :
    validate.source.recurrence g c = ok (.Ok c.first_departure_ns) := by
  unfold validate.source.recurrence
  have m := U64.checked_mul_bv_spec c.interval_ns 0#u64
  rw [h0]
  cases e : U64.checked_mul c.interval_ns 0#u64 with
  | none => rw [e] at m; simp at m
  | some o =>
    rw [e] at m
    have ho : o = 0#u64 := UScalar.eq_of_val_eq (by simpa using m.2.1)
    have a := U64.checked_add_bv_spec c.first_departure_ns 0#u64
    cases e2 : U64.checked_add c.first_departure_ns 0#u64 with
    | none =>
      rw [e2] at a; have := U64.le_max c.first_departure_ns; have := U64.max_eq; simp at a; omega
    | some w =>
      rw [e2] at a
      have hw : w = c.first_departure_ns := UScalar.eq_of_val_eq (by simpa using a.2.1)
      simp [ho, e2, hw, core.option.Option.and_then,
        validate.source.recurrence.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once]

theorem emission_accepts (g : FlowGeneratorState) (c : ConstantGenerator) (n stop : U64)
    (fresh : Fresh pinst ainst pk ar g c n) :
    validate.source.constant_emission pinst ainst g c n stop pk ar =
      ok (.Ok (decide (n.val ≠ 0))) := by
  obtain ⟨h0, -, hn⟩ := fresh
  unfold validate.source.constant_emission
  simp only [status_eq]
  by_cases hz : n.val = 0
  · have hn0 : n = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz)
    simp only [hz, ↓reduceIte] at hn
    obtain ⟨hs, -⟩ := hn
    simp [hn0, hs, status]
  · have hn0 : n ≠ 0#u64 := fun e => hz (by rw [e]; rfl)
    simp only [hz, ↓reduceIte] at hn
    obtain ⟨hs, ht, p, hp, hf, hd, hsz, ha⟩ := hn
    simp [hn0, hs, status, hp, ne_flow, hf, plain_data_eq, isData, hd, hsz,
      recurrence_first g c h0, ht, ha, hz]

/-- The fresh state of a constant source that sends `n` packets passes the validator's three
constant checks, with `n` packets remaining, and is the specification's start. -/
theorem fresh_admitted (g : FlowGeneratorState) (c : ConstantGenerator) (n stop : U64)
    (hI : 0 < c.interval_ns.val) (hS : 0 < c.packet_size_bytes.val)
    (hD : ∀ d, c.termination = .DurationNs d → c.first_departure_ns.val + d.val ≤ U64.max)
    (htot : validate.source.constant_total c = ok n)
    (hB : n.val * c.packet_size_bytes.val ≤ U64.max)
    (fresh : Fresh pinst ainst pk ar g c n) :
    validate.source.constant_shape c = ok (.Ok ()) ∧
    validate.source.constant_remaining g c = ok (.Ok n) ∧
    validate.source.constant_emission pinst ainst g c n stop pk ar =
      ok (.Ok (decide (n.val ≠ 0))) ∧
    (spec c).Consistent stop.val 0 0 (next g.next_emission) ∧ (spec c).Remaining 0 n.val ∧
    next g.next_emission = (spec c).start := by
  have hshape := shape_accepts c hI hS hD
  have hrem := remaining_accepts g c n htot hB fresh.1 fresh.2.1
  have hem := emission_accepts pinst ainst pk ar g c n stop fresh
  obtain ⟨hcons, hR, -⟩ := constant_admitted pinst ainst pk ar g c n stop _ hshape hrem hem
  obtain ⟨h0, h0b, hn⟩ := fresh
  have hp : g.packets_emitted.val = 0 := by rw [h0]; rfl
  have hb : g.bytes_emitted.val = 0 := by rw [h0b]; rfl
  rw [hp, hb] at hcons
  rw [hp] at hR
  refine ⟨hshape, hrem, hem, hcons, hR, ?_⟩
  have hk : (spec c).sends 0 ↔ 0 < n.val := by simpa using hR 0
  unfold SourceSpec.Constant.start
  by_cases hz : n.val = 0
  · simp only [hz, ↓reduceIte] at hn
    obtain ⟨hs, ht⟩ := hn
    have : ¬ (spec c).sends 0 := fun h => by have := hk.mp h; omega
    simp only [this, ↓reduceIte]
    simp [next, hs, ht, status]
  · simp only [hz, ↓reduceIte] at hn
    obtain ⟨hs, ht, -⟩ := hn
    have : (spec c).sends 0 := hk.mpr (by omega)
    simp only [this, ↓reduceIte]
    simp [next, hs, ht, status, spec]

/-- **R1.** Lowering builds constant sources the validator admits. For a parsed constant flow
(positive interval and packet size) whose duration end and byte count fit `u64` (the checks of
`validate_input_bounds`), the generator lowering builds from `packet_count`'s `n` passes
`constant_shape`, `constant_remaining` and `constant_emission`, is consistent before its first
emission with `n` packets to send, and starts as the specification's `start`. -/
theorem lowering_admitted (t : TrafficKey) (n stop : U64) (g : FlowGeneratorState)
    (hk : t.kind = .Constant) (hI : 0 < t.interval_ns.val) (hS : 0 < t.packet_size_bytes.val)
    (count : RustEndpoints.scenario.compile.packet_count t = ok n)
    (hD : ∀ d, t.termination = .DurationNs d → t.initial_delay_ns.val + d.val ≤ U64.max)
    (hB : t.packet_size_bytes.val * n.val ≤ U64.max)
    (fresh : Fresh pinst ainst pk ar g (lowered t) n) :
    validate.source.constant_shape (lowered t) = ok (.Ok ()) ∧
    validate.source.constant_remaining g (lowered t) = ok (.Ok n) ∧
    validate.source.constant_emission pinst ainst g (lowered t) n stop pk ar =
      ok (.Ok (decide (n.val ≠ 0))) ∧
    (spec (lowered t)).Consistent stop.val 0 0 (next g.next_emission) ∧
    (spec (lowered t)).Remaining 0 n.val ∧ next g.next_emission = (spec (lowered t)).start := by
  rw [lowered_count_eq t hk] at count
  refine fresh_admitted pinst ainst pk ar g (lowered t) n stop hI hS (fun d h => ?_) count
    (by simpa [lowered, Nat.mul_comm] using hB) fresh
  apply hD d
  cases e : t.termination <;> simp_all [lowered]

end SourceProof
