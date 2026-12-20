import Proof.Source.Constant

/-! The validator's constant-source checks (`validate::source`) accept
exactly the generators the specification calls consistent, with the
remaining packet count of `SourceSpec.Constant.Remaining`. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or lift

theorem sends_iff (c : ConstantGenerator) (hI : 0 < c.interval_ns.val)
    (hS : 0 < c.packet_size_bytes.val) (k : ℕ) :
    (spec c).sends k ↔ match c.termination with
      | .Bytes b => k * c.packet_size_bytes.val < b.val
      | .DurationNs d => k * c.interval_ns.val < d.val := by
  unfold SourceSpec.Constant.sends SourceSpec.Constant.departure
  cases h : c.termination <;> simp [spec, h]

/-- The total count is the number of packets the source sends. -/
theorem total_spec (c : ConstantGenerator) (hI : 0 < c.interval_ns.val)
    (hS : 0 < c.packet_size_bytes.val) :
    ∃ n : U64, validate.source.constant_total c = ok n ∧ ∀ k, (spec c).sends k ↔ k < n.val := by
  unfold validate.source.constant_total
  have key : ∀ (x step : U64), 0 < step.val →
      ∃ n : U64, (if x = 0#u64 then ok 0#u64 else do
          let i ← x - 1#u64
          let i1 ← i / step
          1#u64 + i1 : Result U64) = ok n ∧ ∀ k, k * step.val < x.val ↔ k < n.val := by
    intro x step hs
    by_cases hx : x = 0#u64
    · refine ⟨0#u64, by simp [hx], fun k => ?_⟩
      have : x.val = 0 := by rw [hx]; rfl
      simp [this]
    · have hx' : 0 < x.val := by
        rcases Nat.eq_zero_or_pos x.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) hx
        · exact h
      simp only [hx, ↓reduceIte]
      obtain ⟨i, hi, hiv, -⟩ := Protocols.success
        (U64.sub_spec (x := x) (y := 1#u64) (by simp; omega))
      obtain ⟨q, hq, hqv⟩ := Protocols.success (U64.div_spec i (y := step) (by omega))
      have hle : q.val ≤ i.val := by rw [hqv]; exact Nat.div_le_self _ _
      obtain ⟨n, hn, hnv⟩ := Protocols.success (U64.add_spec (x := 1#u64) (y := q)
        (by
          have hx := U64.le_max x
          have hm := U64.max_eq
          rw [show (1#u64).val = 1 from rfl] at hiv ⊢
          omega))
      refine ⟨n, by simp [hi, hq, hn], fun k => ?_⟩
      simp only [show (1#u64).val = 1 from rfl] at hiv hnv
      rw [hnv, hqv, hiv]
      constructor
      · intro h
        have : k ≤ (x.val - 1) / step.val := (Nat.le_div_iff_mul_le hs).mpr (by omega)
        omega
      · intro h
        have : k ≤ (x.val - 1) / step.val := by omega
        have := (Nat.le_div_iff_mul_le hs).mp this
        omega
  cases h : c.termination with
  | Bytes b =>
    obtain ⟨n, hn, hk⟩ := key b c.packet_size_bytes hS
    refine ⟨n, hn, fun k => ?_⟩
    rw [sends_iff c hI hS, h]; exact hk k
  | DurationNs d =>
    obtain ⟨n, hn, hk⟩ := key d c.interval_ns hI
    refine ⟨n, hn, fun k => ?_⟩
    rw [sends_iff c hI hS, h]; exact hk k

theorem shape_ok (c : ConstantGenerator)
    (h : validate.source.constant_shape c = ok (.Ok ())) :
    0 < c.interval_ns.val ∧ 0 < c.packet_size_bytes.val ∧
      ∀ d, c.termination = .DurationNs d → c.first_departure_ns.val + d.val ≤ U64.max := by
  unfold validate.source.constant_shape at h
  by_cases h1 : c.interval_ns = 0#u64
  · simp [h1] at h
  by_cases h2 : c.packet_size_bytes = 0#u64
  · simp [h1, h2] at h
  have p1 : 0 < c.interval_ns.val := by
    rcases Nat.eq_zero_or_pos c.interval_ns.val with e | e
    · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) h1
    · exact e
  have p2 : 0 < c.packet_size_bytes.val := by
    rcases Nat.eq_zero_or_pos c.packet_size_bytes.val with e | e
    · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) h2
    · exact e
  refine ⟨p1, p2, fun d hd => ?_⟩
  simp only [h1, h2, ↓reduceIte, hd] at h
  have m := U64.checked_add_bv_spec c.first_departure_ns d
  cases e : U64.checked_add c.first_departure_ns d <;> rw [e] at m <;> simp [e] at h
  exact m.1

/-- The generator's bytes are its full packets, and the remaining count is the number of packets
the source has still to send. -/
theorem remaining_ok (g : FlowGeneratorState) (c : ConstantGenerator) (r : U64)
    (hI : 0 < c.interval_ns.val) (hS : 0 < c.packet_size_bytes.val)
    (h : validate.source.constant_remaining g c = ok (.Ok r)) :
    g.bytes_emitted.val = g.packets_emitted.val * c.packet_size_bytes.val ∧
      (spec c).Remaining g.packets_emitted.val r.val := by
  obtain ⟨n, hn, hk⟩ := total_spec c hI hS
  unfold validate.source.constant_remaining at h
  simp only [hn, bind_ok] at h
  have m1 := U64.checked_mul_bv_spec n c.packet_size_bytes
  cases e1 : U64.checked_mul n c.packet_size_bytes <;> rw [e1] at m1 <;> simp [e1] at h
  have m2 := U64.checked_mul_bv_spec g.packets_emitted c.packet_size_bytes
  cases e2 : U64.checked_mul g.packets_emitted c.packet_size_bytes <;> rw [e2] at m2 <;>
    simp [e2] at h
  rename_i prod
  by_cases hb : g.bytes_emitted.val = prod.val
  · simp only [hb, ↓reduceIte] at h
    have s := U64.checked_sub_bv_spec n g.packets_emitted
    cases e3 : U64.checked_sub n g.packets_emitted <;> rw [e3] at s <;> simp [e3] at h
    subst h
    refine ⟨by rw [hb]; exact m2.2.1, fun j => ?_⟩
    rw [hk, s.2.1]; omega
  · simp [hb] at h

theorem status_eq (s t : GeneratorStatus) :
    GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq s t = ok (decide (status s = status t)) := by
  cases s <;> cases t <;> simp [GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, status] <;>
    decide

theorem recurrence_ok (g : FlowGeneratorState) (c : ConstantGenerator) (v : U64)
    (h : validate.source.recurrence g c = ok (.Ok v)) :
    v.val = c.first_departure_ns.val + g.packets_emitted.val * c.interval_ns.val := by
  unfold validate.source.recurrence at h
  have m := U64.checked_mul_bv_spec c.interval_ns g.packets_emitted
  cases e : U64.checked_mul c.interval_ns g.packets_emitted with
  | none => simp [e, core.option.Option.and_then] at h
  | some off =>
    rw [e] at m
    have a := U64.checked_add_bv_spec c.first_departure_ns off
    cases e2 : U64.checked_add c.first_departure_ns off with
    | none =>
      simp [e, e2, core.option.Option.and_then,
        validate.source.recurrence.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64,
        validate.source.recurrence.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once]
        at h
    | some w =>
      rw [e2] at a
      simp [e, e2, core.option.Option.and_then,
        validate.source.recurrence.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64,
        validate.source.recurrence.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once]
        at h
      subst h
      rw [a.2.1, m.2.1, Nat.mul_comm]

theorem ne_flow (a b : FlowId) :
    core.cmp.PartialEq.ne.trait_default FlowId.Insts.CoreCmpPartialEqFlowId a b =
      ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    FlowId.Insts.CoreCmpPartialEqFlowId.eq, UScalar.eq_equiv]

def isData : PacketKind → Bool
  | .Data => true
  | _ => false

theorem plain_data_eq (k : PacketKind) : validate.source.plain_data k = ok (isData k) := by
  cases k <;> rfl

theorem isData_iff (k : PacketKind) : isData k = true ↔ k = .Data := by
  cases k <;> simp [isData]

variable {T0 T1 : Type} (pinst : core.ops.function.Fn T0 PayloadId (Option PacketDescriptor))
  (ainst : core.ops.function.Fn T1 (PayloadId × U64) Usize) (pk : T0) (ar : T1)

/-- What the emission check establishes about an admitted constant source. -/
def EmissionAdmitted (g : FlowGeneratorState) (c : ConstantGenerator) (r stop : U64) (b : Bool) :
    Prop :=
  (g.next_emission.status = .Finished ↔ r.val = 0) ∧
  (g.next_emission.status = .Scheduled →
    b = true ∧ ∃ p, pinst.call pk g.next_emission.payload = ok (some p) ∧ p.flow = g.flow ∧
      p.kind = .Data ∧ p.size_bytes = c.packet_size_bytes ∧
      g.next_emission.departure_time_ns.val =
        c.first_departure_ns.val + g.packets_emitted.val * c.interval_ns.val ∧
      ainst.call ar (p.id, g.next_emission.departure_time_ns) = ok 1#usize) ∧
  (g.next_emission.status = .Stopped →
    g.next_emission.departure_time_ns.val =
      c.first_departure_ns.val + g.packets_emitted.val * c.interval_ns.val ∧
    stop.val < g.next_emission.departure_time_ns.val)

theorem emission_ok (g : FlowGeneratorState) (c : ConstantGenerator) (r stop : U64) (b : Bool)
    (h : validate.source.constant_emission pinst ainst g c r stop pk ar = ok (.Ok b)) :
    EmissionAdmitted pinst ainst pk ar g c r stop b := by
  unfold validate.source.constant_emission at h
  simp only [status_eq] at h
  by_cases hr : r = 0#u64
  · have hr' : r.val = 0 := by rw [hr]; rfl
    cases hs : g.next_emission.status <;> simp [hr, hs, status] at h
    · simp [EmissionAdmitted, hs, hr']
  · have hr' : r.val ≠ 0 := fun e => hr (UScalar.eq_of_val_eq (by rw [e]; rfl))
    cases hs : g.next_emission.status <;> simp only [hr, hs, status, ↓reduceIte, bind_ok,
      decide_true, decide_false, reduceCtorEq, Bool.false_eq_true] at h
    · -- Scheduled
      cases hp : pinst.call pk g.next_emission.payload with
      | ret o =>
        replace hp : pinst.call pk g.next_emission.payload = ok o := hp
        cases o with
        | none => simp [hp] at h
        | some p =>
          simp only [hp, bind_ok, ne_flow, plain_data_eq] at h
          by_cases hf : p.flow = g.flow
          case neg => simp [hf] at h
          by_cases hd : isData p.kind = true
          case neg => simp [hf, hd] at h
          by_cases hz : p.size_bytes = c.packet_size_bytes
          case neg => simp [hf, hd, hz] at h
          simp only [hf, hd, hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, bne_self_eq_false] at h
          cases hrec : validate.source.recurrence g c with
          | vis => simp [hrec] at h
          | div => simp [hrec] at h
          | ret o =>
            replace hrec : validate.source.recurrence g c = ok o := hrec
            cases o with
            | Err e => simp [hrec] at h
            | Ok v =>
              have hv := recurrence_ok g c v hrec
              simp only [hrec, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
              by_cases ht : g.next_emission.departure_time_ns = v
              case neg => simp [ht] at h
              simp only [ht, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
              cases hm : ainst.call ar (p.id, v) with
              | vis => simp [hm] at h
              | div => simp [hm] at h
              | ret m =>
                replace hm : ainst.call ar (p.id, v) = ok m := hm
                simp only [hm, bind_ok] at h
                by_cases h1 : m = 1#usize
                case neg => simp [h1] at h
                subst h1
                simp at h
                subst h
                refine ⟨by simp [hs, hr'], fun _ => ⟨rfl, p, hp, hf, (isData_iff _).mp hd, hz,
                  by rw [ht, hv], by rw [ht, hm]⟩, by simp [hs]⟩
      | vis => simp [hp] at h
      | div => simp [hp] at h
    · simp [EmissionAdmitted, hs, hr']
    · simp at h
    · -- Stopped
      cases hrec : validate.source.recurrence g c with
      | vis => simp [hrec] at h
      | div => simp [hrec] at h
      | ret o =>
        replace hrec : validate.source.recurrence g c = ok o := hrec
        cases o with
        | Err e => simp [hrec] at h
        | Ok v =>
          have hv := recurrence_ok g c v hrec
          simp only [hrec, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
          by_cases ht : g.next_emission.departure_time_ns = v
          case neg => simp [ht] at h
          by_cases hle : v ≤ stop
          · simp [ht, hle] at h
          · have hlt : stop.val < v.val := by
              have : ¬ v.val ≤ stop.val := hle
              omega
            refine ⟨by simp [hs, hr'], by simp [hs], fun _ => ⟨by rw [ht, hv], by rw [ht]; exact hlt⟩⟩

/-- An admitted constant source is consistent after its emissions, and a scheduled one names its
own full-size data packet with one matching arrival event. -/
theorem constant_admitted (g : FlowGeneratorState) (c : ConstantGenerator) (r stop : U64)
    (b : Bool) (hshape : validate.source.constant_shape c = ok (.Ok ()))
    (hrem : validate.source.constant_remaining g c = ok (.Ok r))
    (hem : validate.source.constant_emission pinst ainst g c r stop pk ar = ok (.Ok b)) :
    (spec c).Consistent stop.val g.packets_emitted.val g.bytes_emitted.val (next g.next_emission) ∧
    (spec c).Remaining g.packets_emitted.val r.val ∧
    EmissionAdmitted pinst ainst pk ar g c r stop b := by
  obtain ⟨hI, hS, -⟩ := shape_ok c hshape
  obtain ⟨hb, hR⟩ := remaining_ok g c r hI hS hrem
  have hE := emission_ok pinst ainst pk ar g c r stop b hem
  refine ⟨⟨by rw [hb]; rfl, ?_⟩, hR, hE⟩
  have hk : (spec c).sends g.packets_emitted.val ↔ 0 < r.val := by
    have := hR 0; simpa using this
  obtain ⟨hfin, hsch, hstp⟩ := hE
  have hdep : (spec c).departure g.packets_emitted.val =
      c.first_departure_ns.val + g.packets_emitted.val * c.interval_ns.val := rfl
  cases hs : g.next_emission.status with
  | Scheduled =>
    obtain ⟨-, p, -, -, -, -, ht, -⟩ := hsch hs
    simp only [next, hs, status]
    exact ⟨hk.mpr (by have := hfin.not.mp (by simp [hs]); omega), by rw [hdep, ht]⟩
  | Blocked =>
    simp only [next, hs, status]
    exact hk.mpr (by have := hfin.not.mp (by simp [hs]); omega)
  | Finished =>
    simp only [next, hs, status]
    intro h; have := hk.mp h; have := hfin.mp hs; omega
  | Stopped =>
    obtain ⟨ht, hlt⟩ := hstp hs
    simp only [next, hs, status]
    exact ⟨hk.mpr (by have := hfin.not.mp (by simp [hs]); omega), by rw [hdep, ht],
      by rw [hdep, ← ht]; exact hlt⟩

end SourceProof
