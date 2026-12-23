import Proof.Dcqcn.AdmissionChecks
import Proof.Source.RateAdmit
import Proof.Source.RateToken

/-! Successful admission of an unreliable DCQCN sender. The two lookups
are the caller's actual packet and event queries. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image
open LeanGuard.Days.Dcqcn

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch core.option.Option.ok_or lift

variable {T0 T1 : Type} (pk : core.ops.function.Fn T0 PayloadId (Option PacketDescriptor))
  (tk : core.ops.function.Fn T1 (PayloadId × U64) Usize) (packets : T0) (ticks : T1)

/-- The packet and timer obligations of the next pacing event. -/
def Token (g : FlowGeneratorState) (d : DcqcnGenerator) : Prop :=
  ∃ p, pk.call packets g.next_emission.payload = ok (some p) ∧
    p.flow = g.flow ∧ p.kind = .Data ∧ p.ecn_marked = false ∧
    p.size_bytes.val = min d.rate.packet_size_bytes.val
      (d.rate.total_bytes.val - g.bytes_emitted.val) ∧
    tk.call ticks (p.id, g.next_emission.departure_time_ns) = ok 1#usize ∧
    ∃ j, g.next_emission.departure_time_ns.val =
      d.rate.first_pacing_time_ns.val + j * d.rate.pacing_interval_ns.val

private theorem pending_test (s : GeneratorStatus) (hs : s = .Scheduled ∨ s = .Blocked) :
    (if decide (SourceProof.status s = SourceProof.status .Scheduled) then ok true
      else GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq s .Blocked) = ok true ∧
    decide (SourceProof.status s ≠ SourceProof.status .Stopped) = true ∧
    decide (SourceProof.status s = SourceProof.status .Finished) = false := by
  rcases hs with rfl | rfl <;> simp [SourceProof.status_eq, SourceProof.status]

private theorem refused {p : Prop} [Decidable p] {e : validate.dcqcn.DcqcnRefusal}
    {m : Result (core.result.Result Bool validate.dcqcn.DcqcnRefusal)} {a : Bool}
    (h : (if p then ok (.Err e) else m) = ok (.Ok a)) : ¬p ∧ m = ok (.Ok a) := by
  split at h
  · simp at h
  · exact ⟨by assumption, h⟩

private theorem required {p : Prop} [Decidable p] {e : validate.dcqcn.DcqcnRefusal}
    {m : Result (core.result.Result Bool validate.dcqcn.DcqcnRefusal)} {a : Bool}
    (h : (if p then m else ok (.Err e)) = ok (.Ok a)) : p ∧ m = ok (.Ok a) := by
  split at h
  · exact ⟨by assumption, h⟩
  · simp at h

set_option maxHeartbeats 1500000 in
/-- The accepted sender is admitted up to the later of the stop and its pending tick: a flow can
start after the stop. Its counts agree. -/
theorem sender_admitted_until (g : FlowGeneratorState) (d : DcqcnGenerator) (stop limit : U64) (act : Bool)
    (kind : g.kind = .Dcqcn d)
    (last : limit.val = max stop.val g.next_emission.departure_time_ns.val)
    (h : validate.dcqcn.sender pk tk g d stop packets ticks = ok (.Ok act)) :
    Admitted g d limit ∧
      (DcqcnHostSpec.pending (SourceProof.next g.next_emission) →
        act = true ∧ Token pk tk packets ticks g d) ∧ SourceProof.Counted g d.rate := by
  unfold validate.dcqcn.sender at h
  have cv := validate_refines d.controller.config
  by_cases cfgOk : validConfig (cfg d.controller.config) = true
  case neg =>
    rw [ite_eq_right cfgOk] at cv
    obtain ⟨e, he⟩ := cv
    simp [he] at h
  rw [ite_eq_left cfgOk] at cv
  rw [cv, bind_ok] at h
  obtain ⟨interval, h⟩ := refused h
  have hi := SourceProof.pos_of_ne _ interval
  obtain ⟨-, h⟩ := refused h
  obtain ⟨-, h⟩ := refused h
  obtain ⟨den, h⟩ := refused h
  obtain ⟨mirror, h⟩ := refused h
  simp only [bne_iff_ne, not_not] at den mirror
  have hd : d.rate.rate_denominator.val = 1 := by rw [den]; rfl
  cases ec : validate.dcqcn.controller_state d.controller with
  | vis | div => simp [ec] at h
  | ret r =>
  replace ec : validate.dcqcn.controller_state d.controller = ok r := ec
  cases r with
  | Err _ => simp [ec] at h
  | Ok u =>
  have hv := (controller_state_ok _ ec).2
  rw [ec, bind_ok] at h
  obtain ⟨bytes, h⟩ := refused h
  have hbytes : g.bytes_emitted.val ≤ d.rate.total_bytes.val := not_lt.mp bytes
  obtain ⟨sc, esc, vsc⟩ := SourceProof.scale_spec d.rate.rate_denominator
  obtain ⟨v, ev, vv⟩ := SourceProof.tick_spec d.controller.current_rate_bps d.rate.pacing_interval_ns
  obtain ⟨t, et, vt⟩ := remaining_eq g _ stop hi
  simp only [esc, ev, et, credit_room_eq, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  obtain ⟨fit, h⟩ := required h
  have room : DcqcnHostSpec.Room (SourceProof.next g.next_emission) d.rate.pacing_interval_ns.val
      limit.val d.rate.credit_quanta.val d.controller.config.maximum_rate_bps.val := by
    rw [DcqcnHostSpec.Room, last, ← vt, show (2^128 - 1 : ℕ) = U128.max by rw [U128.max_eq]; decide]
    exact of_decide_eq_true fit
  have window : DcqcnHostSpec.InWindow (SourceProof.next g.next_emission) limit.val :=
    fun _ => by rw [last]; exact le_max_right _ _
  obtain ⟨rem, er, vr, -⟩ := success
    (U64.sub_spec (x := d.rate.total_bytes) (y := g.bytes_emitted) hbytes)
  obtain ⟨live, alive⟩ : ∃ live, (if decide (SourceProof.status g.next_emission.status = SourceProof.status .Scheduled)
      then ok true else GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq g.next_emission.status .Blocked) =
        ok live := by
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, SourceProof.status_eq _ _⟩
  simp only [SourceProof.status_eq] at alive
  simp only [er, bind_ok, SourceProof.status_eq, alive] at h
  obtain ⟨ended, h⟩ := refused h
  simp only [bne_iff_ne, ne_eq, not_not] at ended
  cases left : validate.source.rate_remaining g d.rate with
  | div | vis => simp [left] at h
  | ret o =>
  replace left : validate.source.rate_remaining g d.rate = ok o := left
  cases o with
  | Err _ => simp [left] at h
  | Ok n =>
  simp only [left, bind_ok] at h
  have counted : SourceProof.Counted g d.rate := by
    refine ⟨⟨n, left⟩, ?_⟩
    have zero : rem = 0#u64 ↔ rem.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [e]; rfl)⟩
    have is : g.next_emission.status = .Finished ↔ rem = 0#u64 := by
      rw [← decide_eq_decide.mp ended]
      exact ⟨congrArg _, SourceProof.status_inj⟩
    rw [is, zero]; omega
  suffices pending : DcqcnHostSpec.pending (SourceProof.next g.next_emission) →
      SourceProof.status g.next_emission.status =
        DcqcnHostSpec.predict (pace d.rate) d.controller.current_rate_bps.val (SourceProof.sender g d.rate) ∧
      act = true ∧ Token pk tk packets ticks g d from
    ⟨⟨kind, cfgOk, hv, hd, mirror, hbytes, fun hp => (pending hp).1, hi, window, room⟩,
      fun hp => (pending hp).2, counted⟩
  intro hp
  have active := (pending_status g).mp hp
  obtain ⟨ha, hn, hf⟩ := pending_test _ active
  simp only [SourceProof.status_eq] at ha
  cases Result.ok_injective (alive.symm.trans ha)
  simp only [SourceProof.ne_status, ↓reduceIte] at h
  cases ep : pk.call packets g.next_emission.payload with
  | div | vis => simp [ep] at h
  | ret o =>
  replace ep : pk.call packets g.next_emission.payload = ok o := ep
  cases o with
  | none => simp [ep] at h
  | some p =>
  simp only [ep, bind_ok, lift, SourceProof.ne_flow, SourceProof.plain_data_eq] at h
  obtain ⟨marked, h⟩ := refused h
  obtain ⟨flow, h⟩ := refused h
  obtain ⟨data, h⟩ := required h
  obtain ⟨size, h⟩ := refused h
  simp only [decide_eq_true_eq, not_not, bne_iff_ne] at flow size
  obtain ⟨oc, eoc, vc⟩ := SourceProof.cost_spec
    (core.cmp.impls.OrdU64.min d.rate.packet_size_bytes rem) sc
  cases oc with
  | none => simp [eoc] at h
  | some cost =>
  have minval := core.cmp.impls.OrdU64.min_val d.rate.packet_size_bytes rem
  simp only [minval, vr, vsc, hd, one_mul] at vc
  have bound : d.rate.credit_quanta.val + v.val ≤ U128.max := by
    have upper : d.controller.current_rate_bps.val ≤ d.controller.config.maximum_rate_bps.val :=
      valid_rate hv
    rw [vv, U128.max_eq]
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ upper) _) ?_
    simp only [DcqcnHostSpec.Room, DcqcnHostSpec.future, hp, window hp, and_self, ↓reduceIte,
      Nat.succ_mul] at room
    omega
  have add := U128.checked_add_bv_spec d.rate.credit_quanta v
  cases eadd : U128.checked_add d.rate.credit_quanta v with
  | none => rw [eadd] at add; simp only at add; omega
  | some sum =>
  rw [eadd] at add
  have choose : (if decide (sum ≥ cost) then ok GeneratorStatus.Scheduled else ok .Blocked) =
      ok (if sum ≥ cost then GeneratorStatus.Scheduled else .Blocked) := by
    by_cases gte : sum ≥ cost <;> simp [gte]
  simp only [eoc, bind_ok, eadd, choose] at h
  obtain ⟨pred, h⟩ := refused h
  obtain ⟨lt, h⟩ := refused h
  simp only [decide_eq_true_eq, not_not] at pred
  have ge : d.rate.first_pacing_time_ns.val ≤ g.next_emission.departure_time_ns.val := not_lt.mp lt
  obtain ⟨diff, ediff, vdiff, -⟩ := success
    (U64.sub_spec (x := g.next_emission.departure_time_ns) (y := d.rate.first_pacing_time_ns) ge)
  obtain ⟨m, em, vm⟩ := success (U64.rem_spec diff (y := d.rate.pacing_interval_ns) (by omega))
  simp only [ediff, em, bind_ok] at h
  obtain ⟨modulo, h⟩ := refused h
  cases etimer : tk.call ticks (p.id, g.next_emission.departure_time_ns) with
  | div | vis => simp [etimer] at h
  | ret n =>
  replace etimer : tk.call ticks (p.id, g.next_emission.departure_time_ns) = ok n := etimer
  simp only [etimer, bind_ok] at h
  obtain ⟨count, h⟩ := refused h
  simp only [bne_iff_ne, not_not] at count modulo
  refine ⟨?_, by simpa using h.symm, p, ep, flow, (SourceProof.isData_iff _).mp data,
    by simpa using marked, by rw [size, minval, vr], by rw [etimer, count],
    diff.val / d.rate.pacing_interval_ns.val, ?_⟩
  · rw [pred, predict_eq _ hd]
    have eq : sum.val = d.rate.credit_quanta.val +
        d.controller.current_rate_bps.val * d.rate.pacing_interval_ns.val := add.2.1.trans (by rw [vv])
    simp only [ge_iff_le, UScalar.le_equiv, eq, vc]
    split <;> rfl
  · have decomposition := Nat.div_add_mod diff.val d.rate.pacing_interval_ns.val
    rw [← vm, modulo, show (0#u64).val = 0 from rfl, Nat.mul_comm] at decomposition
    omega

private theorem last_tick (stop : U64) (g : FlowGeneratorState) :
    ∃ limit : U64, limit.val = max stop.val g.next_emission.departure_time_ns.val := by
  rcases le_total stop.val g.next_emission.departure_time_ns.val with le | le
  · exact ⟨_, (max_eq_right le).symm⟩
  · exact ⟨_, (max_eq_left le).symm⟩

/-- An admitted DCQCN sender has counts that agree. -/
theorem sender_counted {g : FlowGeneratorState} {d : DcqcnGenerator} {stop : U64} {act : Bool} (kind : g.kind = .Dcqcn d)
    (h : validate.dcqcn.sender pk tk g d stop packets ticks = ok (.Ok act)) : SourceProof.Counted g d.rate :=
  (sender_admitted_until pk tk packets ticks g d stop _ act kind (last_tick stop g).choose_spec h).2.2

theorem sender_admitted (g : FlowGeneratorState) (d : DcqcnGenerator) (stop : U64) (act : Bool)
    (kind : g.kind = .Dcqcn d)
    (window : DcqcnHostSpec.InWindow (SourceProof.next g.next_emission) stop.val)
    (h : validate.dcqcn.sender pk tk g d stop packets ticks = ok (.Ok act)) :
    Admitted g d stop ∧
      (DcqcnHostSpec.pending (SourceProof.next g.next_emission) →
        act = true ∧ Token pk tk packets ticks g d) := by
  obtain ⟨limit, last⟩ := last_tick stop g
  obtain ⟨admitted, token, -⟩ := sender_admitted_until pk tk packets ticks g d stop limit act kind last h
  exact ⟨{ admitted with window, room := (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (future_mono _ _ (last ▸ le_max_left _ _))) _).trans admitted.room }, token⟩

end DcqcnProof
