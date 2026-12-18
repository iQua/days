import Proof.Words
import Proof.Time.Funs
import DaysExecutor.Image
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay

namespace TimeProof

open Aeneas Aeneas.Std Result RustTime.time RustTime.image DaysExecutor

/-- The outer success excludes failure or divergence, even for a Rust error.
    The order of checks distinguishes serialization from arrival overflow. -/
def Refines (run : Result (core.result.Result U64 TimeError)) (rate serial total : Nat) : Prop :=
  if rate = 0 then run = ok (.Err .ZeroRate)
  else if U64.max < serial then run = ok (.Err .SerializationOverflow)
  else if U64.max < total then run = ok (.Err .ArrivalOverflow)
  else ∃ t, run = ok (.Ok t) ∧ t.val = total

def link (l : RustTime.image.LinkDescriptor) : DaysExecutor.LinkDescriptor :=
  ⟨l.id.val, l.source.val, l.target.val, l.rate_bps.val, l.propagation_ns.val⟩

private theorem bits_val : BITS_PER_BYTE.val = 8 := by
  unfold BITS_PER_BYTE
  rfl

private theorem nanos_val : NANOS_PER_SECOND.val = 1000000000 := by
  unfold NANOS_PER_SECOND
  rfl

theorem serialization_time_ns_refines (bytes rate : U64) :
    let serial := serializationTimeNs bytes.val rate.val
    Refines (serialization_time_ns bytes rate) rate.val serial serial := by
  let widen := core.convert.num.FromU128U64.from
  have widen_val (x : U64) : (widen x).val = x.val :=
    core.convert.num.FromU128U64.from_val_eq x
  dsimp only [Refines]
  unfold serialization_time_ns
  simp only [UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  by_cases hr : rate.val = 0
  · simp only [hr, ite_true]
  simp only [ite_eq_right hr]
  have hbytes := U64.le_max bytes
  obtain ⟨bits, hbits, bits_eq⟩ := Protocols.success (U128.mul_spec (x := widen bytes)
    (y := BITS_PER_BYTE) (by rw [bits_val, widen_val, U128.max_eq]; omega))
  rw [bits_val, widen_val, Nat.mul_comm] at bits_eq
  obtain ⟨n, hn, n_eq⟩ := Protocols.success (U128.mul_spec (x := bits)
    (y := NANOS_PER_SECOND) (by rw [nanos_val, U128.max_eq]; omega))
  rw [nanos_val, bits_eq] at n_eq
  obtain ⟨q, hq, q_eq⟩ := Protocols.success (U128.div_spec n (y := widen rate)
    (by rw [widen_val]; exact hr))
  obtain ⟨b, hb, b_eq⟩ := Protocols.success (core.num.U128.is_multiple_of.spec n (widen rate))
  let extra := core.convert.num.FromU128Bool.from (¬ b)
  have extra_eq : extra.val = if n.val % (widen rate).val = 0 then 0 else 1 := by
    unfold extra
    simp only [← b_eq]
    cases b <;> rfl
  have quotient_le := Nat.div_le_self n.val (widen rate).val
  obtain ⟨t, ht, t_eq⟩ := Protocols.success (U128.add_spec (x := q) (y := extra) (by
    rw [U128.max_eq, extra_eq, q_eq]
    split <;> omega))
  rw [q_eq, extra_eq, n_eq, widen_val] at t_eq
  change t.val = serializationTimeNs bytes.val rate.val at t_eq
  simp +zetaDelta only [lift, bind_ok, hbits, hn, hq, hb, ht,
    RustTime.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, gt_iff_lt, UScalar.lt_equiv]
  rw [show (18446744073709551615#u128).val = U64.max by rw [U64.max_eq]; rfl, t_eq]
  split
  · simp only [bind_ok, core.result.Result.map_err,
      serialization_time_ns.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorTimeError.call_once]
    simp only [bind_tc_ok]
  · rename_i h
    refine ⟨UScalar.cast .U64 t, by simp only [bind_ok, core.result.Result.map_err_ok], ?_⟩
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, t_eq, Nat.mod_eq_of_lt (by
      rw [U64.max_eq] at h
      omega)]

theorem link_arrival_time_ns_refines (start bytes rate propagation : U64) :
    let serial := serializationTimeNs bytes.val rate.val
    Refines (link_arrival_time_ns start bytes rate propagation)
      rate.val serial (start.val + serial + propagation.val) := by
  have hs := serialization_time_ns_refines bytes rate
  dsimp only [Refines] at hs ⊢
  unfold link_arrival_time_ns
  by_cases hr : rate.val = 0
  · rw [ite_eq_left hr] at hs ⊢
    simp only [hs, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp only [bind_tc_ok]
  rw [ite_eq_right hr] at hs ⊢
  by_cases ho : U64.max < serializationTimeNs bytes.val rate.val
  · rw [ite_eq_left ho] at hs ⊢
    simp only [hs, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp only [bind_tc_ok]
  simp only [ite_eq_right ho] at hs ⊢
  obtain ⟨serial, hserial, hval⟩ := hs
  simp only [hserial, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift]
  have hd := U64.checked_add_bv_spec start serial
  cases h : U64.checked_add start serial with
  | none =>
    rw [h] at hd
    rw [ite_eq_left (by omega)]
    simp only [RustTime.core.option.Option.and_then, bind_ok, core.option.Option.ok_or]
  | some departure =>
    rw [h] at hd
    have ha := U64.checked_add_bv_spec departure propagation
    simp only [RustTime.core.option.Option.and_then,
      link_arrival_time_ns.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once, bind_ok]
    cases h' : U64.checked_add departure propagation with
    | none =>
      rw [h'] at ha
      rw [ite_eq_left (by omega)]
      rfl
    | some arrival =>
      rw [h'] at ha
      rw [ite_eq_right (by omega)]
      exact ⟨arrival, rfl, by omega⟩

theorem delay_ns_refines (l : RustTime.image.LinkDescriptor) (bytes : U64) :
    Refines (l.delay_ns bytes) (link l).rateBps
      (serializationTimeNs bytes.val (link l).rateBps) (linkDelayNs (link l) bytes.val) := by
  simpa only [RustTime.image.LinkDescriptor.delay_ns, show (0#u64).val = 0 from rfl,
    Nat.zero_add, linkDelayNs, link] using
    link_arrival_time_ns_refines 0#u64 bytes l.rate_bps l.propagation_ns

theorem arrival_time_ns_refines (l : RustTime.image.LinkDescriptor) (start bytes : U64) :
    Refines (l.arrival_time_ns start bytes) (link l).rateBps
      (serializationTimeNs bytes.val (link l).rateBps)
      (linkArrivalTimeNs (link l) start.val bytes.val) := by
  simpa only [RustTime.image.LinkDescriptor.arrival_time_ns, linkArrivalTimeNs, linkDelayNs,
    link, Nat.add_assoc] using link_arrival_time_ns_refines start bytes l.rate_bps l.propagation_ns

open LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open private LeanGuard.Days.LinkReplay.transmit from LeanGuard.Days.LinkReplay

/-- Scalar computes departure by subtracting propagation from the checked arrival.
    The subtraction call is inline. Here it uses Aeneas' checked subtraction. -/
theorem departure_refines (l : RustTime.image.LinkDescriptor) (start bytes arrival : U64)
    (run : l.arrival_time_ns start bytes = ok (.Ok arrival)) :
    ∃ departure, U64.checked_sub arrival l.propagation_ns = some departure ∧
      departure.val = start.val + serializationTimeNs bytes.val l.rate_bps.val ∧
      arrival.val = departure.val + l.propagation_ns.val := by
  have h := arrival_time_ns_refines l start bytes
  simp only [Refines, run, linkArrivalTimeNs, linkDelayNs, link] at h
  split_ifs at h <;> simp at h
  have hs := U64.checked_sub_bv_spec arrival l.propagation_ns
  cases hd : U64.checked_sub arrival l.propagation_ns with
  | none =>
    rw [hd] at hs
    omega
  | some departure =>
    rw [hd] at hs
    exact ⟨departure, rfl, by omega, by omega⟩

/-- On successful transmission, both times in the real replay event pair agree
    with the checked Rust arrival and the scalar departure calculation. -/
theorem transmit_refines (l : RustTime.image.LinkDescriptor) (start bytes arrival : U64)
    (net : Network) (cs : Channels) (q : Queue) (physical : RunLink)
    (p : LeanGuard.Shared.Witness.Packet) (hop seq line : Nat)
    (events : List LeanGuard.Shared.Witness.Event)
    (rate : physical.rate = l.rate_bps.val) (delay : physical.delay = l.propagation_ns.val)
    (size : p.bytes = bytes.val)
    (run : l.arrival_time_ns start bytes = ok (.Ok arrival))
    (replay : LeanGuard.Days.LinkReplay.transmit net cs q physical p hop start.val seq line =
      .ok events) :
    ∃ departure target, U64.checked_sub arrival l.propagation_ns = some departure ∧
      events = [
        ⟨⟨departure.val, 1, physical.source, seq⟩, "tx_complete", physical.source, p.payload, some hop⟩,
        ⟨⟨arrival.val, 0, physical.source, seq + 1⟩, "remote_arrival", target, p.payload, some hop⟩] := by
  obtain ⟨departure, hdep, due, remote⟩ := departure_refines l start bytes arrival run
  simp only [LeanGuard.Days.LinkReplay.transmit, Bind.bind, Except.bind, Pure.pure, Except.pure,
    size, rate, delay, ← due, ← remote] at replay
  repeat' first | contradiction | split at replay
  all_goals
    have eq := (Except.ok.inj replay).symm
    exact ⟨departure, _, hdep, eq⟩

end TimeProof
