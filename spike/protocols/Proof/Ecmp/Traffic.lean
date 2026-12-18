import Proof.Ecmp.Words

namespace EcmpProof

open Aeneas Aeneas.Std Result Protocols RustEcmp RustEcmp.scenario.compile
open LeanGuard.Days MechanismEventLog.EcmpLog

def term : Termination → TerminationInputs
  | .Bytes n => .bytes n.val
  | .DurationNs n => .durationNs n.val

def roce (r : RoceTrafficKey) : TrafficKindInputs :=
  match r.control with
  | .Dcqcn d => .roceDcqcn (dcqcn d) r.retransmit_timeout_ns.val r.ack_every_packets.val
      r.nack_interval_ns.val r.duplicate_ack.toNat r.ack_size_bytes.val r.window_bytes.val
      r.variable_window.toNat
  | .LineRate p => .roceLineRate p.val r.retransmit_timeout_ns.val r.ack_every_packets.val
      r.nack_interval_ns.val r.duplicate_ack.toNat r.ack_size_bytes.val r.window_bytes.val
      r.variable_window.toNat

def kind (keys : Slice RoceTrafficKey) : TrafficKind → Option TrafficKindInputs
  | .Constant => some .constant
  | .Tcp .Reno => some .tcpReno
  | .Tcp .Cubic => some .tcpCubic
  | .Dcqcn d => some (.dcqcn (dcqcn d))
  | .Roce i => keys.val[i.val]?.map roce

def traffic (t : TrafficKey) (k : TrafficKindInputs) : TrafficInputs :=
  ⟨t.initial_delay_ns.val, t.interval_ns.val, t.packet_size_bytes.val, term t.termination, k⟩

theorem roce_key_refines (keys : Slice RoceTrafficKey) (i : U64) (r : RoceTrafficKey)
    (h : keys.val[i.val]? = some r) :
    roce_key keys i = ok r := by
  have hi : i.val < keys.val.length := List.getElem?_eq_some_iff.mp h |>.choose
  have bound := hi.trans_le keys.length_ineq
  have hc := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize i (by
    rw [Usize.max, Usize.numBits] at bound
    omega)
  simp only [roce_key, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok,
    core.result.Result.expect, Slice.index_usize]
  simp [hc, h]

private theorem widen8 (x : U8) :
    (core.convert.num.FromU64U8.from x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 x (by decide)

private theorem bool_val (x : Bool) :
    (core.convert.num.FromU64Bool.from x).val = x.toNat := by
  cases x <;> rfl

set_option maxHeartbeats 1400000 in
theorem traffic_refines (s : U64) (t : TrafficKey) (keys : Slice RoceTrafficKey)
    (k : TrafficKindInputs) (hk : kind keys t.kind = some k) :
    ∃ z, mix_traffic_seed s t keys = ok z ∧
      z.val = mixTrafficSeed s.val (traffic t k) := by
  rcases t with ⟨delay, interval, size, termination, ty⟩
  cases ty
  case' Constant => simp [kind] at hk; subst k
  case' Tcp a => cases a <;> simp [kind] at hk <;> subst k
  case' Dcqcn d =>
    simp [kind] at hk
    subst k
    obtain ⟨a, ha, va⟩ := seed_words_refines d
  case' Roce i =>
    simp only [kind] at hk
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hk
    have hkey := roce_key_refines keys i r hr
    cases hctrl : r.control
    case' Dcqcn d =>
      obtain ⟨a, ha, va⟩ := seed_words_refines d
  all_goals
    cases termination <;>
      simp only [mix_traffic_seed, lift, bind_ok, run_mix, *, loop0, loop1, loop2,
        loop3, loop4, loop5, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
        Aeneas.Std.Array.make_val, bne_iff_ne, ne_eq, UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  all_goals
    first | refine ⟨_, rfl, ?_⟩ | (split <;> refine ⟨_, rfl, ?_⟩)
  all_goals
    simp only [fold_refines, word_val, UScalar.val_xor, List.map_cons, List.map_nil,
      bool_val, widen8, mixTrafficSeed, traffic, term, roce, bne_iff_ne, ne_eq, *]
  all_goals rfl

end EcmpProof
