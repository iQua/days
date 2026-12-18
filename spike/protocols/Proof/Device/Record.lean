import Proof.Device.Funs
import Proof.Ecn.Row
import Proof.Ecn.Mix
import Proof.Ecn.Policy

namespace DeviceProof
open Aeneas Aeneas.Std Result RustDevice LeanGuard.Days Semantics EcnProof
open RustDevice.device_scheduler

def policy (p : model.EcnRampPolicy) : RustEcn.model.EcnRampPolicy :=
  ⟨p.capacity_bytes, p.kmin_bytes, p.kmax_bytes, p.pmax_numerator, p.pmax_denominator⟩

theorem same_span (p : model.EcnRampPolicy) :
    ecn_ramp.ecn_ramp_span p = RustEcn.ecn_ramp.ecn_ramp_span (policy p) := by
  rfl

theorem same_key (s n q : U64) :
    ecn_ramp.ecn_queue_key s n q = RustEcn.ecn_ramp.ecn_queue_key s n q := by
  simp only [ecn_ramp.ecn_queue_key, RustEcn.ecn_ramp.ecn_queue_key,
    ecn_ramp.ECN_RAMP_DOMAIN, RustEcn.ecn_ramp.ECN_RAMP_DOMAIN]
  rfl

private theorem write (a : Aeneas.Std.Array U64 4#usize) (i : Usize) (x : U64)
    (h : i.val < 4) : a.update i x = ok (a.set i x) := by
  obtain ⟨v, hv, eq⟩ := Protocols.success (a.update_spec i x (by simpa using h))
  exact eq ▸ hv

private theorem second (a : Aeneas.Std.Array U64 4#usize) :
    ∃ v, a.index_mut_usize 1#usize = ok (v, a.set 1#usize) := by
  obtain ⟨⟨v, b⟩, hv, _, eq⟩ := Protocols.success (a.index_mut_usize_spec 1#usize (by simp))
  exact ⟨v, eq ▸ hv⟩

theorem record_ok (p : model.EcnRampPolicy) (seed node width key : U64)
    (hw : ecn_ramp.ecn_ramp_span p = ok (some width))
    (hk : ecn_ramp.ecn_queue_key seed node 0#u64 = ok key) :
    ∃ a, ecn_record p seed node = ok (.Ok a) ∧
      a.val = [p.kmax_bytes, p.pmax_numerator, width, key] := by
  let a := (Aeneas.Std.Array.repeat 4#usize 0#u64).set 0#usize p.kmax_bytes
  obtain ⟨v, secondWord⟩ := second a
  rw [ecn_record, AQM_RECORD_KMAX, AQM_RECORD_PMAX_NUMERATOR, write _ _ _ (by simp), bind_ok,
    secondWord, bind_ok]
  simp only [AQM_RECORD_SPAN, AQM_RECORD_QUEUE_KEY, hw, hk, bind_ok,
    core.option.Option.ok_or_else, core.result.Result.Insts.CoreOpsTry.branch]
  change ∃ z, (do
    let b ← (a.set 1#usize p.pmax_numerator).update 2#usize width
    let c ← b.update 3#usize key
    ok (core.result.Result.Ok c : core.result.Result _ String)) = ok (.Ok z) ∧ _
  rw [write _ _ _ (by simp), bind_ok, write _ _ _ (by simp), bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp [a, Aeneas.Std.Array.set_val_eq, Aeneas.Std.Array.repeat_val]

private theorem byte_list (a : ByteArray) : a.toList = a.data.toList := by
  suffices ∀ i r, ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i
    from by simpa [ByteArray.toList] using this 0 []
  intro i r
  induction i, r using ByteArray.toList.loop.induct a with
  | case1 i r h ih =>
    have hi : i < a.data.toList.length := by simpa
    rw [ByteArray.toList.loop, ite_eq_left h, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.drop_eq_getElem_cons hi]
    simp [ByteArray.get!, h]
  | case2 i r h =>
    rw [ByteArray.toList.loop, ite_eq_right h, List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt h),
      List.append_nil]

/-- UTF-8 cloning is exact for every string in the Aeneas representation. -/
theorem to_owned_literal (s : String) (h : s.toByteArray.size ≤ U32.max) :
    Str.Insts.AllocBorrowToOwnedString.to_owned (toStr s h) = ok s := by
  simp only [Str.Insts.AllocBorrowToOwnedString.to_owned, toStr, Slice.from_val, List.map_map,
    Function.comp_def, UScalar.val, BitVec.toNat, UInt8.ofNat_toNat, byte_list]
  simp [String.fromUTF8?, s.isValidUTF8]

theorem record_error (p : model.EcnRampPolicy) (seed node : U64)
    (hw : ecn_ramp.ecn_ramp_span p = ok none) :
    ecn_record p seed node = ok (.Err "device ECN ramp span exceeds u64") := by
  let a := (Aeneas.Std.Array.repeat 4#usize 0#u64).set 0#usize p.kmax_bytes
  obtain ⟨v, secondWord⟩ := second a
  rw [ecn_record, AQM_RECORD_KMAX, AQM_RECORD_PMAX_NUMERATOR, write _ _ _ (by simp), bind_ok,
    secondWord, bind_ok]
  simp only [hw, bind_ok, core.option.Option.ok_or_else, core.result.Result.Insts.CoreOpsTry.branch,
    ecn_record.closure.Insts.CoreOpsFunctionFnOnceTupleString.call_once, to_owned_literal,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok]
  rfl

theorem ecn_words (p : model.EcnRampPolicy) (seed node : U64) :
    let c := cfg (policy p)
    if span c ≤ SplitMix.maxU64 then
      ∃ a, ecn_record p seed node = ok (.Ok a) ∧
        a.val.map UScalar.val = [c.kmaxBytes, c.pmaxNumerator, span c, Aqm.queueKey seed.val node.val 0]
    else ecn_record p seed node = ok (.Err "device ECN ramp span exceeds u64") := by
  have h := span_refines (policy p)
  rw [← same_span] at h
  split at h
  next good =>
    obtain ⟨width, hw, vw⟩ := h
    obtain ⟨key, hk, vk⟩ := key_refines seed node 0#u64
    rw [← same_key] at hk
    obtain ⟨a, recd, values⟩ := record_ok p seed node width key hw hk
    dsimp only
    rw [ite_eq_left good]
    refine ⟨a, recd, ?_⟩
    rw [values]
    simp only [List.map_cons, List.map_nil, vw, vk]
    rfl
  next over =>
    dsimp only
    rw [ite_eq_right over]
    exact record_error _ _ _ h

/-- Decision using the two static node fields and the four words in the
    shared host record. This is a specification of the record contents. -/
def decideWords (capacity kmin : Nat) (words : List Nat) (data : Bool)
    (q n payload : Nat) : Aqm.Action :=
  match words with
  | [kmax, numerator, range, key] =>
    let depth := q + n
    if !Aqm.queueByteSumRepresentable q n then .drop
    else if capacity < depth then .drop
    else if !data || depth < kmin then .enqueue
    else if kmax ≤ depth then .mark
    else if (Aqm.draw key payload * range) / SplitMix.modulus < numerator * (depth - kmin)
      then .mark else .enqueue
  | _ => .drop

/-- Every representable record is sufficient to reconstruct the actual
    Scalar decision at queue zero. This includes malformed policies whose
    span fits but which the independent policy validator would reject. -/
theorem record_sufficient (p : model.EcnRampPolicy) (seed node : U64)
    (fit : span (cfg (policy p)) ≤ SplitMix.maxU64) :
    ∃ a, ecn_record p seed node = ok (.Ok a) ∧
      ∀ (q : U64) (pkt : RustEcn.image.PacketDescriptor) (payload : U64),
        RustEcn.scalar.ecn_ramp_action (policy p) q pkt seed node 0#u64 payload =
          ok (admission (decideWords p.capacity_bytes.val p.kmin_bytes.val
            (a.val.map UScalar.val) (data pkt.kind) q.val pkt.size_bytes.val payload.val)) := by
  have h := ecn_words p seed node
  dsimp only at h
  rw [ite_eq_left fit] at h
  obtain ⟨a, recd, values⟩ := h
  refine ⟨a, recd, fun q pkt payload => ?_⟩
  rw [values]
  obtain ⟨u, _, uv⟩ := callback_refines seed node 0#u64 payload
  apply scalar_refines
  intro _
  rw [← uv]
  exact Protocols.mul_fits (by rw [U64.max_eq]; exact U64.le_max u) (by rw [U64.max_eq]; exact fit)

end DeviceProof
