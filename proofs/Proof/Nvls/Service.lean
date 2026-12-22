import Proof.Nvls.Admission
import Batteries.Tactic.OpenPrivate

/-!
An image records end-to-end delays, not the original packet size.
The last C4 serialization of the largest transfer bounds the possible
packet sizes. Its least representative gives the same delays for all
smaller transfers. The final check still tests every observed pair,
since some delays have no packet size at the specified rate.
-/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec
open private NvlsProof.wide64 NvlsProof.wide_product NvlsProof.narrow NvlsProof.ceil_eq
  from Proof.Nvls.Admission

/-- The importer receives the sum of the two propagation delays. -/
def serviceNs (rate prop packet bytes : Nat) : Nat :=
  prop + serialize rate bytes + serialize rate (min bytes packet)

private theorem serial_mono {rate x y : Nat} (hr : 0 < rate) (le : x ≤ y) :
    serialize rate x ≤ serialize rate y := by
  exact (ceilDiv_le hr).mpr ((Nat.mul_le_mul_left 8000000000 le).trans (ceilDiv_cover _ hr))

private theorem serial_min {rate : Nat} (hr : 0 < rate) (x y : Nat) :
    serialize rate (min x y) = min (serialize rate x) (serialize rate y) := by
  rcases Nat.le_total x y with h | h
  · rw [Nat.min_eq_left h,Nat.min_eq_left (serial_mono hr h)]
  · rw [Nat.min_eq_right h,Nat.min_eq_right (serial_mono hr h)]

/-- Smallest positive number of bytes requiring at least t ns. -/
def firstPacket (rate t : Nat) := (t-1) * rate / 8000000000 + 1

theorem firstPacket_le {rate t x : Nat} (hr : 0 < rate) (ht : 0 < t) :
    firstPacket rate t ≤ x ↔ t ≤ serialize rate x := by
  rw [firstPacket,Nat.add_one_le_iff,Nat.div_lt_iff_lt_mul (by decide : 0 < 8000000000),
    Nat.mul_comm x,← lt_ceilDiv hr,serialize]
  omega

theorem same_time {rate x : Nat} (hr : 0 < rate) (hx : 0 < x) :
    let packet := firstPacket rate (serialize rate x)
    packet ≤ x ∧ serialize rate packet = serialize rate x := by
  have pos : 0 < serialize rate x := ceilDiv_pos (Nat.mul_pos (by decide) hx) hr
  have le := (firstPacket_le hr pos (x := x)).mpr (Nat.le_refl _)
  exact ⟨le,Nat.le_antisymm (serial_mono hr le) ((firstPacket_le hr pos).mp (Nat.le_refl _))⟩

theorem mtu_smaller {rate bytes mtu : Nat} (hr : 0 < rate) (hb : 0 < bytes)
    (hm : 0 < mtu) (prop : Nat) :
    let packet := firstPacket rate (serialize rate (min bytes mtu))
    0 < packet ∧ packet ≤ bytes ∧ ∀ b ≤ bytes,
      serviceNs rate prop packet b = serviceNs rate prop mtu b := by
  obtain ⟨small,eq⟩ := same_time hr (Nat.lt_min.mpr ⟨hb,hm⟩)
  refine ⟨Nat.succ_pos _,small.trans (Nat.min_le_left _ _),fun b le => ?_⟩
  dsimp only [serviceNs]
  rw [serial_min hr,eq,← serial_min hr,← Nat.min_assoc,Nat.min_eq_left le]

private theorem wire_bound (bytes rate : U64) : serialize rate.val bytes.val < 2^97 := by
  have size : bytes.val < 2^64 := by scalar_tac
  have := ceilDiv_bound (8000000000 * bytes.val) rate.val
  unfold serialize
  omega

theorem wire_ns_refines (bytes rate : U64) (hr : 0 < rate.val) :
    ∃ ns, validate.nvls.wire_ns bytes rate = ok ns ∧ ns.val = serialize rate.val bytes.val := by
  obtain ⟨bits,hb,bv⟩ := NvlsProof.wide_product (UScalar.cast .U128 bytes) 8000000000#u128
    (by rw [NvlsProof.wide64];scalar_tac) (by decide)
  rw [NvlsProof.wide64,show (8000000000#u128).val = 8000000000 from rfl,Nat.mul_comm] at bv
  obtain ⟨ns,hn,nv⟩ := success (core.num.U128.div_ceil.spec bits (UScalar.cast .U128 rate)
    (by rw [NvlsProof.wide64];omega))
  rw [NvlsProof.wide64,NvlsProof.ceil_eq,bv] at nv
  exact ⟨ns,by simp only [validate.nvls.wire_ns,lift,bind_ok,hb,hn],nv⟩

private theorem add_work (bytes rate prop : U64) (hr : 0 < rate.val) :
    ∃ wire work, validate.nvls.wire_ns bytes rate = ok wire ∧
      UScalar.cast .U128 prop + wire = ok work ∧
      work.val = prop.val + serialize rate.val bytes.val := by
  obtain ⟨wire,hw,wv⟩ := wire_ns_refines bytes rate hr
  have bound := wire_bound bytes rate
  have wide : prop.val < 2^64 := by scalar_tac
  obtain ⟨work,ha,av⟩ := success (U128.add_spec (x := UScalar.cast .U128 prop) (y := wire)
    (by rw [NvlsProof.wide64,U128.max_eq];omega))
  exact ⟨wire,work,hw,ha,by rw [av,NvlsProof.wide64,wv]⟩

/-- A short delay cannot include any forwarding. A long delay might
require a packet bigger than the entire transfer. -/
theorem mtu_refines (bytes rate prop delay : U64) (hr : 0 < rate.val) :
    let work := prop.val + serialize rate.val bytes.val
    let packet := firstPacket rate.val (delay.val - work)
    ∃ out, validate.nvls.mtu bytes rate prop delay = ok out ∧
      out.map (·.val) = if work < delay.val ∧ packet ≤ bytes.val then some packet else none := by
  obtain ⟨wire,work,hw,ha,wv⟩ := add_work bytes rate prop hr
  have early : UScalar.cast .U128 delay ≤ work ↔ delay.val ≤ work.val := by
    rw [UScalar.le_equiv,NvlsProof.wide64]
  dsimp only
  simp only [validate.nvls.mtu,lift,bind_ok,hw,ha,early,← wv]
  by_cases short : delay.val ≤ work.val
  · exact ⟨none,by rw [ite_eq_left short],by rw [ite_eq_right (by omega)]; rfl⟩
  obtain ⟨extra,he,ev,_⟩ := success (U128.sub_spec (x := UScalar.cast .U128 delay) (y := work)
    (by rw [NvlsProof.wide64];omega))
  rw [NvlsProof.wide64] at ev
  obtain ⟨prior,hp,pv,_⟩ := success (U128.sub_spec (x := extra) (y := 1#u128)
    (by change 1 ≤ extra.val;omega))
  change prior.val = extra.val - 1 at pv
  have bound : delay.val < 2^64 := by scalar_tac
  obtain ⟨scaled,hs,sv⟩ := NvlsProof.wide_product prior (UScalar.cast .U128 rate)
    (by omega) (by rw [NvlsProof.wide64];scalar_tac)
  obtain ⟨q,hq,qv⟩ := success (U128.div_spec scaled (y := 8000000000#u128) (by decide))
  change q.val = scaled.val / 8000000000 at qv
  have limit : scaled.val < 2^128 := by scalar_tac
  obtain ⟨packet,hb,bv⟩ := success (U128.add_spec (x := q) (y := 1#u128)
    (by rw [U128.max_eq,show (1#u128).val = 1 from rfl];omega))
  rw [show (1#u128).val = 1 from rfl,qv,sv,pv,ev,NvlsProof.wide64] at bv
  change packet.val = firstPacket rate.val (delay.val - work.val) at bv
  have large : packet > UScalar.cast .U128 bytes ↔ bytes.val < packet.val := by
    change (UScalar.cast .U128 bytes).val < packet.val ↔ _
    rw [NvlsProof.wide64]
  simp only [short,↓reduceIte,he,hp,hs,hq,hb,bind_ok,large,← bv]
  by_cases tooBig : bytes.val < packet.val
  · exact ⟨none,by rw [ite_eq_left tooBig],by rw [ite_eq_right (by omega)]; rfl⟩
  have word : bytes.val < 2^64 := by scalar_tac
  refine ⟨some (UScalar.cast .U64 packet),by rw [ite_eq_right tooBig],?_⟩
  rw [ite_eq_left (by omega),Option.map_some,NvlsProof.narrow packet (by omega)]

theorem transfer_refines (bytes rate prop packet delay : U64) (hr : 0 < rate.val) :
    validate.nvls.transfer bytes rate prop packet delay =
      ok (decide (serviceNs rate.val prop.val packet.val bytes.val = delay.val)) := by
  obtain ⟨wire,work,hw,ha,wv⟩ := add_work bytes rate prop hr
  let size := core.cmp.impls.OrdU64.min bytes packet
  obtain ⟨tail,ht,tv⟩ := wire_ns_refines size rate hr
  have base := wire_bound bytes rate
  have last := wire_bound size rate
  have wide : prop.val < 2^64 := by scalar_tac
  obtain ⟨sum,hs,sv⟩ := success (U128.add_spec (x := work) (y := tail)
    (by rw [U128.max_eq];omega))
  have eq : sum = UScalar.cast .U128 delay ↔
      serviceNs rate.val prop.val packet.val bytes.val = delay.val := by
    rw [UScalar.eq_equiv,NvlsProof.wide64,sv,wv,tv,serviceNs]
    unfold size
    rw [core.cmp.impls.OrdU64.min_val]
  unfold size at ht
  simp only [validate.nvls.transfer,lift,hw,ha,ht,hs,bind_ok,eq]

/-- Take the greatest observed byte count, as in the importer's ordered
map. Validation passes precisely when a single positive packet size
reproduces the service for the full set of observations. -/
theorem mtu_complete (bytes rate prop delay : U64) (hr : 0 < rate.val)
    (hb : 0 < bytes.val) (observed : U64 → U64 → Prop) (hit : observed bytes delay)
    (big : ∀ b d, observed b d → b.val ≤ bytes.val) :
    (∃ packet, validate.nvls.mtu bytes rate prop delay = ok (some packet) ∧
      ∀ b d, observed b d → validate.nvls.transfer b rate prop packet d = ok true) ↔
    ∃ m : Nat, 0 < m ∧ m < 2^64 ∧
      ∀ b d, observed b d → serviceNs rate.val prop.val m b.val = d.val := by
  obtain ⟨out,read,value⟩ := mtu_refines bytes rate prop delay hr
  simp only [read,Result.ok.injEq,transfer_refines _ _ _ _ _ hr,decide_eq_true_eq]
  constructor
  · rintro ⟨packet,rfl,agree⟩
    have positive : 0 < packet.val := by
      rw [Option.map_some] at value
      split at value
      · rw [Option.some.inj value]
        exact Nat.succ_pos _
      · contradiction
    exact ⟨packet.val,positive,by scalar_tac,agree⟩
  · rintro ⟨m,positive,_,agree⟩
    let t := serialize rate.val (min bytes.val m)
    have pos : 0 < t := ceilDiv_pos (Nat.mul_pos (by decide) (Nat.lt_min.mpr ⟨hb,positive⟩)) hr
    have measured : prop.val + serialize rate.val bytes.val + t = delay.val := agree _ _ hit
    have gap : delay.val - (prop.val + serialize rate.val bytes.val) = t := by omega
    obtain ⟨_,fits,smaller⟩ := mtu_smaller hr hb positive prop.val
    rw [gap,ite_eq_left ⟨by omega,fits⟩] at value
    cases out with
    | none => contradiction
    | some packet =>
      have eq : packet.val = firstPacket rate.val t := Option.some.inj value
      exact ⟨packet,rfl,fun b d seen => by rw [eq,smaller _ (big b d seen),agree _ _ seen]⟩

/-- In particular a table produced by C4 passes. The observed packet
size can be smaller than the configured MTU when delays round up. -/
theorem rail_mtu (bytes rate prop delay : U64) (a : Rail)
    (link : rate.val = a.rate) (flight : prop.val = 2 * a.prop) (hr : 0 < a.rate)
    (hm : 0 < a.mtu) (fit : a.mtu < 2^64) (hb : 0 < bytes.val)
    (observed : U64 → U64 → Prop) (hit : observed bytes delay)
    (big : ∀ b d, observed b d → b.val ≤ bytes.val)
    (times : ∀ b d, observed b d → a.service b.val = d.val) :
    ∃ packet, validate.nvls.mtu bytes rate prop delay = ok (some packet) ∧
      ∀ b d, observed b d → validate.nvls.transfer b rate prop packet d = ok true := by
  apply (mtu_complete bytes rate prop delay (by rwa [link]) hb observed hit big).mpr
  refine ⟨a.mtu,hm,fit,fun b d seen => ?_⟩
  rw [link,flight]
  exact times _ _ seen

end NvlsProof
