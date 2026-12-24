import Proof.Credit.Start

/-! The credits at the link out of a host. `credit::next_units` is the price
of the packet that a waiting sender builds next, and `credit::spend` pays for
the packet that leaves. `Proof.Card.Spec` says whose packet that is. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar CreditSpec

/-! ## The price of the next packet -/

private theorem bounded {α : Type} {x : Result α} {β : Type} {f : α → Result β} {y : β}
    (run : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

private theorem size_of {mtu total first : U64} {n : U64}
    (run : (do
      let left ← total - first
      if mtu < left then ok mtu else ok left) = ok n) :
    n.val = nextBytes mtu.val total.val first.val := by
  obtain ⟨left, sub, run⟩ := bounded run
  have value := UScalar.sub_equiv total first
  simp [sub] at value
  simp only [UScalar.lt_equiv] at run
  split at run <;> (simp only [ok.injEq] at run; rw [← run]; simp only [nextBytes]; omega)

variable {node : NodeId} {c : CreditEgressState} {g : FlowGeneratorState}
  {pairs : Option roce_selective.HostSelectiveRoceState} {n : U64}

/-- **The units `n` are those of a packet of `bytes` bytes.** -/
def Prices (c : CreditEgressState) (bytes : Nat) (n : U64) : Prop := ∃ size : U64, size.val = bytes ∧ c.packet_units size = ok n

theorem Prices.units {bytes : Nat} (price : Prices c bytes n) : n.val = cost c.unit_bytes.val bytes := by
  obtain ⟨size, rfl, run⟩ := price
  exact egress_cost run

/-- With enough credits for the units, the credits pay for all bytes of the packet. -/
theorem Prices.fits {bytes available : Nat} (price : Prices c bytes n) (enough : n.val ≤ available) : bytes ≤ available * c.unit_bytes.val := by
  obtain ⟨size, rfl, run⟩ := price
  rcases Nat.eq_zero_or_pos c.unit_bytes.val with zero | unit
  · unfold CreditEgressState.packet_units at run
    split at run
    · rename_i empty; simp [empty]
    · rw [show c.unit_bytes = 0#u64 from UScalar.eq_of_val_eq (by simpa using zero)] at run
      simp [core.num.U64.div_ceil, UScalar.div_ceil] at run
  · exact (cost_le unit _ _).mp ((egress_cost run).symm.le.trans enough)

private theorem Prices.none {bytes : Nat} (empty : bytes = 0) : Prices c bytes 0#u64 :=
  ⟨0#u64, by simp [empty], by simp [CreditEgressState.packet_units]⟩

private theorem no_bytes {mtu total first : Nat} (done : total ≤ first) : nextBytes mtu total first = 0 := by
  simp [nextBytes, Nat.sub_eq_zero_of_le done]

/-- A sender with go-back-N pays for the packet at its cursor. -/
theorem go_back_n_price {r : RoceGenerator} (kind : g.kind = .Roce r)
    (whole : selective.find_sender pairs g.flow = ok none)
    (run : credit.next_units node c g pairs = ok (.Ok n)) :
    Prices c (nextBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val r.next_psn.val) n := by
  simp only [credit.next_units, kind, credit.roce_units, whole, bind_ok] at run
  obtain ⟨m, pay, eq⟩ := bounded run
  obtain rfl : n = m := by simpa using eq.symm
  clear run eq
  split at pay
  · obtain ⟨size, bytes, pay⟩ := bounded pay
    exact ⟨size, size_of bytes, pay⟩
  · next done =>
    simp only [ok.injEq] at pay
    rw [← pay]
    exact .none (no_bytes (Nat.le_of_not_lt (mt (UScalar.lt_equiv _ _).mpr done)))

/-- A sender with selective repeat pays for the packet that `next_ordinal`
names, which may be a repair. -/
theorem selective_price {r : RoceGenerator} {pair : roce_selective.RoceSelectiveSenderState}
    (kind : g.kind = .Roce r) (found : selective.find_sender pairs g.flow = ok (some pair))
    (run : credit.next_units node c g pairs = ok (.Ok n)) :
    ∃ next, roce_selective.next_ordinal r pair = ok next ∧
      Prices c (next.elim 0 fun k =>
        nextBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val (k.val * r.pacer.mtu_bytes.val)) n := by
  simp only [credit.next_units, kind, credit.roce_units, found, bind_ok, credit.selective_units] at run
  obtain ⟨m, pay, eq⟩ := bounded run
  obtain rfl : n = m := by simpa using eq.symm
  clear run eq
  obtain ⟨next, look, pay⟩ := bounded pay
  refine ⟨next, look, ?_⟩
  cases next with
  | none => simp only [ok.injEq] at pay; rw [← pay]; exact .none rfl
  | some k =>
    obtain ⟨size, bytes, pay⟩ := bounded pay
    obtain ⟨first, mul, bytes⟩ := bounded bytes
    have value := UScalar.mul_equiv k r.pacer.mtu_bytes
    rw [show UScalar.mul k r.pacer.mtu_bytes = ok first from mul] at value
    exact ⟨size, by rw [size_of bytes, value.2.1]; rfl, pay⟩

theorem swift_price {s : image.SwiftGenerator} (kind : g.kind = .Swift s)
    (run : credit.next_units node c g pairs = ok (.Ok n)) :
    Prices c (nextBytes s.mtu_bytes.val s.total_bytes.val s.next_psn.val) n := by
  simp only [credit.next_units, kind] at run
  split at run
  · obtain ⟨size, bytes, rest⟩ := bounded run
    obtain ⟨m, pay, eq⟩ := bounded rest
    obtain rfl : n = m := by simpa using eq.symm
    exact ⟨size, size_of bytes, pay⟩
  · next done =>
    obtain rfl : (0#u64 : U64) = n := by simpa using run
    exact .none (no_bytes (Nat.le_of_not_lt (mt (UScalar.lt_equiv _ _).mpr done)))

/-- HPCC pays for the telemetry of the packet as well. -/
theorem hpcc_price {h : hpcc.HpccGenerator} (kind : g.kind = .Hpcc h)
    (left : h.next_psn.val < h.pacer.total_bytes.val)
    (small : h.pacer.mtu_bytes.val + h.int_wire_bytes.val ≤ U64.max)
    (run : credit.next_units node c g pairs = ok (.Ok n)) :
    Prices c (nextBytes h.pacer.mtu_bytes.val h.pacer.total_bytes.val h.next_psn.val + h.int_wire_bytes.val) n := by
  simp only [credit.next_units, kind, UScalar.lt_equiv, left, ↓reduceIte] at run
  obtain ⟨wire, bytes, run⟩ := bounded run
  obtain ⟨size, eq, run⟩ := bounded run
  obtain ⟨m, pay, last⟩ := bounded run
  obtain rfl : n = m := by simpa using last.symm
  refine ⟨size, ?_, pay⟩
  simp only [hpcc.packet_wire_bytes, RustTime.hpcc.packet_payload_bytes, lift, bind_ok] at bytes
  obtain ⟨payload, least, bytes⟩ := bounded bytes
  have rest : (core.num.U64.saturating_sub h.pacer.total_bytes h.next_psn).val =
      h.pacer.total_bytes.val - h.next_psn.val := by
    have := U64.le_max h.pacer.total_bytes
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat,
      UScalarTy.U64_numBits_eq, Nat.zero_max]
    exact Nat.mod_eq_of_lt (by omega)
  have value : payload.val = nextBytes h.pacer.mtu_bytes.val h.pacer.total_bytes.val h.next_psn.val := by
    simp only [UScalar.lt_equiv] at least
    split at least <;> (simp only [ok.injEq] at least; rw [← least]; simp only [nextBytes]; omega)
  rw [← value]
  have fits : payload.val + h.int_wire_bytes.val ≤ U64.max := by
    rw [value]; simp only [nextBytes]; omega
  have sum := U64.checked_add_bv_spec payload h.int_wire_bytes
  simp only [ok.injEq] at bytes
  rw [bytes] at sum
  cases wire with
  | none => simp only at sum; omega
  | some w =>
    simp only [lift, core.option.Option.unwrap_or, ok.injEq] at eq
    rw [← eq]
    exact sum.2.1

/-! ## The payment -/

/-- The link of a host with these credits instead. -/
def withCredit (link : HostPfcState) (c : CreditEgressState) : HostPfcState :=
  { link with extra := match link.extra with
    | some (.CreditHpcc _ h) => some (.CreditHpcc c h)
    | _ => some (.Credit c) }

variable {T : Type} {read : core.ops.function.FnOnce T PayloadId (core.result.Result PacketDescriptor ExecutionError)}
  {ctx : T} {link : HostPfcState} {id : PayloadId}

/-- Without credits at the link nothing is paid. -/
theorem spend_free (free : ∀ l, link = l → l.credit_state = ok none) :
    credit.spend read node (some link) id ctx = ok (.Ok (), some link) ∧
      credit.spend read node none id ctx = ok (.Ok (), none) := by
  refine ⟨?_, rfl⟩
  have none' := free link rfl
  unfold HostPfcState.credit_state at none'
  rcases link with ⟨_, _, _ | (_ | _ | _), _⟩ <;>
    simp_all [credit.spend, HostPfcState.credit_state_mut]

/-- A packet that leaves pays its units (`CreditSpec.charge`), and the rest of
the link stays. If the credits do not suffice, the engine stops with an error,
which the choice of the card excludes. -/
theorem spend_refines {w : PacketDescriptor} (owns : link.credit_state = ok (some c))
    (unit : 0 < c.unit_bytes.val) (get : read.call_once ctx id = ok (.Ok w)) :
    match charge (balance c) w.size_bytes.val with
    | none => credit.spend read node (some link) id ctx = ok (.Err (.InvalidSchedulerState node), some link)
    | some rest => ∃ after, credit.spend read node (some link) id ctx = ok (.Ok (), some (withCredit link after)) ∧
        balance after = rest ∧ grant after = grant c := by
  obtain ⟨n, units, value⟩ := egress_units c w.size_bytes unit
  have le := cost_le unit w.size_bytes.val c.available_credits.val
  rw [← value] at le
  have sub := U64.checked_sub_bv_spec c.available_credits n
  unfold HostPfcState.credit_state at owns
  by_cases enough : w.size_bytes.val ≤ c.available_credits.val * c.unit_bytes.val
  · have some' : charge (balance c) w.size_bytes.val =
        some ⟨c.unit_bytes.val, c.available_credits.val - n.val⟩ := by
      simp [charge, balance, enough, value]
    rw [some']
    cases left : U64.checked_sub c.available_credits n with
    | none => rw [left] at sub; simp only at sub; have := le.mpr enough; omega
    | some rest =>
      rw [left] at sub
      refine ⟨{ c with available_credits := rest }, ?_, ?_, rfl⟩
      · rcases link with ⟨_, _, _ | (_ | _ | _), _⟩ <;>
          simp_all [credit.spend, HostPfcState.credit_state_mut, withCredit, lift, core.result.Result.Insts.CoreOpsTry.branch]
      · simp only [balance, Balance.mk.injEq, true_and]; omega
  · have none' : charge (balance c) w.size_bytes.val = none := by simp [charge, balance, enough]
    rw [none']
    have short : U64.checked_sub c.available_credits n = none := by
      cases left : U64.checked_sub c.available_credits n with
      | none => rfl
      | some rest => rw [left] at sub; exact absurd (le.mp sub.1) enough
    rcases link with ⟨_, _, _ | (_ | _ | _), _⟩ <;>
      simp_all [credit.spend, HostPfcState.credit_state_mut, lift, core.result.Result.Insts.CoreOpsTry.branch]

end CreditProof
