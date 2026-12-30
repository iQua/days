import Proof.Queue.Row

namespace EcnProof

open Aeneas Aeneas.Std Result RustTime LeanGuard.Days Semantics AqmEventLog

private theorem word (x : Nat) (fit : x ≤ Aqm.maxQueueBytes) : ∃ w : U64, w.val = x := by
  have h : x < 2 ^ UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq]
    unfold Aqm.maxQueueBytes at fit
    omega
  exact ⟨UScalar.ofNatCore x h, UScalar.ofNatCore_val_eq h⟩

/-- In a well-formed reference policy, only the capacity needs a separate
    representation check. On a zero-width ramp the fraction must be 1/1. -/
theorem policy_words (c : Aqm.RampConfig) (valid : c.wellFormed) :
    (∃ p, cfg p = c) ↔ c.capacityBytes ≤ Aqm.maxQueueBytes := by
  constructor
  · rintro ⟨p, rfl⟩
    exact U64.le_max p.capacity_bytes
  · intro cap
    obtain ⟨_, _, lo, hi, _, num, gcd, step, bound⟩ := (well_formed c).mp valid
    have den : c.pmaxDenominator ≤ Aqm.maxQueueBytes := by
      rcases step with different | same
      · have pos : 1 ≤ c.kmaxBytes - c.kminBytes := by omega
        exact (Nat.le_mul_of_pos_right _ pos).trans bound
      · rw [same, Nat.gcd_self] at gcd
        rw [gcd]
        decide
    obtain ⟨capacity, hc⟩ := word _ cap
    obtain ⟨kmin, hl⟩ := word _ (lo.trans (hi.trans cap))
    obtain ⟨kmax, hh⟩ := word _ (hi.trans cap)
    obtain ⟨numerator, hn⟩ := word _ (num.trans den)
    obtain ⟨denominator, hd⟩ := word _ den
    exact ⟨⟨capacity, kmin, kmax, numerator, denominator⟩, by simp only [cfg, hc, hl, hh, hn, hd]⟩

def kindPresent (r : Row) : Prop := ∃ k, kindName k = r.packetKind

def executes (r : Row) : Prop :=
  ∃ (p : model.EcnRampPolicy) (q : U64) (pkt : image.PacketDescriptor) (seed node queue : U64),
    inputs r p q pkt seed node queue pkt.id = r ∧
    pointOk (inputs r p q pkt seed node queue pkt.id) ∧ 0 < pkt.size_bytes.val ∧ ecn_ramp.ecn_ramp_policy_check p = ok (.Ok ()) ∧
    r.ecnAfter = expectedEcnAfter pkt.ecn_marked r.action ∧
    scalar.ecn_ramp_action p q (operand r pkt) seed node queue pkt.id = ok (admission r.action.ramp)

theorem executes_iff (r : Row) :
    executes r ↔ checkRow decision r = .ok () ∧
      r.capacityBytes ≤ Aqm.maxQueueBytes ∧ kindPresent r := by
  constructor
  · rintro ⟨p, q, pkt, seed, node, queue, eq, run⟩
    have h := (row_iff r p q pkt seed node queue pkt.id).mpr run
    rw [eq] at h
    exact ⟨h, by rw [← eq]; exact U64.le_max p.capacity_bytes, pkt.kind,
      (congrArg Row.packetKind eq)⟩
  · rintro ⟨accepted, capacity, k, kind⟩
    obtain ⟨_, _, ⟨depth, size⟩, ⟨⟨⟨seed, node⟩, queue⟩, payload⟩, valid, _⟩ :=
      (row_conditions r).mp accepted
    obtain ⟨p, hp⟩ := (policy_words _ valid).mpr capacity
    obtain ⟨q, hq⟩ := word _ depth
    obtain ⟨bytes, hb⟩ := word _ size
    obtain ⟨s, hs⟩ := word _ seed
    obtain ⟨id, hi⟩ := word _ node
    obtain ⟨slot, hj⟩ := word _ queue
    obtain ⟨token, ht⟩ := word _ payload
    let pkt : image.PacketDescriptor :=
      { id := token, flow := 0#u64, size_bytes := bytes, ecn_marked := r.ecnBefore, kind := k }
    have eq : inputs r p q pkt s id slot pkt.id = r := by
      simp only [cfg, Row.config, Aqm.RampConfig.mk.injEq] at hp
      obtain ⟨pc, pl, ph, pn, pd⟩ := hp
      simp only [inputs, pkt, hq, hb, hs, hi, hj, ht, kind, pc, pl, ph, pn, pd]
    refine ⟨p, q, pkt, s, id, slot, eq, (row_iff ..).mp ?_⟩
    rwa [eq]

end EcnProof
