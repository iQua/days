import Proof.Rail.Fabric

/-! The PSW that each ASW picks for a message and for its ACK or NACK. -/

namespace RailProof

open Aeneas Aeneas.Std Result Protocols RustRail RailSpec

/-- Entry `k` of the descending next-hop list is PSW `psws - 1 - k`. -/
theorem nextHops_get (f : Fabric) (k : Nat) (hk : k < f.psws) :
    f.nextHops[k]! = f.asws + (f.psws - 1 - k) := by
  have len : f.nextHops.length = f.psws := by simp [Fabric.nextHops]
  rw [getElem!_pos f.nextHops k (by omega)]
  simp [Fabric.nextHops, List.getElem_reverse]

theorem pick_eq (f : Fabric) (hp : 0 < f.psws) (s : Nat) (words : List Nat) :
    f.pick s words = f.asws + (f.psws - 1 - ecmpHash words (f.simaiId s) % f.psws) := by
  have len : f.nextHops.length = f.psws := by simp [Fabric.nextHops]
  rw [Fabric.pick, len, nextHops_get f _ (Nat.mod_lt _ hp)]

private theorem dport_val : topos.rail.SIMAI_DPORT.val = dport := by
  unfold topos.rail.SIMAI_DPORT; rfl

/-- The PSW index the source ASW computes for a data packet with source port `port`. -/
def dataIndex (f : Fabric) (src dst port : Nat) : Nat :=
  f.psws - 1 - ecmpHash [nodeIp src, nodeIp dst, port ||| (dport <<< 16)]
    (f.simaiId (f.aswOf src)) % f.psws

/-- The PSW index the target ASW computes for that packet's ACK or NACK. -/
def feedbackIndex (f : Fabric) (src dst port : Nat) : Nat :=
  f.psws - 1 - ecmpHash [nodeIp dst, nodeIp src, dport ||| (port <<< 16)]
    (f.simaiId (f.aswOf dst)) % f.psws

/-- The tail of both selections: the hash bucket and Days' descending index. -/
private theorem bucket (p : topos.rail.RailProfile) (f : Fabric) (h : Admitted p f) (x : U32) :
    ∃ e d, x % p.psws = ok e ∧ p.psws - 1#u32 = ok d ∧
      ∃ i, d - e = ok i ∧ i.val = f.psws - 1 - x.val % f.psws := by
  have pp := h.psws_pos
  obtain ⟨e, he, ev⟩ := success (U32.rem_spec x (y := p.psws) (by rw [h.psws]; omega))
  obtain ⟨d, hd, dv, _⟩ := success (U32.sub_spec (x := p.psws) (y := 1#u32) (by
    rw [h.psws]; simp; omega))
  have elt : e.val < f.psws := by rw [ev, h.psws]; exact Nat.mod_lt _ pp
  obtain ⟨i, hi, iv, _⟩ := success (U32.sub_spec (x := d) (y := e) (by
    rw [dv, h.psws]; simp; omega))
  refine ⟨e, d, he, hd, i, hi, ?_⟩
  rw [iv, dv, ev, h.psws]
  simp

private theorem eq_iff_val (a b : U32) : (a = b) ↔ a.val = b.val :=
  ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩

theorem data_psw_refines {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f)
    (src dst : U32) (hs : src.val < f.gpus) (hd : dst.val < f.gpus) (sp : U16) :
    ∃ o, topos.rail.RailProfile.data_psw p src dst sp = ok o ∧
      o.map (·.val) = if f.aswOf src.val = f.aswOf dst.val then none
        else some (dataIndex f src.val dst.val sp.val) := by
  obtain ⟨a, ha, av, alt⟩ := asw_of_refines h src hs
  obtain ⟨b, hb, bv, _⟩ := asw_of_refines h dst hd
  by_cases same : f.aswOf src.val = f.aswOf dst.val
  · have e : a = b := (eq_iff_val a b).mpr (by rw [av, bv, same])
    refine ⟨none, ?_, by simp [same]⟩
    simp only [topos.rail.RailProfile.data_psw, ha, hb, bind_ok, e, ↓reduceIte]
  · have ne : ¬ a = b := fun e => same (by rw [← av, ← bv, e])
    obtain ⟨i1, h1, v1⟩ := ip_refines src
    obtain ⟨i2, h2, v2⟩ := ip_refines dst
    obtain ⟨i4, h4, v4, _⟩ := success (U32.ShiftLeft_IScalar_spec topos.rail.SIMAI_DPORT 16#i32
      (by decide) (by decide))
    obtain ⟨i6, h6, v6⟩ := switch_id_refines h a (by omega)
    let w := UScalar.cast .U32 sp ||| i4
    obtain ⟨i7, h7, v7⟩ := hash_refines (Array.make 3#usize [i1, i2, w]) i6
    obtain ⟨e, d, he, hd', i, hi, iv⟩ := bucket p f h i7
    refine ⟨some i, ?_, ?_⟩
    · dsimp only [w] at h7
      simp only [topos.rail.RailProfile.data_psw, ha, hb, bind_ok, ne, ↓reduceIte, h1, h2, h4,
        lift, h6, h7, he, hd', hi]
    · have wv : w.val = sp.val ||| (dport <<< 16) := by
        have sixteen : (16#i32).toNat = 16 := by decide
        rw [UScalar.val_or, U16.cast_U32_val_eq, v4, dport_val, sixteen, size32']
        rfl
      simp only [same, ↓reduceIte, Option.map_some, iv, v7, v6, av, dataIndex]
      simp [vals, v1, v2, wv]

theorem feedback_psw_refines {p : topos.rail.RailProfile} {f : Fabric} (h : Admitted p f)
    (src dst : U32) (hs : src.val < f.gpus) (hd : dst.val < f.gpus) (sp : U16) :
    ∃ o, topos.rail.RailProfile.feedback_psw p src dst sp = ok o ∧
      o.map (·.val) = if f.aswOf src.val = f.aswOf dst.val then none
        else some (feedbackIndex f src.val dst.val sp.val) := by
  obtain ⟨a, ha, av, _⟩ := asw_of_refines h src hs
  obtain ⟨b, hb, bv, blt⟩ := asw_of_refines h dst hd
  by_cases same : f.aswOf src.val = f.aswOf dst.val
  · have e : b = a := (eq_iff_val b a).mpr (by rw [av, bv, same])
    refine ⟨none, ?_, by simp [same]⟩
    simp only [topos.rail.RailProfile.feedback_psw, ha, hb, bind_ok, e, ↓reduceIte]
  · have ne : ¬ b = a := fun e => same (by rw [← av, ← bv, e])
    obtain ⟨i1, h1, v1⟩ := ip_refines dst
    obtain ⟨i2, h2, v2⟩ := ip_refines src
    obtain ⟨i4, h4, v4, _⟩ := success (U32.ShiftLeft_IScalar_spec (UScalar.cast .U32 sp) 16#i32
      (by decide) (by decide))
    obtain ⟨i6, h6, v6⟩ := switch_id_refines h b (by omega)
    let w := topos.rail.SIMAI_DPORT ||| i4
    obtain ⟨i7, h7, v7⟩ := hash_refines (Array.make 3#usize [i1, i2, w]) i6
    obtain ⟨e, d, he, hd', i, hi, iv⟩ := bucket p f h i7
    refine ⟨some i, ?_, ?_⟩
    · dsimp only [w] at h7
      simp only [topos.rail.RailProfile.feedback_psw, ha, hb, bind_ok, ne, ↓reduceIte, h1, h2, h4,
        lift, h6, h7, he, hd', hi]
    · have wv : w.val = dport ||| (sp.val <<< 16) := by
        have sixteen : (16#i32).toNat = 16 := by decide
        have lt := sp.hBounds
        rw [UScalar.val_or, v4, dport_val, sixteen, size32', U16.cast_U32_val_eq]
        rw [UScalarTy.U16_numBits_eq] at lt
        rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq, word]; omega)]
      simp only [same, ↓reduceIte, Option.map_some, iv, v7, v6, bv, feedbackIndex]
      simp [vals, v1, v2, wv]

end RailProof
