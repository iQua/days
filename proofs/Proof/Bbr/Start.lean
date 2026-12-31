import Proof.Bbr.Calls

/-!
# The start of a flow, and the choice of a packet
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender)

set_option linter.unusedSimpArgs false

theorem max_smss_eq : ∃ x, bbr.MAX_SMSS = ok x ∧ x.val = 16777216 := by
  unfold bbr.MAX_SMSS; exact ⟨⟨(1#u64 : U64).bv.shiftLeft 24⟩, rfl, by decide⟩

theorem max_total_eq : ∃ x, bbr.MAX_TOTAL = ok x ∧ x.val = 4503599627370496 := by
  unfold bbr.MAX_TOTAL; exact ⟨⟨(1#u64 : U64).bv.shiftLeft 52⟩, rfl, by decide⟩

theorem max_rtt_eq : ∃ x, bbr.MAX_RTT = ok x ∧ x.val = 8796093022208 := by
  unfold bbr.MAX_RTT; exact ⟨⟨(1#u64 : U64).bv.shiftLeft 43⟩, rfl, by decide⟩

/-- The flows that are admitted. The theorems need these limits, and a run cannot leave them later. -/
def Admitted (smss total : U64) (rtt : Option U64) : Prop :=
  1 ≤ smss.val ∧ smss.val ≤ 16777216 ∧ total.val ≤ 4503599627370496 ∧ ∀ x, rtt = some x → 1 ≤ x.val ∧ x.val ≤ 8796093022208

theorem accept_spec (smss total : U64) (rtt : Option U64) :
    bbr.accept smss total rtt ⦃ r => r = .Ok () ↔ Admitted smss total rtt ⦄ := by
  obtain ⟨x, r1, v1⟩ := max_smss_eq
  obtain ⟨y, r2, v2⟩ := max_total_eq
  obtain ⟨z, r3, v3⟩ := max_rtt_eq
  have one : (1#u64 : U64).val = 1 := rfl
  unfold bbr.accept Admitted
  simp only [r1, r2, r3, bind_ok, lt_word, gt_word, v1, v2, one]
  split
  · rw [WP.spec_ok]
    exact ⟨fun e => by (cases e), fun e => by omega⟩
  split
  · rw [WP.spec_ok]
    exact ⟨fun e => by (cases e), fun e => by omega⟩
  split
  · rw [WP.spec_ok]
    exact ⟨fun e => by (cases e), fun e => by omega⟩
  cases rtt with
  | none =>
    simp only [WP.spec_ok, true_iff]
    exact ⟨by omega, by omega, by omega, fun x e => by cases e⟩
  | some t =>
    simp only [v3]
    split
    · rw [WP.spec_ok]
      exact ⟨fun e => by (cases e), fun e => by have := e.2.2.2 t rfl; omega⟩
    split
    · rw [WP.spec_ok]
      exact ⟨fun e => by (cases e), fun e => by have := e.2.2.2 t rfl; omega⟩
    · rw [WP.spec_ok]
      refine ⟨fun _ => ⟨by omega, by omega, by omega, fun x e => ?_⟩, fun _ => rfl⟩
      injection e with e
      subst e; omega

/-- The packet of a segment, as `next` of the specification takes it. -/
theorem whole_packet_spec (start size smss : U64) (some' : 1 ≤ size.val) (least : 1 ≤ smss.val)
    (fits : start.val + size.val < 18446744073709551616) :
    bbr.whole_packet start size smss ⦃ q =>
      let stop := start.val + size.val
      q.1.val = (stop - 1) / smss.val ∧ q.2.val = stop - (stop - 1) / smss.val * smss.val ⦄ := by
  have one : (1#u64 : U64).val = 1 := rfl
  obtain ⟨stop, r1, v1⟩ := add64 fits
  obtain ⟨i, r2, v2⟩ := sub64 (x := stop) (y := 1#u64) (by rw [one]; omega)
  obtain ⟨index, r3, v3⟩ := div64 i (y := smss) (by omega)
  have below : i.val / smss.val * smss.val ≤ i.val := Nat.div_mul_le_self _ _
  rw [one] at v2
  obtain ⟨x, r4, v4⟩ := mul64 (x := index) (y := smss) (by rw [v3]; omega)
  obtain ⟨y, r5, v5⟩ := sub64 (x := stop) (y := x) (by rw [v4, v3]; omega)
  unfold bbr.whole_packet
  rw [r1, bind_ok, r2, bind_ok, r3, bind_ok, r4, bind_ok, r5, bind_ok, WP.spec_ok]
  dsimp only
  rw [v5, v4, v3, v2, v1]
  exact ⟨rfl, rfl⟩

/-- The state with which `begin` of the specification starts, before the first packet. -/
def opened (seed key smss total : ℕ) (srtt : Option ℕ) (now : ℕ) : Sender :=
  let tcp : SackSpec.Sender :=
    { total, una := 0, nxt := 0, sacked := [], highRxt := 0, rescue := 0, limited := 0, byTimer := 0, marked := 0,
      control := .reno { TcpSpec.Reno.initial smss with phase := .avoidance }, est := ⟨0, 0⟩,
      rto := TcpSpec.initialRto, timer := none }
  let known := srtt.getD BbrSpec.inf
  let s : Sender := { seed, key, tcp, conn := { minRtt := known },
                      model := { minRtt := known, minRttStamp := now, extraAckedStart := now } }
  s.setCwnd s.initialCwnd

theorem begin_eq (seed key smss total : ℕ) (srtt : Option ℕ) (now : ℕ) : BbrSpec.Sender.begin seed key smss total srtt now =
    BbrSpec.Sender.finish ((opened seed key smss total srtt now).initPacingRate (srtt.getD BbrSpec.milli)).setSendQuantum now false := rfl

/-- **A flow starts** as `begin` says. -/
theorem new_spec (f : bbr.Flow) (rtt : Option U64) (now : U64) (ok' : Admitted f.smss f.total rtt) (hnow : now.val ≤ lastTime)
    (cwnd : f.cwnd.val = min (10 * f.smss.val) (max (2 * f.smss.val) 14600)) (ordinary : f.recovering = false) :
    let s := ((opened f.seed.val f.key.val f.smss.val f.total.val (rtt.map (·.val)) now.val).initPacingRate
      ((rtt.map (·.val)).getD BbrSpec.milli)).setSendQuantum
    bbr.Bbr.new f.smss rtt now ⦃ b => Whole b f ⟨alloc.vec.Vec.new bbr.packets.Packet⟩ 0 0 s ∧
      Room (max (10 * f.smss.val) 14600) 0 0 s ⦄ := by
  obtain ⟨least, most, total, some'⟩ := ok'
  dsimp only
  unfold bbr.Bbr.new
  refine WP.spec_bind (Pₘ := fun q => (rtt.map (·.val)).getD BbrSpec.inf = q.1.val ∧ (rtt.map (·.val)).getD BbrSpec.milli = q.2.val ∧
      q.2.val ≤ 4503599627370496 ∧ (q.1.val = BbrSpec.inf ∨ q.1.val ≤ 4503599627370496)) ?_ ?_
  · cases rtt with
    | none =>
      rw [WP.spec_ok]
      exact ⟨infinite_val.symm, milli_val.symm, by show bbr.MILLI.val ≤ _; rw [milli_val]; decide, .inl infinite_val⟩
    | some x =>
      have := some' x rfl
      rw [WP.spec_ok]
      exact ⟨rfl, rfl, by show x.val ≤ _; omega, .inr (by show x.val ≤ _; omega)⟩
  rintro ⟨known, t⟩ ⟨e1, e2, small', small''⟩
  dsimp only at e1 e2 small' small''
  rw [uncurry_apply_pair, e2]
  dsimp only
  have zero : (0#u64 : U64).val = 0 := rfl
  have fits : Fits [] (ringOf (Array.repeat 10#usize 0#u64)) 0 false := by
    rw [ringOf_zero]
    exact ⟨by simp, by simp, by simp, fun _ _ _ => rfl, by simp⟩
  have initial : (opened f.seed.val f.key.val f.smss.val f.total.val (rtt.map (·.val)) now.val) =
      { seed := f.seed.val, key := f.key.val
        tcp := { total := f.total.val, una := 0, nxt := 0, sacked := [], highRxt := 0, rescue := 0, limited := 0, byTimer := 0, marked := 0,
                 control := .reno { TcpSpec.Reno.initial f.smss.val with phase := .avoidance, cwnd := f.cwnd.val }, est := ⟨0, 0⟩,
                 rto := TcpSpec.initialRto, timer := none }
        conn := { minRtt := known.val }
        model := { minRtt := known.val, minRttStamp := now.val, extraAckedStart := now.val } } := by
    unfold opened
    rw [e1, cwnd]
    rfl
  have room : Room (max (10 * f.smss.val) 14600) 0 0 (opened f.seed.val f.key.val f.smss.val f.total.val (rtt.map (·.val)) now.val) := by
    have big : f.smss.val ≤ BbrSpec.inf := Nat.le_trans most (by unfold BbrSpec.inf; decide)
    have time : BbrSpec.inf = BbrSpec.inf ∨ BbrSpec.inf ≤ topRate := .inl rfl
    rw [initial]
    exact {
      least := least, most := most, floor := Nat.le_max_left _ _, start := Nat.le_max_right _ _
      cwnd := by show f.cwnd.val ≤ _; omega
      delivered := Nat.zero_le _, lost := Nat.zero_le _, inflight := Nat.zero_le _, quantum := Nat.zero_le _
      priorCwnd := Nat.zero_le _, roundCount := Nat.zero_le _, drainStart := Nat.zero_le _, roundsSince := Nat.zero_le _
      lossEvents := Nat.zero_le _, picks := Nat.zero_le _, minRttStamp := hnow, cycleStamp := Nat.zero_le _
      probeWait := Nat.zero_le _, maxBw := Nat.zero_le _, bwPrevious := Nat.zero_le _, bwCurrent := Nat.zero_le _
      bwLatest := Nat.zero_le _, bw := Nat.zero_le _, bwShortterm := time, fullBw := Nat.zero_le _
      minRtt := by unfold lastTime; exact small''
      acked := Nat.zero_le _, longterm := .inl rfl, shortterm := .inl rfl, inflightLatest := Nat.zero_le _
      aggregated := Nat.zero_le _, extraAcked := Nat.zero_le _, slope := big, slopeRounds := Nat.zero_le _
      count := .inr (Nat.zero_le _) }
  let l : Kept := ⟨[], Array.repeat 10#usize 0#u64, 0#u64, ⟨0#u64, 0#u64, f.smss, f.total, []⟩, 0, false⟩
  have good : l.Good := ⟨fits, rfl⟩
  refine WP.spec_bind (init_pacing_rate_words (f := f) (l := l)
    (s := opened f.seed.val f.key.val f.smss.val f.total.val (rtt.map (·.val)) now.val) ?_ f.smss t rfl most small') ?_
  · rw [initial]
    refine ⟨rfl, rfl, ⟨⟨_, rfl⟩, rfl, rfl, ?_⟩, ?_, ?_, rfl, rfl, rfl, rfl, fun e => by cases e⟩
    · rw [ordinary]; rfl
    · unfold connOf; simp only [zero]
    · unfold modelOf; simp only [zero, infinite_val, phase_startup]; rfl
  · intro b1 st1
    refine WP.spec_mono (set_send_quantum_spec st1 f.smss rfl most) fun b2 st2 => ?_
    have rest := st2.rest
    refine ⟨⟨⟨l, good, st2⟩, ⟨.inl ⟨rfl, Nat.le_refl _⟩, ?_, fun i less => by omega, total, by omega⟩, ?_, ?_, fun i _ less => by omega⟩,
      room_setSendQuantum (room_initPacingRate room _)⟩
    · rw [show b2.waiting = 0#u64 from congrArg Others.waiting rest]; rfl
    · exact congrArg Others.packets rest
    · rw [show b2.examined = 0#u64 from congrArg Others.examined rest]; exact Nat.le_refl _

end BbrProof
