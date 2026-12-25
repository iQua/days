import Proof.Hpcc.SenderSpec
import Proof.Hpcc.Control

/-!
# Every step of an HPCC sender keeps it valid

`Sender.Valid` and `Sender.Whole` hold of the first state of a sender and after each step: its positions are in order, they are packet
boundaries, its timeout runs just while bytes are outstanding, and its window and rate are those that the controller can reach.
-/

namespace HpccSpec

open LeanGuard.Days

variable {f : Flow} {hops now by_ end_ stop ack : Nat} {s : Sender}

/-! ## The rate and the size of a packet -/

theorem rate_pos (h : s.Valid f hops) (config : validConfig f.control = true) : 0 < s.control.currentRateBps := by
  have v := h.control
  simp only [validState, Bool.and_eq_true, beq_iff_eq] at v
  have low := (rateFromWindow_bounds config s.control.windowBytes).1
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at config
  omega

theorem rate_max (h : s.Valid f hops) (config : validConfig f.control = true) : s.control.currentRateBps ≤ f.control.maxRateBps := by
  have v := h.control
  simp only [validState, Bool.and_eq_true, beq_iff_eq] at v
  have high := (rateFromWindow_bounds config s.control.windowBytes).2
  omega

theorem look_pos (hf : f.Valid) : 0 < f.look := by
  have := hf.control
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold Flow.look; omega

theorem size_pos (hf : f.Valid) {psn : Nat} (h : psn < f.total) :
    0 < packetPayloadBytes f.mtu f.total psn ∧ psn + packetPayloadBytes f.mtu f.total psn ≤ f.total := by
  have := hf.mtu
  unfold packetPayloadBytes; omega

/-! ## Every step gives a valid sender -/

theorem Sender.Valid.paced (h : s.Valid f hops) (p : Turn.Pacer) : ({ s with pacer := p } : Sender).Valid f hops :=
  ⟨h.control, h.una_sent, h.sent_total, h.una_next, h.next_total, h.deadline⟩

theorem Sender.Valid.settled (h : s.Valid f hops) : (s.settle f now by_ stop).Valid f hops := h.paced _

theorem Sender.Valid.ticked (h : s.Valid f hops) : (s.tick f now stop).Valid f hops := (h.paced _).settled

theorem Sender.Valid.timed (h : s.Valid f hops) (due : s.deadline.isSome) : (s.timeout f now stop).Valid f hops := by
  have out := h.deadline.mp due
  have := h.sent_total
  exact Sender.Valid.settled ⟨h.control, h.una_sent, h.sent_total, Nat.le_refl _, by simp only; omega, by simp [out]⟩

theorem Sender.Valid.sends (hf : f.Valid) (h : s.Valid f hops) (more : s.next < f.total) : (s.send f now).1.Valid f hops := by
  have := h.una_sent; have := h.sent_total; have := h.una_next
  have dl := h.deadline
  have size := size_pos hf more
  refine ⟨h.control, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Sender.send, decide_eq_true_eq]
  · split <;> omega
  · split <;> omega
  · omega
  · omega
  · have out : s.una < (if s.next < s.sent then s.sent else s.next + packetPayloadBytes f.mtu f.total s.next) := by split <;> omega
    by_cases r : f.rto = 0
    · have : s.deadline = none := by
        cases d : s.deadline
        · rfl
        · rw [d] at dl; exact absurd r (dl.mp rfl).1
      simp [r, this]
    · by_cases o : s.sent ≤ s.una
      · simp only [r, o, ne_eq, not_false_eq_true, and_self, ite_true, Option.isSome_some, true_and, true_iff]
        exact out
      · have : s.deadline.isSome = true := dl.mpr ⟨r, by omega⟩
        simp only [r, o, ne_eq, not_false_eq_true, and_false, ite_false, this, true_and, true_iff]
        exact out

theorem Sender.Valid.framed (hf : f.Valid) (h : s.Valid f hops) (more : s.next < f.total) :
    (s.frame f now end_ stop).1.Valid f hops := (h.sends hf more).settled

theorem Sender.Valid.advanced (h : s.Valid f hops) (nack : Bool) (ok : ack ≤ s.sent) : (s.advance f now ack nack).Valid f hops := by
  have := h.una_sent; have := h.sent_total; have := h.una_next; have := h.next_total
  refine ⟨h.control, ?_, h.sent_total, ?_, ?_, ?_⟩ <;> simp only [Sender.advance]
  · omega
  · split <;> omega
  · split <;> omega
  · split <;> simp_all

/-- A reply changes only the controller, and not that of a finished flow. -/
theorem learned {samples : List LinkSample} {s' : Sender} (run : s.learn f ack samples = some s') :
    ∃ c, s' = { s with control := c } ∧
      (f.total ≤ s.una ∧ c = s.control ∨
        ¬ f.total ≤ s.una ∧ onAck f.control s.control ack s.next samples = some c) := by
  unfold Sender.learn at run
  split at run
  · rename_i done; cases run; exact ⟨_, rfl, .inl ⟨done, rfl⟩⟩
  · rename_i done
    simp only [Option.map_eq_some_iff] at run
    obtain ⟨c, run, rfl⟩ := run
    exact ⟨c, rfl, .inr ⟨done, run⟩⟩

/-- The controller is valid for the path of the telemetry that it has read. If the path has another length than the history, the
controller starts a new history. -/
theorem onAck_valid {c : Config} {s s' : State} {ackSeq sndNxt : Nat} {samples : List LinkSample} (config : validConfig c = true)
    (h : validState c hops s = true) (small : sndNxt ≤ maxU64) (run : onAck c s ackSeq sndNxt samples = some s') :
    validState c samples.length s' = true := by
  by_cases fits : s.history.isEmpty = true ∨ s.history.length = samples.length
  · refine HpccProof.onAck_preserves_valid config ?_ rfl small run
    unfold validState at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, by rcases fits with h | h <;> simp [h]⟩
  · push Not at fits
    unfold onAck at run
    split at run
    · cases run
    rw [ite_eq_right fits.1, ite_eq_left fits.2] at run
    cases run
    unfold validState at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, by simp⟩

theorem learn_valid {samples : List LinkSample} {s' : Sender} (hf : f.Valid) (h : s.Valid f hops)
    (small : f.total ≤ maxU64) (run : s.learn f ack samples = some s') :
    ∃ n, s'.Valid f n ∧ ((¬ f.total ≤ s.una → samples.length = hops) → n = hops) := by
  obtain ⟨c, rfl, ⟨_, rfl⟩ | ⟨more, run⟩⟩ := learned run
  · exact ⟨hops, h, fun _ => rfl⟩
  · have := h.next_total
    exact ⟨_, ⟨onAck_valid hf.control h.control (by omega) run, h.una_sent,
      h.sent_total, h.una_next, h.next_total, h.deadline⟩, fun path => path more⟩

/-- **A reply keeps the sender valid.** -/
theorem Sender.Valid.replied {samples : List LinkSample} {nack : Bool} {s' : Sender} (hf : f.Valid) (h : s.Valid f hops)
    (small : f.total ≤ maxU64) (ok : ack ≤ s.sent) (run : s.reply f now stop ack nack samples = some s') :
    ∃ n, s'.Valid f n ∧ ((¬ f.total ≤ max s.una ack → samples.length = hops) → n = hops) := by
  unfold Sender.reply at run
  simp only [Option.map_eq_some_iff] at run
  obtain ⟨l, run, rfl⟩ := run
  have base : (if s.fresh ack nack = true then s.advance f now ack nack else s).Valid f hops := by
    split
    · exact h.advanced nack ok
    · exact h
  obtain ⟨n, valid, path⟩ := learn_valid hf base small run
  refine ⟨n, valid.settled, fun long => path fun more => long ?_⟩
  split at more
  · exact more
  · rename_i old
    simp only [Sender.fresh, Bool.or_eq_true, not_or, decide_eq_true_eq] at old
    omega

/-! ## Packet boundaries -/

theorem edge_next {x : Nat} (h : f.edge x) (more : x < f.total) :
    f.edge (x + packetPayloadBytes f.mtu f.total x) := by
  intro lt
  unfold packetPayloadBytes at lt ⊢
  rw [Nat.min_eq_left (by omega), Nat.add_mod_right]
  exact h more

theorem Sender.Whole.same (h : s.Whole f) {s' : Sender} (una : s'.una = s.una) (next : s'.next = s.next)
    (sent : s'.sent = s.sent) (packets : s'.packets = s.packets) : s'.Whole f := by
  constructor <;> simp only [una, next, sent, packets]
  exacts [h.una, h.next, h.sent, h.behind, h.packets]

theorem Sender.Whole.settled (h : s.Whole f) : (s.settle f now by_ stop).Whole f := h.same rfl rfl rfl rfl

theorem Sender.Whole.ticked (h : s.Whole f) : (s.tick f now stop).Whole f := h.same rfl rfl rfl rfl

theorem Sender.Whole.timed (h : s.Whole f) (v : s.Valid f hops) : (s.timeout f now stop).Whole f :=
  Sender.Whole.settled ⟨h.una, h.una, h.sent, v.una_sent, h.packets⟩

theorem Sender.Whole.sends (hf : f.Valid) (h : s.Whole f) (total : s.sent ≤ f.total) (more : s.next < f.total) :
    (s.send f now).1.Whole f := by
  have size := size_pos hf more
  have edge := edge_next h.next more
  have mtu := hf.mtu
  by_cases again : s.next < s.sent
  · refine ⟨h.una, edge, ?_, ?_, ?_⟩ <;> simp only [Sender.send, again, decide_true, ite_true]
    · exact h.sent
    · by_cases e : s.sent = f.total
      · omega
      · have a := h.next more
        have b := h.sent (by omega)
        obtain ⟨p, hp⟩ := Nat.dvd_of_mod_eq_zero a
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero b
        have : p + 1 ≤ q := by
          rcases Nat.lt_or_ge p q with lt | ge
          · exact lt
          · have := Nat.mul_le_mul_left f.mtu ge; omega
        have := Nat.mul_le_mul_left f.mtu this
        rw [Nat.mul_add, Nat.mul_one] at this
        unfold packetPayloadBytes; omega
    · exact h.packets
  · have same : s.sent = s.next := by have := h.behind; omega
    refine ⟨h.una, edge, ?_, ?_, ?_⟩ <;>
      simp only [Sender.send, again, decide_false, Bool.false_eq_true, ite_false]
    · exact edge
    · omega
    · obtain ⟨p, hp⟩ := Nat.dvd_of_mod_eq_zero (h.next more)
      rw [h.packets, same, hp]
      have low : (f.mtu * p + f.mtu - 1) / f.mtu = p := by
        rw [show f.mtu * p + f.mtu - 1 = (f.mtu - 1) + f.mtu * p by omega,
          Nat.add_mul_div_left _ _ mtu, Nat.div_eq_of_lt (by omega)]; omega
      rw [low]
      have pos := size.1
      have le : packetPayloadBytes f.mtu f.total (f.mtu * p) ≤ f.mtu := Nat.min_le_left ..
      rw [hp] at pos
      rw [show f.mtu * p + packetPayloadBytes f.mtu f.total (f.mtu * p) + f.mtu - 1 =
        (packetPayloadBytes f.mtu f.total (f.mtu * p) - 1) + f.mtu * (p + 1) by
          rw [Nat.mul_add]; omega, Nat.add_mul_div_left _ _ mtu, Nat.div_eq_of_lt (by omega)]
      omega

theorem Sender.Whole.framed (hf : f.Valid) (h : s.Whole f) (total : s.sent ≤ f.total) (more : s.next < f.total) :
    (s.frame f now end_ stop).1.Whole f := (h.sends hf total more).settled

theorem Sender.Whole.replied {samples : List LinkSample} {nack : Bool} {s' : Sender} (h : s.Whole f) (v : s.Valid f hops)
    (edge : f.edge ack) (ok : ack ≤ s.sent) (run : s.reply f now stop ack nack samples = some s') : s'.Whole f := by
  unfold Sender.reply at run
  simp only [Option.map_eq_some_iff] at run
  obtain ⟨l, run, rfl⟩ := run
  have moved : (if s.fresh ack nack = true then s.advance f now ack nack else s).Whole f := by
    split
    · have hu : f.edge (max s.una ack) := by
        rcases Nat.le_total s.una ack with le | le
        · rw [Nat.max_eq_right le]; exact edge
        · rw [Nat.max_eq_left le]; exact h.una
      have := v.una_sent; have := h.behind
      refine ⟨hu, ?_, h.sent, ?_, h.packets⟩ <;> simp only [Sender.advance]
      · split
        · exact hu
        · rcases Nat.le_total s.next (max s.una ack) with le | le
          · rw [Nat.max_eq_right le]; exact hu
          · rw [Nat.max_eq_left le]; exact h.next
      · split <;> omega
    · exact h
  obtain ⟨c, rfl, _⟩ := HpccSpec.learned run
  exact moved.same rfl rfl rfl rfl

end HpccSpec
