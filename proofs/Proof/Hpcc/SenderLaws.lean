import Proof.Hpcc.SenderSpec
import Proof.Hpcc.Control

/-! # Every step of a valid HPCC sender gives a valid sender -/

namespace HpccSpec

variable {f : Flow} {hops now stop ack : Nat} {s : Sender}

theorem windowMin_pos (c : Config) : 0 < windowMin c := by unfold windowMin; omega

theorem Sender.Valid.window (h : s.Valid f hops) : 0 < s.control.windowBytes := by
  have := h.control
  simp only [validState, Bool.and_eq_true, decide_eq_true_eq] at this
  have := windowMin_pos f.control
  omega

theorem size_pos (hf : f.Valid) {psn : Nat} (h : psn < f.total) :
    0 < packetPayloadBytes f.mtu f.total psn ∧ psn + packetPayloadBytes f.mtu f.total psn ≤ f.total := by
  have := hf.mtu
  unfold packetPayloadBytes; omega

theorem schedule_cases (stop t : Nat) :
    schedule stop t = .armed t ∧ t ≤ stop ∨ schedule stop t = .stopped t ∧ stop < t := by
  unfold schedule; split <;> simp <;> omega

/-- A valid sender stays valid with a pacer that its sequence numbers allow. -/
theorem Sender.Valid.paced (h : s.Valid f hops) {p : Pacer} {a : Nat}
    (held : ∀ t, p = .held t → s.next < f.total) (stopped : ∀ t, p = .stopped t → s.una < f.total) :
    ({ s with pacer := p, anchor := a } : Sender).Valid f hops :=
  ⟨h.control, h.una_sent, h.sent_total, h.una_next, h.next_total, held, stopped, h.deadline⟩

theorem rest_valid (h : s.Valid f hops) : ({ s with pacer := s.rest f } : Sender).Valid f hops := by
  refine h.paced (a := s.anchor) ?_ ?_ <;> intro t e <;> unfold Sender.rest at e <;>
    (repeat' split at e) <;> cases e
  omega

theorem scheduled_valid (h : s.Valid f hops) (una : s.una < f.total) (t a : Nat) :
    ({ s with pacer := schedule stop t, anchor := a } : Sender).Valid f hops := by
  refine h.paced ?_ fun _ _ => una
  intro u e; rcases schedule_cases stop t with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q] at e <;> cases e

theorem restart_valid (h : s.Valid f hops) : (s.restart f now stop).Valid f hops := by
  unfold Sender.restart
  split
  · exact h
  · split
    · exact rest_valid h
    · exact scheduled_valid h (by omega) _ s.anchor

theorem pause_valid (h : s.Valid f hops) : s.pause.Valid f hops :=
  h.paced (a := s.anchor) (fun _ e => nomatch e) (fun _ e => nomatch e)

theorem start_valid (h : s.Valid f hops) : (s.start now).Valid f hops :=
  h.paced (fun _ e => nomatch e) (fun _ e => nomatch e)

theorem timeout_valid (h : s.Valid f hops) (due : s.deadline.isSome) :
    (s.timeout f now stop).Valid f hops := by
  have out := h.deadline.mp due
  have := h.sent_total
  exact restart_valid ⟨h.control, h.una_sent, h.sent_total, Nat.le_refl _, by simp only; omega,
    fun _ _ => by simp only; omega, h.stopped, by simp [out]⟩

/-! ## A tick -/

theorem send_done (done : f.total ≤ s.next) : s.send f now = (s, none, none) := by
  unfold Sender.send; exact ite_eq_left done

theorem send_short (more : ¬ f.total ≤ s.next)
    (short : s.credit + s.earned f < packetCreditCost (f.wire s.next)) :
    s.send f now = ({ s with credit := s.credit + s.earned f }, none, none) := by
  unfold Sender.send; rw [ite_eq_right more]; exact ite_eq_left short

/-- The new timeout of a packet that leaves at `now`. -/
def Sender.timer (f : Flow) (now : Nat) (s : Sender) : Option Nat :=
  if f.rto ≠ 0 ∧ s.sent ≤ s.una then some (now + f.rto) else none

theorem send_full (more : ¬ f.total ≤ s.next)
    (full : ¬ s.credit + s.earned f < packetCreditCost (f.wire s.next)) :
    s.send f now = ({ s with
        credit := s.credit + s.earned f - packetCreditCost (f.wire s.next)
        next := s.next + packetPayloadBytes f.mtu f.total s.next
        sent := if s.next < s.sent then s.sent else s.next + packetPayloadBytes f.mtu f.total s.next
        packets := if s.next < s.sent then s.packets else s.packets + 1
        deadline := (s.timer f now).or s.deadline },
      some ⟨s.next, packetPayloadBytes f.mtu f.total s.next, f.wire s.next, decide (s.next < s.sent)⟩,
      s.timer f now) := by
  unfold Sender.send; rw [ite_eq_right more]
  simp only [ite_eq_right full, decide_eq_true_eq]
  rfl

/-- A packet does not depend on the pacer. -/
theorem send_pacer (p : Pacer) :
    ({ s with pacer := p } : Sender).send f now = ({ (s.send f now).1 with pacer := p }, (s.send f now).2) := by
  by_cases more : f.total ≤ s.next
  · rw [send_done more, send_done (s := { s with pacer := p }) more]
  · by_cases short : s.credit + s.earned f < packetCreditCost (f.wire s.next)
    · rw [send_short more short, send_short (s := { s with pacer := p }) more short]; rfl
    · rw [send_full more short, send_full (s := { s with pacer := p }) more short]; rfl

theorem send_valid (hf : f.Valid) (h : s.Valid f hops) (idle : s.pacer = .idle) :
    (s.send f now).1.Valid f hops := by
  have := h.una_sent; have := h.sent_total; have := h.una_next; have := h.next_total
  have dl := h.deadline
  by_cases more : f.total ≤ s.next
  · rw [send_done more]; exact h
  · have size := size_pos hf (psn := s.next) (by omega)
    by_cases short : s.credit + s.earned f < packetCreditCost (f.wire s.next)
    · rw [send_short more short]
      exact ⟨h.control, h.una_sent, h.sent_total, h.una_next, h.next_total, h.held, h.stopped, h.deadline⟩
    · rw [send_full more short]
      refine ⟨h.control, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [idle]
      · split <;> omega
      · split <;> omega
      · omega
      · omega
      · intro _ e; cases e
      · intro _ e; cases e
      · have out : s.una < (if s.next < s.sent then s.sent else
            s.next + packetPayloadBytes f.mtu f.total s.next) := by split <;> omega
        unfold Sender.timer
        by_cases r : f.rto = 0
        · have : s.deadline = none := by
            cases d : s.deadline
            · rfl
            · rw [d] at dl; exact absurd r (dl.mp rfl).1
          simp [r, this]
        · by_cases o : s.sent ≤ s.una
          · simp only [r, o, ne_eq, not_false_eq_true, and_self, ite_true, Option.some_or,
              Option.isSome_some, true_and, true_iff]
            exact out
          · have : s.deadline.isSome = true := dl.mpr ⟨r, by omega⟩
            simp only [r, o, ne_eq, not_false_eq_true, and_false, ite_false, Option.none_or, this,
              true_and, true_iff]
            exact out

theorem tick_valid (hf : f.Valid) (h : s.Valid f hops) : (s.tick f now stop).sender.Valid f hops := by
  unfold Sender.tick
  split
  · rename_i more
    exact h.paced (a := s.anchor) (fun _ _ => more.1) (fun _ e => nomatch e)
  · have v := send_valid (now := now) hf (pause_valid h) rfl
    rw [Sender.pause, send_pacer] at v
    simp only at v
    refine v.paced (a := (s.send f now).1.anchor) ?_ ?_ <;> intro t e <;>
      unfold Sender.after at e <;> (repeat' split at e) <;> cases e
    · simp only; omega
    · have := v.una_next; simp only at this ⊢; omega

theorem advance_valid (h : s.Valid f hops) (nack : Bool) (ok : ack ≤ s.sent) (held : ∀ t, s.pacer ≠ .held t)
    (stopped : ∀ t, s.pacer ≠ .stopped t) : (s.advance f now ack nack).Valid f hops := by
  have := h.una_sent; have := h.sent_total; have := h.una_next; have := h.next_total
  refine ⟨h.control, ?_, h.sent_total, ?_, ?_, fun t e => absurd e (held t),
    fun t e => absurd e (stopped t), ?_⟩ <;> simp only [Sender.advance]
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
      h.sent_total, h.una_next, h.next_total, h.held, h.stopped, h.deadline⟩, fun path => path more⟩

/-- **The wait for the window counts as pacing time.** The tick at the release has the credit of the
whole time since the floor and of its own interval, or it has what the next packet costs. -/
theorem waited_covers (floor : Nat) :
    min (s.credit + s.control.currentRateBps * (now - floor) + s.earned f) (packetCreditCost (f.wire s.next)) ≤
      s.waited f floor now + s.earned f := by
  unfold Sender.waited; omega

/-- **A wait for the window is no burst.** It never raises the credit of the tick at the release above
the cost of the next packet. -/
theorem waited_bound (floor : Nat) :
    s.waited f floor now + s.earned f ≤ max (s.credit + s.earned f) (packetCreditCost (f.wire s.next)) := by
  unfold Sender.waited; omega

/-- **The packet leaves with the reply.** If the time since the floor pays for the next packet, the tick
at the release sends it. -/
theorem waited_sends (floor : Nat) (more : s.next < f.total)
    (paid : packetCreditCost (f.wire s.next) ≤ s.credit + s.control.currentRateBps * (now - floor) + s.earned f) :
    (({ s with credit := s.waited f floor now } : Sender).send f now).2.1.isSome = true := by
  have enough := waited_covers (f := f) (s := s) (now := now) floor
  rw [Nat.min_eq_right paid] at enough
  rw [send_full (by simpa using more) (by exact Nat.not_lt.mpr enough)]
  rfl

theorem release_valid (h : ({ s with pacer := .idle } : Sender).Valid f hops) (fresh : Bool) :
    (s.release f now stop fresh).Valid f hops := by
  have put (p : Pacer) (a : Nat) (held : ∀ t, p = .held t → s.next < f.total)
      (stopped : ∀ t, p = .stopped t → s.una < f.total) :
      ({ s with pacer := p, anchor := a } : Sender).Valid f hops := h.paced held stopped
  have sched (t a : Nat) (una : s.una < f.total) :
      ({ s with pacer := schedule stop t, anchor := a } : Sender).Valid f hops :=
    scheduled_valid h una t a
  unfold Sender.release
  split
  · refine put _ s.anchor ?_ ?_ <;> intro t e <;> unfold Sender.rest at e <;> (repeat' split at e) <;>
      simp_all
  · split
    · rename_i p; exact put s.pacer s.anchor (by simp [p]) (by simp [p])
    · rename_i p
      split
      · exact put s.pacer s.anchor (fun _ _ => by omega) (fun _ _ => by omega)
      · split
        · exact sched _ s.anchor (by omega)
        · have v := sched now now (by omega)
          exact ⟨v.control, v.una_sent, v.sent_total, v.una_next, v.next_total, v.held, v.stopped, v.deadline⟩
    · split
      · unfold Sender.restart
        simp only [*]
        exact sched _ s.anchor (by omega)
      · exact put s.pacer s.anchor (fun _ _ => by omega) (fun _ _ => by omega)
    · split
      · unfold Sender.restart
        simp only [*]
        exact sched _ s.anchor (by omega)
      · exact put s.pacer s.anchor (fun _ _ => by omega) (fun _ _ => by omega)

theorem reply_valid {samples : List LinkSample} {nack : Bool} {r : Reply} (hf : f.Valid)
    (h : s.Valid f hops) (small : f.total ≤ maxU64) (ok : ack ≤ s.sent)
    (run : s.reply f now stop ack nack samples = some r) :
    ∃ n, r.sender.Valid f n ∧ ((¬ f.total ≤ max s.una ack → samples.length = hops) → n = hops) := by
  unfold Sender.reply at run
  simp only [Option.map_eq_some_iff] at run
  obtain ⟨l, run, rfl⟩ := run
  suffices ∃ n, ({ l with pacer := .idle } : Sender).Valid f n ∧ ((¬ f.total ≤ max s.una ack → samples.length = hops) → n = hops) by
    obtain ⟨n, valid, path⟩ := this
    exact ⟨n, release_valid valid _, path⟩
  have base : ({ (if s.fresh ack nack = true then s.advance f now ack nack else s) with
      pacer := .idle } : Sender).Valid f hops := by
    split
    · exact advance_valid (pause_valid h) nack ok (fun _ e => nomatch e) (fun _ e => nomatch e)
    · exact pause_valid h
  have una : (if s.fresh ack nack = true then s.advance f now ack nack else s).una = max s.una ack := by
    split
    · rfl
    · rename_i stale
      simp only [Sender.fresh, Bool.or_eq_true, decide_eq_true_eq, not_or] at stale
      omega
  rw [← una]
  revert run base
  generalize (if s.fresh ack nack = true then s.advance f now ack nack else s) = m
  intro run base
  obtain ⟨c, rfl, ⟨done, rfl⟩ | ⟨more, run⟩⟩ := learned run
  · exact ⟨hops, base, fun _ => rfl⟩
  · refine learn_valid (s := { m with pacer := .idle }) (ack := ack) (samples := samples) hf base small ?_
    unfold Sender.learn
    simp only [ite_eq_right more, run, Option.map_some]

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

theorem restart_same : (s.restart f now stop).una = s.una ∧ (s.restart f now stop).next = s.next ∧
    (s.restart f now stop).sent = s.sent ∧ (s.restart f now stop).packets = s.packets := by
  unfold Sender.restart; split
  · simp
  · split <;> simp

theorem restart_whole (h : s.Whole f) : (s.restart f now stop).Whole f := by
  obtain ⟨a, b, c, d⟩ := restart_same (f := f) (now := now) (stop := stop) (s := s)
  exact h.same a b c d

theorem timeout_whole (h : s.Whole f) (v : s.Valid f hops) : (s.timeout f now stop).Whole f :=
  restart_whole ⟨h.una, h.una, h.sent, v.una_sent, h.packets⟩

theorem send_whole (hf : f.Valid) (h : s.Whole f) (total : s.sent ≤ f.total) : (s.send f now).1.Whole f := by
  by_cases more : f.total ≤ s.next
  · rw [send_done more]; exact h
  · by_cases short : s.credit + s.earned f < packetCreditCost (f.wire s.next)
    · rw [send_short more short]; exact h.same rfl rfl rfl rfl
    · rw [send_full more short]
      replace more : s.next < f.total := by omega
      have size := size_pos hf more
      have edge := edge_next h.next more
      have mtu := hf.mtu
      by_cases again : s.next < s.sent
      · refine ⟨h.una, edge, ?_, ?_, ?_⟩ <;> simp only [again, ite_true]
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
          simp only [again, ite_false]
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

theorem tick_whole (hf : f.Valid) (h : s.Whole f) (total : s.sent ≤ f.total) :
    (s.tick f now stop).sender.Whole f := by
  unfold Sender.tick
  split
  · exact h.same rfl rfl rfl rfl
  · exact (send_whole (now := now) hf h total).same rfl rfl rfl rfl

theorem reply_whole {samples : List LinkSample} {nack : Bool} {r : Reply} (h : s.Whole f)
    (v : s.Valid f hops) (edge : f.edge ack) (ok : ack ≤ s.sent)
    (run : s.reply f now stop ack nack samples = some r) : r.sender.Whole f := by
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
  have learned : l.Whole f := by
    obtain ⟨c, rfl, _⟩ := learned run
    exact moved.same rfl rfl rfl rfl
  unfold Sender.release
  split
  · exact learned.same rfl rfl rfl rfl
  · split
    · exact learned
    · split
      · exact learned
      · split <;> exact learned.same rfl rfl rfl rfl
    all_goals
      split
      · exact restart_whole learned
      · exact learned

end HpccSpec
