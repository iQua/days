import Proof.Hpcc.SenderSpec
import Proof.Hpcc.Control

/-!
# The pacing of an HPCC sender, and every step of a valid sender gives a valid one

Two packets of new data are at least one pacing interval apart (`tick_spaced`), and a tick sends exactly if
there is a packet, the window is open and the turn of the packet has come (`tick_sends`).
-/

namespace HpccSpec

variable {f : Flow} {hops now stop ack t : Nat} {s : Sender}

/-! ## The time of the next packet -/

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

theorem full_pos (hf : f.Valid) : 0 < f.full := by
  have := hf.mtu
  unfold Flow.full packetCreditCost bitsPerByteNs; omega

theorem ceil_le {a r x : Nat} (pos : 0 < r) : (a + r - 1) / r ≤ x ↔ a ≤ r * x := by
  rw [Nat.div_le_iff_le_mul_add_pred pos]; omega

/-- **The test without a division.** The turn of the next packet has come if the time since the last one, at the present rate, pays for a
full packet. This is the form for the code. -/
theorem turn_le (hf : f.Valid) (pos : 0 < s.control.currentRateBps) :
    s.turn f ≤ now ↔ if s.sent = 0 then s.last ≤ now else f.full ≤ s.control.currentRateBps * (now - s.last) := by
  unfold Sender.turn
  split
  · rfl
  · have := full_pos hf
    rw [← ceil_le pos]
    show s.last + (f.full + s.control.currentRateBps - 1) / s.control.currentRateBps ≤ now ↔ _
    have one : ¬ (f.full + s.control.currentRateBps - 1) / s.control.currentRateBps ≤ 0 := by
      rw [ceil_le pos]; omega
    omega

theorem look_pos (hf : f.Valid) : 0 < f.look := by
  have := hf.control
  simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold Flow.look; omega

/-- **Two packets are at least one interval apart**, as on the present grid. So the bounds of the validator and of the GPU engines on the
number of packets stay. -/
theorem gap_ge (hf : f.Valid) (h : s.Valid f hops) (interval : f.interval = (f.full + f.control.maxRateBps - 1) / f.control.maxRateBps) :
    f.interval ≤ s.gap f := by
  have pos := rate_pos h hf.control
  have max := rate_max h hf.control
  rw [interval, ceil_le (by omega)]
  refine Nat.le_trans ((ceil_le pos).mp (Nat.le_refl _)) (Nat.mul_le_mul_right _ max)

theorem gap_pos (hf : f.Valid) (pos : 0 < s.control.currentRateBps) : 0 < s.gap f := by
  have := full_pos hf
  refine Nat.lt_of_not_le fun zero => ?_
  unfold Sender.gap at zero
  rw [ceil_le pos] at zero; omega

/-- **How a tick lies**: not in the past, at most `look` ahead, and never after the turn of the packet if that is still to come. -/
theorem aim_bounds : now ≤ s.aim f now ∧ s.aim f now ≤ now + f.look ∧ s.aim f now ≤ max now (s.turn f) := by
  unfold Sender.aim; omega

/-- A sender whose turn has come ticks at once. -/
theorem aim_now (come : s.turn f ≤ now) : s.aim f now = now := by unfold Sender.aim; omega

/-- The form for the code: a division only if the turn is still to come. -/
theorem aim_else (wait : now < s.turn f) : s.aim f now = min (s.turn f) (now + f.look) := by unfold Sender.aim; omega

/-- A sender whose turn is still to come ticks later than now. -/
theorem aim_later (hf : f.Valid) (wait : now < s.turn f) : now < s.aim f now := by
  have := look_pos hf
  unfold Sender.aim; omega

/-! ## Every step gives a valid sender -/

theorem schedule_cases (stop t : Nat) :
    schedule stop t = .armed t ∧ t ≤ stop ∨ schedule stop t = .stopped t ∧ stop < t := by
  unfold schedule; split <;> simp <;> omega

theorem Sender.Valid.window (h : s.Valid f hops) : 0 < s.control.windowBytes := by
  have := h.control
  simp only [validState, Bool.and_eq_true, decide_eq_true_eq] at this
  have : 0 < windowMin f.control := by unfold windowMin; omega
  omega

theorem size_pos (hf : f.Valid) {psn : Nat} (h : psn < f.total) :
    0 < packetPayloadBytes f.mtu f.total psn ∧ psn + packetPayloadBytes f.mtu f.total psn ≤ f.total := by
  have := hf.mtu
  unfold packetPayloadBytes; omega

theorem Sender.Valid.paced (h : s.Valid f hops) {p : Pacer} {a : Nat}
    (held : p = .held → s.next < f.total) (stopped : ∀ t, p = .stopped t → s.una < f.total) :
    ({ s with pacer := p, last := a } : Sender).Valid f hops :=
  ⟨h.control, h.una_sent, h.sent_total, h.una_next, h.next_total, held, stopped, h.deadline⟩

theorem pause_valid (h : s.Valid f hops) : s.pause.Valid f hops :=
  h.paced (a := s.last) (fun e => nomatch e) (fun _ e => nomatch e)

theorem start_valid (h : s.Valid f hops) : (s.start now).Valid f hops :=
  h.paced (fun e => nomatch e) (fun _ e => nomatch e)

/-- The result does not depend on what the pacer was, if no tick was scheduled. -/
theorem restart_valid' (h : s.pause.Valid f hops) (kept : ∀ t, s.pacer = .armed t → s.Valid f hops) :
    (s.restart f now stop).Valid f hops := by
  have una : s.una ≤ s.next := h.una_next
  have put (p : Pacer) (held : p = .held → s.next < f.total) (stopped : ∀ t, p = .stopped t → s.una < f.total) :
      ({ s with pacer := p } : Sender).Valid f hops := h.paced (a := s.last) held stopped
  unfold Sender.restart
  split
  · rename_i t p; exact kept t p
  · rename_i t p
    split
    · exact put _ (fun e => nomatch e) (fun _ e => nomatch e)
    · exact put s.pacer (fun e => by rw [p] at e; cases e) (fun _ _ => by omega)
  all_goals
    split
    · exact put _ (fun e => nomatch e) (fun _ e => nomatch e)
    · split
      · exact put _ (fun _ => by omega) (fun _ e => nomatch e)
      · refine put _ (fun e => ?_) (fun _ _ => by omega)
        rcases schedule_cases stop (s.aim f now) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q] at e <;> cases e

theorem restart_valid (h : s.Valid f hops) : (s.restart f now stop).Valid f hops :=
  restart_valid' (pause_valid h) fun _ _ => h

theorem timeout_valid (h : s.Valid f hops) (due : s.deadline.isSome) :
    (s.timeout f now stop).Valid f hops := by
  have out := h.deadline.mp due
  have := h.sent_total
  exact restart_valid ⟨h.control, h.una_sent, h.sent_total, Nat.le_refl _, by simp only; omega,
    fun _ => by simp only; omega, h.stopped, by simp [out]⟩

/-! ## A tick -/

theorem send_not (no : ¬ s.ready f now) : s.send f now = (s, none, none) := by unfold Sender.send; exact ite_eq_right no

/-- The new timeout of a packet that leaves at `now`. -/
def Sender.timer (f : Flow) (now : Nat) (s : Sender) : Option Nat :=
  if f.rto ≠ 0 ∧ s.sent ≤ s.una then some (now + f.rto) else none

theorem send_full (yes : s.ready f now) :
    s.send f now = ({ s with
        last := now
        next := s.next + packetPayloadBytes f.mtu f.total s.next
        sent := if s.next < s.sent then s.sent else s.next + packetPayloadBytes f.mtu f.total s.next
        packets := if s.next < s.sent then s.packets else s.packets + 1
        deadline := (s.timer f now).or s.deadline },
      some ⟨s.next, packetPayloadBytes f.mtu f.total s.next, f.wire s.next, decide (s.next < s.sent)⟩,
      s.timer f now) := by
  unfold Sender.send
  simp only [ite_eq_left yes, decide_eq_true_eq]
  rfl

theorem ready_iff : s.ready f now = true ↔ s.next < f.total ∧ s.closed = false ∧ s.turn f ≤ now := by
  simp only [Sender.ready, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]

/-- **A sender that stopped has no tick any more**, whatever comes. So its bound on the remaining ticks stays zero. -/
theorem restart_stopped (p : s.pacer = .stopped t) : (s.restart f now stop).pacer.due = none := by
  unfold Sender.restart
  rw [p]
  simp only
  split
  · rfl
  · rw [p]; rfl

/-- **When a packet leaves**: there is one, the window is open, and its turn has come. -/
theorem tick_sends : (s.tick f now stop).data.isSome = true ↔ s.next < f.total ∧ s.closed = false ∧ s.turn f ≤ now := by
  rw [← ready_iff]
  show (({ s with pacer := .idle } : Sender).send f now).2.1.isSome = true ↔ _
  by_cases yes : s.ready f now
  · rw [send_full (s := { s with pacer := .idle }) yes]; simp [yes]
  · rw [send_not (s := { s with pacer := .idle }) yes]; simp [yes]

/-- **Two packets are at least one interval apart.** -/
theorem tick_spaced (hf : f.Valid) (h : s.Valid f hops) (interval : f.interval = (f.full + f.control.maxRateBps - 1) / f.control.maxRateBps)
    (before : s.sent ≠ 0) (sends : (s.tick f now stop).data.isSome = true) : s.last + f.interval ≤ now := by
  have turn := (tick_sends.mp sends).2.2
  have := gap_ge hf h interval
  simp only [Sender.turn, before, ite_false] at turn
  omega

theorem send_valid (hf : f.Valid) (h : s.Valid f hops) (idle : s.pacer = .idle) :
    (s.send f now).1.Valid f hops := by
  have := h.una_sent; have := h.sent_total; have := h.una_next; have := h.next_total
  have dl := h.deadline
  by_cases yes : s.ready f now
  swap
  · rw [send_not yes]; exact h
  have size := size_pos hf (ready_iff.mp yes).1
  rw [send_full yes]
  refine ⟨h.control, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [idle]
  · split <;> omega
  · split <;> omega
  · omega
  · omega
  · intro e; cases e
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

theorem tick_valid (hf : f.Valid) (h : s.Valid f hops) : (s.tick f now stop).sender.Valid f hops :=
  restart_valid (send_valid hf (pause_valid h) rfl)

theorem restart_pacer (idle : ∀ t, s.pacer ≠ .armed t) {u : Nat} (due : (s.restart f now stop).pacer.due = some u) :
    u = s.aim f now ∧ u ≤ stop := by
  unfold Sender.restart at due
  split at due
  · rename_i t p; exact absurd p (idle t)
  · rename_i t p
    split at due
    · cases due
    · rw [p] at due; cases due
  all_goals
    split at due
    · cases due
    · split at due
      · cases due
      · rcases schedule_cases stop (s.aim f now) with ⟨q, le⟩ | ⟨q, _⟩ <;> simp only [q, Pacer.due] at due <;> cases due
        exact ⟨rfl, le⟩

/-- **A tick sets the next one later than itself.** So an event list always moves on. -/
theorem tick_later (hf : f.Valid) (h : s.Valid f hops) {u : Nat} (next : (s.tick f now stop).tick = some u) : now < u := by
  have pos := rate_pos h hf.control
  have next : ((({ s with pacer := .idle } : Sender).send f now).1.restart f now stop).pacer.due = some u := next
  by_cases yes : s.ready f now
  · have is := send_full (s := { s with pacer := .idle }) yes
    rw [is] at next
    obtain ⟨rfl, _⟩ := restart_pacer (fun t e => by simp only at e; cases e) next
    refine aim_later hf ?_
    have size := size_pos hf (ready_iff.mp yes).1
    have one := gap_pos (f := f) (s := s) hf pos
    unfold Sender.turn
    rw [ite_eq_right (by simp only; split <;> omega)]
    exact Nat.lt_add_of_pos_right one
  · rw [send_not (s := { s with pacer := .idle }) yes] at next
    have due := next
    obtain ⟨rfl, _⟩ := restart_pacer (fun t e => by simp only at e; cases e) next
    refine aim_later hf (Nat.lt_of_not_le fun come => ?_)
    unfold Sender.restart at due
    simp only at due
    split at due
    · cases due
    · split at due
      · cases due
      · rename_i more open'
        exact yes (ready_iff.mpr ⟨by simpa using more, by simpa [Sender.closed] using open', come⟩)

/-! ## A reply -/

theorem advance_valid (h : s.Valid f hops) (nack : Bool) (ok : ack ≤ s.sent) (idle : s.pacer = .idle) : (s.advance f now ack nack).Valid f hops := by
  have := h.una_sent; have := h.sent_total; have := h.una_next; have := h.next_total
  refine ⟨h.control, ?_, h.sent_total, ?_, ?_, fun e => ?_, fun t e => ?_, ?_⟩ <;> simp only [Sender.advance] at *
  · omega
  · split <;> omega
  · split <;> omega
  · rw [idle] at e; cases e
  · rw [idle] at e; cases e
  · split <;> simp_all

/-- The invariant asks nothing of a sender with a tick beyond its numbers. -/
theorem release_valid (h : s.pause.Valid f hops) {fresh : Bool} (kept : fresh = false → s.Valid f hops) :
    (s.release f now stop fresh).Valid f hops := by
  unfold Sender.release
  split
  · exact restart_valid' h fun t p => h.paced (a := s.last) (p := s.pacer) (fun e => by rw [p] at e; cases e) (fun u e => by rw [p] at e; cases e)
  · rename_i no
    exact kept (by simpa using (not_or.mp no).1)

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

/-- **A reply keeps the sender valid.** -/
theorem reply_valid {samples : List LinkSample} {nack : Bool} {r : Reply} (hf : f.Valid)
    (h : s.Valid f hops) (small : f.total ≤ maxU64) (ok : ack ≤ s.sent)
    (run : s.reply f now stop ack nack samples = some r) :
    ∃ n, r.sender.Valid f n ∧ ((¬ f.total ≤ max s.una ack → samples.length = hops) → n = hops) := by
  unfold Sender.reply at run
  simp only [Option.map_eq_some_iff] at run
  obtain ⟨l, run, rfl⟩ := run
  cases new : s.fresh ack nack with
  | false =>
    simp only [new, Bool.false_eq_true, ite_false] at run ⊢
    obtain ⟨n, valid, path⟩ := learn_valid hf h small run
    refine ⟨n, release_valid (pause_valid valid) fun _ => valid, fun long => path fun more => long ?_⟩
    simp only [Sender.fresh, Bool.or_eq_false_iff, decide_eq_false_iff_not] at new
    omega
  | true =>
    simp only [new, ite_true] at run ⊢
    have base : (s.advance f now ack nack).pause.Valid f hops := advance_valid (pause_valid h) nack ok rfl
    have run' : (s.advance f now ack nack).pause.learn f ack samples = some l.pause := by
      unfold Sender.learn at run ⊢
      split at run
      · rename_i done; cases run; exact ite_eq_left done
      · rename_i more
        rw [ite_eq_right (by exact more)]
        simp only [Option.map_eq_some_iff] at run ⊢
        obtain ⟨c, run, rfl⟩ := run
        exact ⟨c, run, rfl⟩
    obtain ⟨n, valid, path⟩ := learn_valid hf base small run'
    exact ⟨n, release_valid valid nofun, path⟩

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
  unfold Sender.restart
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

theorem restart_whole (h : s.Whole f) : (s.restart f now stop).Whole f := by
  obtain ⟨a, b, c, d⟩ := restart_same (f := f) (now := now) (stop := stop) (s := s)
  exact h.same a b c d

theorem timeout_whole (h : s.Whole f) (v : s.Valid f hops) : (s.timeout f now stop).Whole f :=
  restart_whole ⟨h.una, h.una, h.sent, v.una_sent, h.packets⟩

theorem send_whole (hf : f.Valid) (h : s.Whole f) (total : s.sent ≤ f.total) : (s.send f now).1.Whole f := by
  by_cases yes : s.ready f now
  swap
  · rw [send_not yes]; exact h
  · · rw [send_full yes]
      have more := (ready_iff.mp yes).1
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
    (s.tick f now stop).sender.Whole f :=
  restart_whole (send_whole (s := { s with pacer := .idle }) hf (h.same rfl rfl rfl rfl) total)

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
    obtain ⟨c, rfl, _⟩ := HpccSpec.learned run
    exact moved.same rfl rfl rfl rfl
  unfold Sender.release
  split
  · exact restart_whole learned
  · exact learned

end HpccSpec
