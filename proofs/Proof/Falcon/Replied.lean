import Proof.Falcon.Reply
import Proof.Falcon.Tick
import Proof.Roce.Feedback

/-!
# A reply and a timeout at the host of a sender of Falcon

`host::falcon::falcon_replied` counts the reply, gives it to the sender (`falcon::on_reply`), and settles. `host::falcon::falcon_expire`
runs the timers of the sender (`falcon::on_timer`), and settles. Together they are `FalconSpec.onReply` and `FalconSpec.onTimer`, and both
leave a sender that `Stands`.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.event FalconSpec
open CardProof (needOf pacerOf Kept ran)
open RoceProof (note note_spec)

variable {T stop k : Nat} {g g₁ g' : FlowGeneratorState} {h h' : FalconHandle} {s s' : falcon.FalconSender} {c : Config}
  {m m' : FalconSpec.Sender}

/-! ## What a step of the specification leaves -/

/-- **What a reply and a timeout leave of a sender.** The first unsent packet stays, the base never goes back, a sender that has failed
stays so, and the pacer goes on from where it was. -/
structure Goes (c : Config) (now stop : Nat) (m m' : FalconSpec.Sender) : Prop where
  next : m'.next = m.next
  base : m.base ≤ m'.base
  failed : m.failed = true → m'.failed = true ∧ m'.base = m.base
  settled : settle c now stop { m' with pacer := m.pacer } = m'

theorem lose_goes (cause : FalconSpec.Cause) (t : Nat → Packet → Bool) (now : Nat) (x : FalconSpec.Sender) :
    (lose c cause t now x).next = x.next ∧ (lose c cause t now x).base = x.base ∧ (lose c cause t now x).pacer = x.pacer ∧
      (x.failed = true → lose c cause t now x = x) := by
  unfold lose
  split
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · rename_i up
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl, fun f => absurd f up⟩
    · exact ⟨by simp [FalconSpec.Sender.next, change_length], rfl, rfl, fun f => absurd f up⟩

theorem need_failed (failed : m.failed = true) : need c m = .finished ∨ need c m = .exhausted := by
  unfold need; split <;> simp [failed]

/-- The needs that end a sender stay. -/
theorem Goes.ends (goes : Goes c T stop m m') :
    (need c m = .exhausted → need c m' = .exhausted) ∧ (need c m = .finished → need c m' = .finished) := by
  constructor
  · intro h
    have failed : m.failed = true := by
      unfold need at h
      split at h
      · cases h
      · split at h
        · assumption
        · split at h <;> cases h
    obtain ⟨down, same⟩ := goes.failed failed
    have open_ : ¬c.packets ≤ m.base := fun all => by unfold need at h; rw [ite_eq_left all] at h; cases h
    unfold need
    rw [same, ite_eq_right open_, ite_eq_left down]
  · intro h
    have all : c.packets ≤ m.base := by
      unfold need at h
      split at h
      · assumption
      · split at h
        · cases h
        · split at h <;> cases h
    unfold need; rw [ite_eq_left (all.trans goes.base)]

theorem goes_same {now : Nat} (fits : m.pacer.Fits (need c m)) : Goes c now stop m m :=
  ⟨rfl, Nat.le_refl _, fun f => ⟨f, rfl⟩, settle_fixed fits⟩

theorem goes_settle {now : Nat} {x : FalconSpec.Sender} (next : x.next = m.next) (base : m.base ≤ x.base) (pacer : x.pacer = m.pacer)
    (failed : m.failed = true → x.failed = true ∧ x.base = m.base) : Goes c now stop m (settle c now stop x) :=
  ⟨next, base, failed, by rw [← pacer]; exact settle_again x⟩

theorem afterEack_goes (bitmap : Nat) (own : Bool) (rtt now : Nat) (x : FalconSpec.Sender) :
    (afterEack c bitmap own rtt now x).next = x.next ∧ (afterEack c bitmap own rtt now x).base = x.base ∧
      (afterEack c bitmap own rtt now x).pacer = x.pacer := by
  unfold afterEack
  split
  · have := lose_goes (c := c) .early (lostByBitmap c x.base bitmap own rtt now) now x
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · have := lose_goes (c := c) .early (fun psn p => rackSees x psn p && p.sentNs + x.rackRtoNs ≤ now) now x
    refine ⟨?_, this.2.1, this.2.2.1⟩
    rw [← this.1]
    simp [FalconSpec.Sender.next, change_length]

theorem reply_goes {t3 now : Nat} {e : Reply} (fits : m.pacer.Fits (need c m)) (step : onReply c m stop t3 now e = .ok m') :
    Goes c now stop m m' := by
  unfold onReply at step
  split at step
  · cases step
  rename_i sane
  have inside : e.base ≤ m.next := by
    simp only [Reply.fits, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at sane
    tauto
  split at step
  · cases step; exact goes_same fits
  rename_i alive
  have up : m.failed = true → ∀ {p : Prop}, p := fun h => absurd (.inl h) alive
  try dsimp only at step
  split at step
  · cases step
    exact goes_settle rfl (Nat.le_refl _) rfl fun f => up f
  rename_i later
  have later : m.base ≤ e.base := Nat.le_of_not_lt later
  have next_ : e.base + (ackBits e.bits (m.packets.drop (e.base - m.base))).length = m.next := by
    unfold ackBits FalconSpec.Sender.next at *
    simp only [List.length_mapIdx, List.length_drop]
    omega
  split at step
  · cases step
    exact goes_settle next_ later rfl fun f => up f
  · cases step
    split
    · obtain ⟨a, b, d⟩ := afterEack_goes (c := c) _ _ _ _ _
      exact goes_settle (a.trans next_) (by rw [b]; exact later) d fun f => up f
    · exact goes_settle next_ later rfl fun f => up f

theorem timer_goes {now : Nat} (fits : m.pacer.Fits (need c m)) : Goes c now stop m (onTimer c m stop now) := by
  unfold onTimer
  dsimp only
  generalize hx : lose c .early (fun _ p => p.rackDueNs.any (· ≤ now)) now m = x
  generalize hy : lose c .timeout (fun _ p => rtoDueNs m p ≤ now) now x = y
  have one := lose_goes (c := c) .early (fun _ p => p.rackDueNs.any (· ≤ now)) now m
  have two := lose_goes (c := c) .timeout (fun _ p => rtoDueNs m p ≤ now) now x
  rw [hx] at one; rw [hy] at two
  have three := lose_goes (c := c) .probe (fun psn _ => psn = m.base) now y
  have failed : m.failed = true → y.failed = true ∧ y.base = m.base := fun f => by
    have x_ : x = m := one.2.2.2 f
    have y_ : y = m := by rw [two.2.2.2 (by rw [x_]; exact f), x_]
    rw [y_]; exact ⟨f, rfl⟩
  split
  · exact goes_settle (three.1.trans (two.1.trans one.1)) (by
      show m.base ≤ (lose c .probe _ now y).base
      rw [three.2.1, two.2.1, one.2.1]) (three.2.2.1.trans (two.2.2.1.trans one.2.2.1))
      fun f => by
        have := failed f
        show (lose c .probe _ now y).failed = true ∧ (lose c .probe _ now y).base = m.base
        rw [three.2.2.2 this.1]; exact this
  · exact goes_settle (two.1.trans one.1) (by rw [two.2.1, one.2.1]) (two.2.2.1.trans one.2.2.1) failed

/-! ## The host -/

/-- `settle` after a reply or a timeout. `old` is the timeout that the handle shows then: a timeout that has come is no longer pending. -/
theorem goes_settled {now stop : U64} {old : Option U64} {timers : scalar.qp.Timers} {n : U64} (stands : Stands T stop.val g h s c k m)
    (hc : TxConfig c) (later : T ≤ now.val) (order : now.val ≤ stop.val) (early : stop.val ≤ SwiftSpec.maxSwiftTimeNs)
    (sends : Sends now.val s' c k m') (goes : Goes c now.val stop.val m m')
    (run : scalar.host.falcon.settle (note g n) { h with timer_ns := old } s' now now stop = ok (.Ok timers, g')) :
    ∃ h', Stands now.val stop.val g' h' s' c k m' ∧ Moved g h g' h' ∧ Replaces old h'.timer_ns timers ∧ g'.feedback.arrivals = n ∧
      timers.tick_ns.map (·.val) = m.pacer.scheduled m'.pacer := by
  obtain ⟨exhausts, finishes⟩ := goes.ends
  obtain ⟨h', stands', moved, replaces, arrivals, tick⟩ := settle_spec (was := decide (need c m = .exhausted)) (g := note g n)
    (h := { h with timer_ns := old }) (sends.pace m.pacer) hc order early (stands.packets.trans goes.next.symm)
    (stands.bytes.trans (congrArg (bytesBelow c) goes.next.symm))
    (fun w => exhausts (by simpa using w))
    (fun more => stands.kept.live (by
      have more : need c m' = .rest ∨ need c m' = .send := more
      cases asked : need c m with
      | finished => rw [finishes asked] at more; rcases more with h | h <;> cases h
      | exhausted => rw [exhausts asked] at more; rcases more with h | h <;> cases h
      | rest => exact .inl rfl
      | send => exact .inr rfl))
    stands.pacer (Nat.le_refl _) run
  rw [goes.settled] at stands' tick
  exact ⟨h', stands', ⟨by rw [moved.handle], by rw [moved.generator]; rfl⟩, replaces, arrivals, tick⟩

/-- **A reply at the host is `onReply`.** The three premises about calls are what `falcon_replied` does (`replied_ran`). -/
theorem reply_spec {spray : Bool} {node : NodeId} {table : swift.SwiftScaleTable} {r : falcon.FalconReply} {e : Reply} {t3 : Nat}
    {now stop : U64} {outcome : falcon.FalconReplyOutcome} {timers : scalar.qp.Timers} (stands : Stands T stop.val g h s c k m)
    (hc : TxConfig c) (ht : TableOk c table) (reply : ReplyIs r t3 e) (arrives : Arrives e t3 now.val) (later : T ≤ now.val)
    (order : now.val ≤ stop.val) (early : stop.val ≤ SwiftSpec.maxSwiftTimeNs)
    (noted : scalar.qp.note_feedback g node = ok (.Ok (), g₁))
    (step : falcon.on_reply s table r now spray = ok (.Ok outcome, s'))
    (settled : scalar.host.falcon.settle g₁ h s' now now stop = ok (.Ok timers, g')) :
    ∃ h' m', onReply c m stop.val t3 now.val e = .ok m' ∧ OutcomeIs outcome c m e t3 now.val spray ∧
      Stands now.val stop.val g' h' s' c k m' ∧ Moved g h g' h' ∧ Replaces h.timer_ns h'.timer_ns timers ∧
      g'.feedback.arrivals.val = g.feedback.arrivals.val + 1 ∧ timers.tick_ns.map (·.val) = m.pacer.scheduled m'.pacer := by
  obtain ⟨n, rfl, count⟩ := note_spec noted
  obtain ⟨x, run, is⟩ := success (on_reply_spec stands.sends hc ht reply stop.val now arrives later (order.trans early) spray)
  obtain rfl := CardProof.same (step.symm.trans run)
  cases spec : onReply c m stop.val t3 now.val e with
  | error e => rw [spec] at is; exact absurd (congrArg Prod.fst is) (by simp)
  | ok m' =>
  rw [spec] at is
  obtain ⟨o, same, out, sends⟩ := is
  obtain rfl : outcome = o := by simpa using same
  obtain ⟨h', stands', moved, replaces, arrivals, tick⟩ :=
    goes_settled stands hc later order early sends (reply_goes stands.fits spec) settled
  exact ⟨h', m', rfl, out, stands', moved, replaces, by rw [arrivals]; exact count, tick⟩

/-- **A timeout at the host is `onTimer`.** The timeout that has come is the pending one, and it is no longer pending. -/
theorem timer_spec {now stop : U64} {timers : scalar.qp.Timers} (stands : Stands T stop.val g h s c k m) (hc : TxConfig c)
    (later : T ≤ now.val) (order : now.val ≤ stop.val) (early : stop.val ≤ SwiftSpec.maxSwiftTimeNs)
    (step : falcon.on_timer s now = ok s')
    (settled : scalar.host.falcon.settle g { h with timer_ns := none } s' now now stop = ok (.Ok timers, g')) :
    ∃ h', Stands now.val stop.val g' h' s' c k (onTimer c m stop.val now.val) ∧ Moved g h g' h' ∧ timers.superseded_ns = none ∧
      timers.timer_ns = h'.timer_ns ∧ g'.feedback.arrivals = g.feedback.arrivals ∧
      timers.tick_ns.map (·.val) = m.pacer.scheduled (onTimer c m stop.val now.val).pacer := by
  obtain ⟨x, run, sends⟩ := success (on_timer_spec stands.sends hc stop.val now later (order.trans early))
  obtain rfl := CardProof.same (step.symm.trans run)
  obtain ⟨h', stands', moved, replaces, arrivals, tick⟩ :=
    goes_settled (n := g.feedback.arrivals) stands hc later order early sends (timer_goes stands.fits) settled
  refine ⟨h', stands', moved, ?_, ?_, arrivals, tick⟩
  · rw [replaces.superseded]; split <;> rfl
  · rw [replaces.timer]; split
    · rename_i none_; exact none_.symm
    · rfl

end FalconProof
