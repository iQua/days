import Proof.Falcon.Host
import Proof.Falcon.Receive

/-!
# The history of one pair of Falcon

The theorems about a step ask for facts that a single state does not show: a data packet has left before it arrives, a reply left after
it was made, and the counter of the departures has room. This file carries them from step to step.

* `Known` is about the sender. It holds after each of its steps: tick, frame, reply, timeout.
* `Hears` is about the receiver and the one event that its ACK timer has in the queue.
* `Left` is about a data packet that has left, `Made` about a reply that has been made.

Both facts about packets speak of times only. They stay true while the pair goes on, so packets may be on their way in any number, and
arrive in any order, twice or never.
-/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.event FalconSpec FalconProof

variable {T stop at_ k : Nat} {g g' : FlowGeneratorState} {h h' : FalconHandle} {s s' : falcon.FalconSender} {c : Config}
  {m m' : FalconSpec.Sender} {r r' : falcon.FalconReceiver} {R : FalconSpec.Receiver}

/-! ## Packets on their way -/

/-- **A data packet that has left**: it is one of the flow, and `end_`, the end of its frame, is after the time that it carries. -/
structure Left (c : Config) (end_ : Nat) (p : DataPacket) : Prop where
  psn : p.psn < c.packets
  bytes : p.bytes = c.bytesOf p.psn
  before : p.t1Ns < end_

/-- **A reply that was made at `made`**: it tells of a packet that had left before it arrived. -/
structure Made (made : Nat) (e : Reply) : Prop where
  trip : e.t1Ns < e.t2Ns
  arrived : e.t2Ns ≤ made

/-- What a reply needs when it arrives. `t3` is when it left. -/
theorem Made.arrives {made t3 now : Nat} {e : Reply} (is : Made made e) (waited : made ≤ t3) (returned : t3 ≤ now) : Arrives e t3 now :=
  ⟨by have := is.trip; have := is.arrived; omega, is.trip.le, is.arrived.trans waited, returned⟩

/-- A packet of the flow is never refused. -/
theorem Left.taken {end_ now : Nat} {p : DataPacket} (is : Left c end_ p) (later : end_ ≤ now) (R : FalconSpec.Receiver) :
    ∃ d, onData c R now p = .ok d := by
  unfold onData
  rw [ite_eq_right (by have := is.psn; have := is.bytes; have := is.before; omega)]
  dsimp only
  split <;> exact ⟨_, rfl⟩

/-! ## The sender -/

/-- **What is known of a sender between two of its steps.** `at_` is the end of its last frame. -/
structure Known (T stop at_ : Nat) (g : FlowGeneratorState) (h : FalconHandle) (s : falcon.FalconSender) (c : Config) (k : Nat)
    (m : FalconSpec.Sender) : Prop where
  stands : Stands T stop g h s c k m
  config : TxConfig c
  early : stop ≤ SwiftSpec.maxSwiftTimeNs
  /-- Each frame takes at least 1 ns, so no more frames have left than nanoseconds have passed. -/
  left : m.departures ≤ at_

/-- **A stage that waits for its turn.** It has sent nothing, and it has no tick and no timeout. -/
structure Dormant (g : FlowGeneratorState) (h : FalconHandle) (s : falcon.FalconSender) (c : Config) (k stop : Nat) : Prop where
  kind : g.kind = .Falcon h
  sends : Sends 0 s c k (FalconSpec.Sender.init c 0 stop true)
  packets : g.packets_emitted.val = 0
  bytes : g.bytes_emitted.val = 0
  outstanding : g.feedback.outstanding_bytes.val = 0
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes
  timer : h.timer_ns = none

theorem lose_departures (cause : FalconSpec.Cause) (t : Nat → Packet → Bool) (now : Nat) (x : FalconSpec.Sender) :
    (lose c cause t now x).departures = x.departures := by
  unfold lose
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem reply_departures {t3 now : Nat} {e : Reply} (step : onReply c m stop t3 now e = .ok m') : m'.departures = m.departures := by
  unfold onReply at step
  split at step
  · cases step
  split at step
  · cases step; rfl
  dsimp only at step
  split at step
  · cases step; rfl
  split at step
  · cases step; rfl
  cases step
  show FalconSpec.Sender.departures (match e.kind with | .eack bitmap own => _ | _ => _) = _
  split
  · unfold afterEack
    split
    · rw [lose_departures]
    · dsimp only; rw [lose_departures]
  · rfl

theorem timer_departures {now : Nat} : (onTimer c m stop now).departures = m.departures := by
  unfold onTimer
  dsimp only
  show FalconSpec.Sender.departures (if _ then _ else _) = _
  split
  · dsimp only; rw [lose_departures, lose_departures, lose_departures]
  · rw [lose_departures, lose_departures]

/-- The counter of the departures has room for the next frame. -/
theorem Known.few (known : Known T stop at_ g h s c k m) {now : Nat} (free : at_ ≤ now) (order : now ≤ stop) :
    m.departures < 2 ^ 64 - 1 := by
  have := known.left
  have := known.early
  have : SwiftSpec.maxSwiftTimeNs < 2 ^ 64 - 1 := by decide
  omega

/-- After the tick. -/
theorem Known.tick (known : Known T stop at_ g h s c k m) {now : Nat}
    (stands : Stands now stop g' h' s c k (onTick c m stop now)) : Known now stop at_ g' h' s c k (onTick c m stop now) :=
  ⟨stands, known.config, known.early, known.left⟩

/-- **After a frame.** `free` is the promise of the card: the frame before this one has left. The packet has left. -/
theorem Known.frame {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' end_ : U64}
    {frame : scalar.host.pair.Frame} {pair : PlbSpec.Pair} {d : DataPacket}
    (known : Known T context.stop_time_ns.val at_ g h s c k m) (free : at_ ≤ context.parent.key.time_ns.val) (line : 0 < link.rate_bps.val)
    (does : Frames context link g h c k pair m next sourced frame g' h' s' m' d next' sourced' end_) :
    Known context.parent.key.time_ns.val context.stop_time_ns.val end_.val g' h' s' c k m' ∧ Left c end_.val d := by
  obtain ⟨-, -, bytes, t1, some_, count, -⟩ := frame_counts known.config known.stands.sends.next does.step
  have takes := RoceProof.time_pos some_ line
  have leaves := does.leaves
  have := known.left
  refine ⟨⟨does.stands, known.config, known.early, by omega⟩, ⟨?_, bytes, by omega⟩⟩
  by_contra out
  have none_ : c.bytesOf d.psn = 0 := by
    have mtu := known.config.mtu
    have := mt (packet_starts mtu d.psn).mpr out
    unfold Config.bytesOf SwiftSpec.packetSize; omega
  omega

/-- After a reply. -/
theorem Known.reply {t3 now : Nat} {e : Reply} (known : Known T stop at_ g h s c k m) (step : onReply c m stop t3 now e = .ok m')
    (stands : Stands now stop g' h' s' c k m') : Known now stop at_ g' h' s' c k m' :=
  ⟨stands, known.config, known.early, by rw [reply_departures step]; exact known.left⟩

/-- After a timeout. -/
theorem Known.timeout {now : Nat} (known : Known T stop at_ g h s c k m)
    (stands : Stands now stop g' h' s' c k (onTimer c m stop now)) : Known now stop at_ g' h' s' c k (onTimer c m stop now) :=
  ⟨stands, known.config, known.early, by rw [timer_departures]; exact known.left⟩

/-- A sender of the start is not at its end. -/
theorem first_need (some_ : 0 < c.packets) (start stop : Nat) (gated : Bool) :
    need c (FalconSpec.Sender.init c start stop gated) = .rest ∨ need c (FalconSpec.Sender.init c start stop gated) = .send := by
  unfold need
  rw [ite_eq_right (show ¬c.packets ≤ (FalconSpec.Sender.init c start stop gated).base from Nat.not_le_of_lt some_),
    ite_eq_right (by simp [FalconSpec.Sender.init])]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- **The start of a stage.** From then on the pair is as one that starts at `now`. -/
theorem Dormant.starts {pairs pairs' : Option roce_selective.HostSelectiveRoceState} {host : NodeId} {now : U64} {child}
    (waits : Dormant g h s c k stop) (hc : TxConfig c) (some_ : 0 < c.packets) (order : now.val ≤ stop) (early : stop ≤ SwiftSpec.maxSwiftTimeNs)
    (run : scalar.stage.start_roce g pairs host now = ok (child, g', pairs')) :
    ∃ h', h' = { h with pacer_armed := true } ∧ pairs' = pairs ∧ child = some ⟨host, .PacingTimer, h.pacing_timer_payload, now⟩ ∧
      Known now.val stop 0 g' h' s c k (FalconSpec.Sender.init c now.val stop false) := by
  unfold scalar.stage.start_roce at run
  rw [waits.kind] at run
  cases CardProof.same run
  have sends : Sends now.val s c k (FalconSpec.Sender.init c now.val stop false) :=
    (waits.sends.later (Nat.zero_le _) (order.trans early)).pace _
  have init : (FalconSpec.Sender.init c now.val stop false).pacer = .armed now.val := by
    simp [FalconSpec.Sender.init, order]
  have none_ : (FalconSpec.Sender.init c now.val stop false).next = 0 := rfl
  have need_ := first_need some_ now.val stop false
  refine ⟨_, rfl, rfl, rfl, ⟨⟨rfl, sends, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, waits.unacknowledged, ?_⟩, hc, early, Nat.le_refl _⟩⟩
  · rw [init]; rfl
  · rcases need_ with is | is <;> rw [is] <;> rfl
  · rcases need_ with is | is <;> rw [is] <;> trivial
  · rw [none_]; exact waits.packets
  · show g.bytes_emitted.val = _; rw [waits.bytes, none_]; simp [bytesBelow]
  · show g.feedback.outstanding_bytes.val = _; rw [waits.outstanding, none_]; simp [bytesBelow]
  · show h.timer_ns.map _ = _; rw [waits.timer]; simp [pendingNs, dueNs, FalconSpec.Sender.init, earliest, tlpDueNs]

/-! ## The receiver -/

/-- **What is known of a receiver between two of its steps.** `pending` is the time of the one event of its ACK timer that is in the
queue. It comes no later than the ACK is due, so an ACK that waits leaves at its time. -/
structure Hears (T stop : Nat) (r : falcon.FalconReceiver) (c : Config) (R : FalconSpec.Receiver) (pending : Option Nat) : Prop where
  waits : Waits T stop r c R
  config : RxConfig c
  early : stop ≤ SwiftSpec.maxSwiftTimeNs
  heard : R.t2Ns ≤ T ∧ (R.ackDueNs.isSome = true → R.t1Ns < R.t2Ns)
  armed : r.ack_timer_armed = pending.isSome
  soon : ∀ t ∈ pending, t ≤ stop ∧ ∀ d ∈ R.ackDueNs, t ≤ d
  due : ∀ d ∈ R.ackDueNs, d ≤ T + c.ackTimeoutNs
  set_ : ∀ t ∈ pending, t ≤ T + c.ackTimeoutNs

/-- The event of the ACK timer after `falcon_ack_timer`. -/
def pendingAck (stop : Nat) (r : falcon.FalconReceiver) (pending : Option Nat) : Option Nat :=
  if armedBy r stop then r.ack_due_ns.map (·.val) else pending

theorem ack_facts (x : FalconSpec.Receiver) (er : Bool) : (x.ack c er).1.ackDueNs = none ∧ (x.ack c er).1.t2Ns = x.t2Ns ∧
    (x.ack c er).2.t1Ns = x.t1Ns ∧ (x.ack c er).2.t2Ns = x.t2Ns := ⟨rfl, rfl, rfl, rfl⟩

/-- What an arrival leaves: the two times of the packet, and an ACK that is due as before or one coalescing time from now. -/
theorem data_facts {now : Nat} {p : DataPacket} {x : FalconSpec.Receiver} {d : DataResult} (step : onData c x now p = .ok d) :
    d.receiver.t1Ns = p.t1Ns ∧ d.receiver.t2Ns = now ∧ (∀ e ∈ d.reply, e.t1Ns = p.t1Ns ∧ e.t2Ns = now) ∧
      ∀ t ∈ d.receiver.ackDueNs, t ∈ x.ackDueNs ∨ x.ackDueNs = none ∧ t = now + c.ackTimeoutNs := by
  have answer : ∀ (y : FalconSpec.Receiver) (v : Verdict) (now' : Nat) (a er : Bool), y.t1Ns = p.t1Ns → y.t2Ns = now → y.ackDueNs = x.ackDueNs →
      now' = now → d = y.answer c v now' a er → d.receiver.t1Ns = p.t1Ns ∧ d.receiver.t2Ns = now ∧
        (∀ e ∈ d.reply, e.t1Ns = p.t1Ns ∧ e.t2Ns = now) ∧
        ∀ t ∈ d.receiver.ackDueNs, t ∈ x.ackDueNs ∨ x.ackDueNs = none ∧ t = now + c.ackTimeoutNs := by
    rintro y v now' a er t1 t2 due rfl rfl
    unfold FalconSpec.Receiver.answer
    split
    · refine ⟨t1, t2, ?_, by simp [FalconSpec.Receiver.ack]⟩
      intro e mem
      cases mem
      exact ⟨t1, t2⟩
    · refine ⟨t1, t2, by simp, ?_⟩
      intro t mem
      simp only [FalconSpec.Receiver.coalesce, Option.mem_def, Option.some.injEq] at mem
      rw [due] at mem
      cases old : x.ackDueNs with
      | none => rw [old] at mem; exact .inr ⟨rfl, mem.symm⟩
      | some o => rw [old] at mem; exact .inl (by simpa using mem)
  unfold onData at step
  split at step
  · cases step
  dsimp only at step
  split at step
  · cases step; refine answer _ _ _ _ _ ?_ ?_ ?_ ?_ rfl <;> rfl
  · cases step; refine answer _ _ _ _ _ ?_ ?_ ?_ ?_ rfl <;> rfl
  · cases step
    refine ⟨rfl, rfl, ?_, fun t mem => .inl mem⟩
    intro e mem; cases mem; exact ⟨rfl, rfl⟩
  · cases step; refine answer _ _ _ _ _ ?_ ?_ ?_ ?_ rfl <;> rfl

/-- A receiver of the start. -/
theorem Hears.start (is : RecvIs 0 r c FalconSpec.Receiver.init) (hc : RxConfig c) (early : stop ≤ SwiftSpec.maxSwiftTimeNs)
    (idle : r.ack_timer_armed = false) : Hears 0 stop r c FalconSpec.Receiver.init none :=
  ⟨⟨is, by simp [FalconSpec.Receiver.init]⟩, hc, early, by simp [FalconSpec.Receiver.init], by simp [idle], by simp,
    by simp [FalconSpec.Receiver.init], by simp⟩

/-- `falcon_ack_timer` after a step at `now`. -/
theorem Hears.timed {now : Nat} {pending : Option Nat} (is : RecvIs now r c R) (hc : RxConfig c) (early : stop ≤ SwiftSpec.maxSwiftTimeNs)
    (heard : R.t2Ns ≤ now ∧ (R.ackDueNs.isSome = true → R.t1Ns < R.t2Ns)) (armed : r.ack_timer_armed = pending.isSome)
    (soon : ∀ t ∈ pending, t ≤ stop ∧ ∀ d ∈ R.ackDueNs, t ≤ d) (due : ∀ d ∈ R.ackDueNs, d ≤ now + c.ackTimeoutNs)
    (set_ : ∀ t ∈ pending, t ≤ now + c.ackTimeoutNs) :
    Hears now stop (if armedBy r stop then { r with ack_timer_armed := true } else r) c R (pendingAck stop r pending) := by
  refine ⟨armed_waits is early, hc, early, heard, ?_, ?_, due, ?_⟩
  all_goals unfold pendingAck
  all_goals by_cases sets : armedBy r stop = true
  all_goals simp only [sets, if_true, Bool.false_eq_true, if_false]
  · unfold armedBy at sets
    cases d : r.ack_due_ns <;> simp_all
  · exact armed
  · intro t mem
    unfold armedBy at sets
    have own := is.ackDue
    obtain ⟨d, some_, rfl⟩ := Option.map_eq_some_iff.mp mem
    rw [some_] at own sets
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at sets
    refine ⟨sets.2, fun d' mem' => ?_⟩
    rw [Option.mem_def.mp mem'] at own
    simp only [Option.map_some, Option.some.injEq] at own
    omega
  · exact soon
  · intro t mem
    have own := is.ackDue
    obtain ⟨d, some_, rfl⟩ := Option.map_eq_some_iff.mp mem
    rw [some_] at own
    obtain ⟨d', some', eq⟩ := Option.map_eq_some_iff.mp own.symm
    have eq : min d' never = d.val := eq
    have := due d' some'
    have : min d' never ≤ d' := Nat.min_le_left _ _
    omega
  · exact set_

/-- **After an arrival.** `r'` is the receiver that `falcon::on_data` leaves, before `falcon_ack_timer`. A reply is made now. -/
theorem Hears.data {now end_ : Nat} {pending : Option Nat} {p : DataPacket} {d : DataResult} (hears : Hears T stop r c R pending)
    (later : T ≤ now) (left : Left c end_ p) (arrives : end_ ≤ now) (step : onData c (Receiver.before c now R) now p = .ok d)
    (is : RecvIs now r' c d.receiver) (timer : ackTimer r' = ackTimer r) :
    Hears now stop (if armedBy r' stop then { r' with ack_timer_armed := true } else r') c d.receiver (pendingAck stop r' pending) ∧
      ∀ e ∈ d.reply, Made now e := by
  obtain ⟨t1, t2, reply, due⟩ := data_facts step
  have trip := left.before
  have old : (Receiver.before c now R).ackDueNs = R.ackDueNs := rfl
  rw [old] at due
  refine ⟨Hears.timed is hears.config hears.early ⟨t2.le, fun _ => by omega⟩ ?_ ?_ ?_ ?_, fun e mem => ?_⟩
  · rw [← hears.armed]; exact congrArg Prod.snd timer
  · intro t mem
    refine ⟨(hears.soon t mem).1, fun d' mem' => ?_⟩
    rcases due d' mem' with same | ⟨-, rfl⟩
    · exact (hears.soon t mem).2 d' same
    · have := hears.set_ t mem; omega
  · intro d' mem'
    rcases due d' mem' with same | ⟨-, rfl⟩
    · have := hears.due d' same; omega
    · omega
  · intro t mem; have := hears.set_ t mem; omega
  · obtain ⟨one, two⟩ := reply e mem
    exact ⟨by omega, by omega⟩

/-- **The event of the ACK timer comes.** It is the pending one, and it is not late: if an ACK is due now, its time is `now`. `r'` is the
receiver before `falcon_ack_timer`. -/
theorem Hears.held {now : Nat} (hears : Hears T stop r c R (some now)) (later : T ≤ now)
    (acts : R.ackDueNs.any (· ≤ now) = true → RecvIs now r' c (onAckTimer c (Receiver.before c now R) now).1)
    (rests : R.ackDueNs.any (· ≤ now) = false → r' = { r with ack_timer_armed := false }) (idle : r'.ack_timer_armed = false) :
    if R.ackDueNs.any (· ≤ now) then
      R.ackDueNs = some now ∧ Hears now stop r' c (onAckTimer c (Receiver.before c now R) now).1 none ∧
        ∀ e ∈ (onAckTimer c (Receiver.before c now R) now).2, Made now e
    else Hears T stop (if armedBy r' stop then { r' with ack_timer_armed := true } else r') c R (pendingAck stop r' none) := by
  by_cases due : R.ackDueNs.any (· ≤ now) = true
  · rw [ite_eq_left due]
    have is := acts due
    obtain ⟨d, some_, le⟩ : ∃ d, R.ackDueNs = some d ∧ decide (d ≤ now) = true := by
      cases some_ : R.ackDueNs with
      | none => rw [some_] at due; cases due
      | some d => rw [some_] at due; exact ⟨d, rfl, due⟩
    have at_ : R.ackDueNs = some now := by
      have := (hears.soon now rfl).2 _ some_
      have le := of_decide_eq_true le
      rw [some_]; congr 1; omega
    have spec : onAckTimer c (Receiver.before c now R) now =
        (((Receiver.before c now R).ack c false).1, some ((Receiver.before c now R).ack c false).2) := by
      unfold onAckTimer
      rw [ite_eq_left (show (Receiver.before c now R).ackDueNs.any _ = true from due)]
    rw [spec] at is ⊢
    have trip := hears.heard.2 (by rw [at_]; rfl)
    have arrived := hears.heard.1
    have none_ : (((Receiver.before c now R).ack c false).1).ackDueNs = none := rfl
    refine ⟨at_, ⟨⟨is, by simp [none_]⟩, hears.config, hears.early, ⟨?_, by simp [none_]⟩, by simp [idle], by simp,
      by simp [none_], by simp⟩, fun e mem => ?_⟩
    · show R.t2Ns ≤ now; omega
    · cases mem
      exact ⟨trip, by show R.t2Ns ≤ now; omega⟩
  · have due : R.ackDueNs.any (· ≤ now) = false := by simpa using due
    rw [ite_eq_right (by simp [due])]
    have eq := rests due
    subst eq
    have is : RecvIs T { r with ack_timer_armed := false } c R := { hears.waits.receives with }
    exact Hears.timed is hears.config hears.early hears.heard rfl (by simp) hears.due (by simp)

end DispatchProof.OnSpec.Falcon
