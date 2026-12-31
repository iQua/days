import Proof.Card.Decide
import Proof.Card.Expected
import Proof.Falcon.Start
import Proof.Falcon.Timers

/-!
# A sender of Falcon at its host, between two of its steps

A host keeps a sender of Falcon in two places. The generator has the status that the card sees, the counts, and a handle with the tick
and the pending timeout. The store of the host has the sender itself. `Stands` says that both show one sender of the specification.
`host::falcon::settle` ends every step of the sender. It is `FalconSpec.settle`, and it moves the pending timeout to `pendingNs`.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image FalconSpec
open CardProof (needOf pacerOf Kept ran)

/-- **When the pending timeout of a sender comes:** at the first of its timers, but not before `now`. There is none after the end of
the run. `now` is the time of the last step. -/
def pendingNs (c : Config) (stop now : Nat) (m : FalconSpec.Sender) : Option Nat :=
  ((dueNs c m).map (max now)).filter fun t => decide (t ≤ stop)

/-- The bytes of the packets below `psn`. -/
def bytesBelow (c : Config) (psn : Nat) : Nat := min (psn * c.swift.mtuBytes) c.swift.totalBytes

/-- **What holds of a sender between two of its steps.** `T` is the time of the last one, and `m` the sender of the specification. -/
structure Stands (T stop : Nat) (g : FlowGeneratorState) (h : FalconHandle) (s : falcon.FalconSender) (c : Config) (k : Nat)
    (m : FalconSpec.Sender) : Prop where
  kind : g.kind = .Falcon h
  sends : Sends T s c k m
  pacer : m.pacer = pacerOf (need c m = .exhausted) g.next_emission h.pacer_armed
  kept : Kept (need c m) g.next_emission h.pacer_armed
  packets : g.packets_emitted.val = m.next
  bytes : g.bytes_emitted.val = bytesBelow c m.next
  outstanding : g.feedback.outstanding_bytes.val = bytesBelow c m.next - bytesBelow c m.base
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes
  timer : h.timer_ns.map (·.val) = pendingNs c stop T m

/-- **What a step can change.** All other fields of the generator and of the handle stay: the flow, the tokens and the configuration. -/
structure Moved (g : FlowGeneratorState) (h : FalconHandle) (g' : FlowGeneratorState) (h' : FalconHandle) : Prop where
  handle : h' = { h with timer_ns := h'.timer_ns, pacer_armed := h'.pacer_armed }
  generator : g' = { g with
    packets_emitted := g'.packets_emitted, bytes_emitted := g'.bytes_emitted
    next_emission := { g.next_emission with
      status := g'.next_emission.status, departure_time_ns := g'.next_emission.departure_time_ns }
    feedback := ⟨g'.feedback.arrivals, g'.feedback.outstanding_bytes, g'.feedback.outstanding_bytes⟩
    kind := .Falcon h' }

/-- **What a step tells the host about the timeout:** if it moved from `old` to `new`, the old one is taken back and the new one is set.
If it did not move, nothing happens. -/
structure Replaces (old new : Option U64) (timers : scalar.qp.Timers) : Prop where
  superseded : timers.superseded_ns = if new = old then none else old
  timer : timers.timer_ns = if new = old then none else new

variable {T stop k : Nat} {g g' : FlowGeneratorState} {h h' : FalconHandle} {s : falcon.FalconSender} {c : Config}
  {m : FalconSpec.Sender}

theorem need_refines (sends : Sends T s c k m) (hc : TxConfig c) : ∃ n, falcon.need s = ok n ∧ needOf n = need c m := by
  obtain ⟨n, run, is⟩ := success (need_spec sends hc)
  exact ⟨n, run, by rw [is]; cases need c m <;> rfl⟩

/-- The time of the last step is no part of the need, and neither is the pacer. -/
theorem need_pacer (p : LeanGuard.Days.Turn.Pacer) : need c { m with pacer := p } = need c m := rfl

theorem due_pacer (p : LeanGuard.Days.Turn.Pacer) : dueNs c { m with pacer := p } = dueNs c m := rfl

/-- The pacer is not among the things that `Sends` compares. -/
theorem Sends.pace (sends : Sends T s c k m) (p : LeanGuard.Days.Turn.Pacer) : Sends T s c k { m with pacer := p } :=
  { sends with }

theorem Sends.mtu (sends : Sends T s c k m) : s.control.mtu_bytes.val = c.swift.mtuBytes ∧
    s.control.total_bytes.val = c.swift.totalBytes := by
  rw [← sends.control.config]; exact ⟨rfl, rfl⟩

theorem turn_ns_refines (sends : Sends T s c k m) {turn : Option U64} (run : swift.turn_ns s.control = ok turn) {o : U64}
    (is : turn = some o) : o.val = turnNs m := by
  subst is
  unfold swift.turn_ns at run
  unfold turnNs
  rw [sends.hasSent] at run
  by_cases none_ : m.departures = 0
  · simp only [none_, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at run
    cases CardProof.same run
    rw [ite_eq_left none_]; rfl
  · simp only [none_, ne_eq, not_false_eq_true, decide_true, ite_true] at run
    rw [ite_eq_right none_, CardProof.checked_add_spec (CardProof.same run), sends.lastSend, sends.control.gap]

/-- The time that `settle` computes from `falcon::due_ns`. -/
theorem pending_refines (sends : Sends T s c k m) {now stop : U64} (order : now.val ≤ stop.val)
    (early : stop.val ≤ SwiftSpec.maxSwiftTimeNs) {o due : Option U64} (run : falcon.due_ns s = ok o)
    (is : due = match (generalizing := false) o with
      | none => none
      | some d => if d < now then some now else if d ≤ stop then some d else none) :
    due.map (·.val) = pendingNs c stop.val now.val m := by
  obtain ⟨o', run', value⟩ := success (due_ns_spec sends)
  obtain rfl : o = o' := CardProof.same (run.symm.trans run')
  have far : SwiftSpec.maxSwiftTimeNs < never := by decide
  unfold pendingNs
  subst is
  cases spec : dueNs c m with
  | none =>
    rw [spec] at value
    obtain rfl : o = none := by simpa using value
    rfl
  | some d =>
    rw [spec] at value
    by_cases near : d < never
    · simp only [Option.filter_some, near, decide_true, ite_true] at value
      obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.mp value
      simp only [Option.map_some, Option.filter_some, UScalar.lt_equiv, UScalar.le_equiv]
      by_cases past : x.val < now.val
      · simp only [past, ite_true, Option.map_some]
        rw [Nat.max_eq_left past.le]; simp [order]
      · simp only [past, ite_false]
        rw [Nat.max_eq_right (Nat.le_of_not_lt past)]
        by_cases inside : x.val ≤ stop.val <;> simp [inside]
    · simp only [Option.filter_some, near, decide_false, Bool.false_eq_true, ite_false] at value
      obtain rfl : o = none := by simpa using value
      simp only [Option.map_none, Option.map_some, Option.filter_some]
      rw [ite_eq_right]
      simp only [decide_eq_true_eq]
      omega

theorem times_ne (a b : Option U64) :
    core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64) a b =
      ok (decide (a ≠ b)) := by
  cases a <;> cases b <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU64.eq, UScalar.eq_equiv]

/-- What `settle` does, whatever the generator showed before. `was` says that the sender had given up before the step. `live` is about a
sender that is not at its end. It holds after `card::release`, and it holds between two steps (`Stands.live`). -/
theorem settle_spec {was : Bool} {now by_ stop : U64} {timers : scalar.qp.Timers} (sends : Sends T s c k m) (hc : TxConfig c)
    (order : now.val ≤ stop.val) (early : stop.val ≤ SwiftSpec.maxSwiftTimeNs)
    (packets : g.packets_emitted.val = m.next) (bytes : g.bytes_emitted.val = bytesBelow c m.next)
    (sticks : was = true → need c m = .exhausted)
    (live : need c m = .rest ∨ need c m = .send →
      g.next_emission.status ≠ .Finished ∧ (h.pacer_armed = true → g.next_emission.status = .Scheduled))
    (paced : m.pacer = pacerOf was g.next_emission h.pacer_armed) (later : T ≤ now.val)
    (run : scalar.host.falcon.settle g h s now by_ stop = ok (.Ok timers, g')) :
    ∃ h', Stands now.val stop.val g' h' s c k (settle c by_.val stop.val m) ∧ Moved g h g' h' ∧
      Replaces h.timer_ns h'.timer_ns timers ∧ g'.feedback.arrivals = g.feedback.arrivals ∧
      timers.tick_ns.map (·.val) = m.pacer.scheduled (settle c by_.val stop.val m).pacer := by
  obtain ⟨n, asked, alike⟩ := need_refines sends hc
  unfold scalar.host.falcon.settle at run
  obtain ⟨turn, timed, run⟩ := ran run
  obtain ⟨n', again, run⟩ := ran run
  obtain rfl : n = n' := CardProof.same (asked.symm.trans again)
  obtain ⟨⟨res, next, armed⟩, decided, run⟩ := ran run
  pass run as tick
  obtain ⟨done, counted, run⟩ := ran run
  obtain ⟨left, sub, run⟩ := ran run
  obtain ⟨order_, left_⟩ := CardProof.less sub
  have done_ : done.val = bytesBelow c m.base := by
    obtain ⟨d, run', value⟩ := success (acknowledged_bytes_spec hc sends)
    obtain rfl : done = d := CardProof.same (counted.symm.trans run')
    exact value
  obtain ⟨o, asks, run⟩ := ran run
  -- the turn
  have at_ : n = .Send → ∀ o, scalar.host.falcon.settle.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once turn () =
      ok (some o) → o.val = turnNs m ∧ min o.val core.num.U64.MAX.val = turnNs m := by
    intro _ o call
    have value := turn_ns_refines sends timed (CardProof.same call)
    have top : o.val ≤ 2 ^ 64 - 1 := U64.le_max o
    have : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
    exact ⟨value, by omega⟩
  have step := CardProof.decide_spec (was := was)
    (fun w => by have := alike.trans (sticks w); cases n <;> simp_all [needOf])
    (fun h => live (by rw [← alike]; rcases h with rfl | rfl <;> simp [needOf])) at_ decided
  rw [alike] at step
  obtain ⟨pacer, kept, ticks, payload, departure⟩ := step
  rw [← paced] at pacer ticks
  -- what is common to both ways out
  have finish : ∀ {due : Option U64} {tm : scalar.qp.Timers} {h' : FalconHandle},
      due.map (·.val) = pendingNs c stop.val now.val m →
      h' = { h with timer_ns := due, pacer_armed := armed } → Replaces h.timer_ns due tm → tm.tick_ns = tick →
      ((core.result.Result.Ok tm : core.result.Result scalar.qp.Timers scalar.ExecutionError), { g with
        next_emission := next
        feedback := { g.feedback with outstanding_bytes := left, unacknowledged_bytes := left }
        kind := .Falcon h' }) = (core.result.Result.Ok timers, g') →
      ∃ h', Stands now.val stop.val g' h' s c k (settle c by_.val stop.val m) ∧ Moved g h g' h' ∧
        Replaces h.timer_ns h'.timer_ns timers ∧ g'.feedback.arrivals = g.feedback.arrivals ∧
        timers.tick_ns.map (·.val) = m.pacer.scheduled (settle c by_.val stop.val m).pacer := by
    intro due tm h' due_ is replaces same tick_
    cases tick_
    subst is
    refine ⟨_, ⟨rfl, (sends.later later (order.trans early)).pace _, pacer.symm, kept, packets, bytes, ?_, rfl, due_⟩,
      ⟨rfl, ?_⟩, replaces, rfl, ?_⟩
    · show left.val = _
      rw [left_, bytes, done_]; rfl
    · simp only [← payload]
    · rw [same, ticks, pacer]; rfl
  obtain ⟨⟨se1, b1, due⟩, bounded, last⟩ := ran run
  have shape : se1 = next ∧ b1 = armed ∧ due = (match (generalizing := false) o with
      | none => none
      | some d => if d < now then some now else if d ≤ stop then some d else none) := by
    cases o with
    | none => cases CardProof.same bounded; exact ⟨rfl, rfl, rfl⟩
    | some d =>
      dsimp only at bounded ⊢
      split at bounded
      · cases CardProof.same bounded; rename_i lt; simp [lt]
      · rename_i lt
        split at bounded <;> rename_i le <;> simp only [bind_ok] at bounded <;> cases CardProof.same bounded <;>
          simp [lt, le]
  obtain ⟨rfl, rfl, is⟩ := shape
  have due_ := pending_refines sends order early asks is
  obtain ⟨moved, compared, last⟩ := ran last
  have moved_ : moved = decide (due ≠ h.timer_ns) := by
    have := CardProof.same (compared.symm.trans (times_ne due h.timer_ns))
    exact this
  subst moved_
  by_cases change : due = h.timer_ns
  · simp only [change, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at last
    exact finish due_ (by rw [change]) ⟨by simp [change], by simp [change]⟩ rfl (CardProof.same last)
  · simp only [ne_eq, change, not_false_eq_true, decide_true, ite_true] at last
    exact finish due_ rfl ⟨by simp [change], by simp [change]⟩ rfl (CardProof.same last)

end FalconProof
